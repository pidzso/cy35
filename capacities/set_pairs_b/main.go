// All set-pair systems of type (a,b) with unequal unions up to isomorphism, on any ground set, second program.
//
// usage: go run -C set_pairs_b . all                   the seven types of the README
//        go run -C set_pairs_b . a b max number        is max the largest number of pairs, attained by number systems?
//        go run -C set_pairs_b . a b max number equal  the same with equal unions allowed
//
// Pairs are added one at a time. A system is a list of pairs of bit masks (A,B) of points 0, 1, 2, ...; the new
// pair is found by listing all subsets of the old points that meet the sets they must meet, and is filled up with
// new points. The certificate of a system is the least sorted list of the columns of its points, over the orders
// of the pairs that survive individualization and refinement until the partition of the pairs is stable.
// Every system in the last level is checked against the definition, and the last level is compared with
// ../data/extremal_systems.txt.
package main

import (
	"bufio"
	"fmt"
	"math/bits"
	"os"
	"sort"
	"strconv"
	"strings"
)

type pair struct{ A, B uint64 }
type sys []pair

func scramble(x uint64) uint64 {
	x ^= x >> 30
	x *= 0xbf58476d1ce4e5b9
	x ^= x >> 27
	x *= 0x94d049bb133111eb
	x ^= x >> 31
	return x + 0x9e3779b97f4a7c15
}

func npts(s sys) int {
	var u uint64
	for _, p := range s {
		u |= p.A | p.B
	}
	return bits.Len64(u)
}

// col is a partition of the pairs: the colour is the number of pairs in earlier cells
func stabilize(s sys, n int, col []int) {
	t := len(s)
	pc := make([]uint64, n)
	h := make([]uint64, t)
	for {
		for v := 0; v < n; v++ {
			var x uint64
			for i, p := range s {
				if p.A>>uint(v)&1 == 1 {
					x += scramble(uint64(col[i])*3 + 1)
				} else if p.B>>uint(v)&1 == 1 {
					x += scramble(uint64(col[i])*3 + 2)
				}
			}
			pc[v] = scramble(x)
		}
		for i, p := range s {
			var x uint64
			for m := p.A; m != 0; m &= m - 1 {
				x += scramble(pc[bits.TrailingZeros64(m)] ^ 0x1111)
			}
			for m := p.B; m != 0; m &= m - 1 {
				x += scramble(pc[bits.TrailingZeros64(m)] ^ 0x2222)
			}
			h[i] = x
		}
		idx := make([]int, t)
		for i := range idx {
			idx[i] = i
		}
		sort.Slice(idx, func(x, y int) bool {
			if col[idx[x]] != col[idx[y]] {
				return col[idx[x]] < col[idx[y]]
			}
			return h[idx[x]] < h[idx[y]]
		})
		nc := make([]int, t)
		c := 0
		for q, i := range idx {
			if q > 0 && (col[i] != col[idx[q-1]] || h[i] != h[idx[q-1]]) {
				c = q
			}
			nc[i] = c
		}
		same := true
		for i := range nc {
			if nc[i] != col[i] {
				same = false
			}
			col[i] = nc[i]
		}
		if same {
			return
		}
	}
}

func columns(s sys, n int, col []int) string {
	codes := make([]uint32, n)
	for i, p := range s {
		sh := uint(2 * col[i])
		for m := p.A; m != 0; m &= m - 1 {
			codes[bits.TrailingZeros64(m)] |= 1 << sh
		}
		for m := p.B; m != 0; m &= m - 1 {
			codes[bits.TrailingZeros64(m)] |= 2 << sh
		}
	}
	sort.Slice(codes, func(x, y int) bool { return codes[x] < codes[y] })
	b := make([]byte, 0, 4*n)
	for _, c := range codes {
		if c == 0 {
			continue // a number that is no point of the system (a gap in the numbers of the data file) is left out
		}
		b = append(b, byte(c>>24), byte(c>>16), byte(c>>8), byte(c))
	}
	return string(b)
}

func branch(s sys, n int, col []int, best *string) {
	stabilize(s, n, col)
	t := len(s)
	cnt := make([]int, t+1)
	for _, c := range col {
		cnt[c]++
	}
	cell := -1
	for c := 0; c < t; c++ {
		if cnt[c] > 1 {
			cell = c
			break
		}
	}
	if cell < 0 {
		x := columns(s, n, col)
		if *best == "" || x < *best {
			*best = x
		}
		return
	}
	for i := 0; i < t; i++ {
		if col[i] == cell {
			c2 := make([]int, t)
			copy(c2, col)
			for k := range c2 {
				if k != i && c2[k] == cell {
					c2[k] = cell + 1
				}
			}
			branch(s, n, c2, best)
		}
	}
}

func certificate(s sys) string {
	b := ""
	branch(s, npts(s), make([]int, len(s)), &b)
	return b
}

func fromCertificate(c string, t int) sys {
	s := make(sys, t)
	for v := 0; v*4 < len(c); v++ {
		x := uint32(c[4*v])<<24 | uint32(c[4*v+1])<<16 | uint32(c[4*v+2])<<8 | uint32(c[4*v+3])
		for i := 0; i < t; i++ {
			switch x >> uint(2*i) & 3 {
			case 1:
				s[i].A |= 1 << uint(v)
			case 2:
				s[i].B |= 1 << uint(v)
			}
		}
	}
	return s
}

// f for all subsets with at most k of the points 0, ..., n-1
func smallSets(n, k int, f func(uint64)) {
	for j := 0; j <= k; j++ {
		var rec func(st, left int, m uint64)
		rec = func(st, left int, m uint64) {
			if left == 0 {
				f(m)
				return
			}
			for v := st; v <= n-left; v++ {
				rec(v+1, left-1, m|1<<uint(v))
			}
		}
		rec(0, j, 0)
	}
}

// f for all pairs that can be added; the new points have the numbers n, n+1, ...
func addPair(s sys, a, b int, f func(pair)) {
	n := npts(s)
	if len(s) >= 16 || n+a+b > 64 {
		panic("more than 16 pairs or 64 points: the masks have 32 and 64 bits")
	}
	var As, Bs []uint64
	smallSets(n, a, func(m uint64) {
		for _, p := range s {
			if p.B&m == 0 {
				return
			}
		}
		As = append(As, m)
	})
	smallSets(n, b, func(m uint64) {
		for _, p := range s {
			if p.A&m == 0 {
				return
			}
		}
		Bs = append(Bs, m)
	})
	for _, A := range As {
		for _, B := range Bs {
			if A&B != 0 {
				continue
			}
			na := a - bits.OnesCount64(A)
			nb := b - bits.OnesCount64(B)
			f(pair{A | (1<<uint(na)-1)<<uint(n), B | (1<<uint(nb)-1)<<uint(n+na)})
		}
	}
}

func isSystem(s sys, a, b int) bool {
	for i := range s {
		for l := range s {
			if (s[i].A&s[l].B == 0) != (i == l) {
				return false
			}
		}
		if bits.OnesCount64(s[i].A) != a || bits.OnesCount64(s[i].B) != b {
			return false
		}
	}
	return true
}

func parseSet(t string) uint64 {
	var m uint64
	for _, x := range strings.Split(t, ",") {
		v, err := strconv.Atoi(x)
		if err != nil {
			panic(err)
		}
		m |= 1 << uint(v)
	}
	return m
}

func printSet(m uint64) string {
	r := []string{}
	for ; m != 0; m &= m - 1 {
		r = append(r, strconv.Itoa(bits.TrailingZeros64(m)))
	}
	return strings.Join(r, ",")
}

// the systems of type (a,b) in the data file
func fromFile(a, b int) []sys {
	f, err := os.Open("../data/extremal_systems.txt")
	if err != nil {
		panic(err)
	}
	defer f.Close()
	var r []sys
	for in := bufio.NewScanner(f); in.Scan(); {
		w := strings.Fields(in.Text())
		if len(w) < 4 || w[0] != strconv.Itoa(a) || w[1] != strconv.Itoa(b) || w[2] != ":" {
			continue
		}
		s := sys{}
		for _, p := range w[3:] {
			h := strings.Split(p, "|")
			s = append(s, pair{parseSet(h[0]), parseSet(h[1])})
		}
		r = append(r, s)
	}
	return r
}

func enumerate(a, b, max, number int, equal bool) bool {
	fmt.Printf("(a,b) = (%d,%d), equal unions allowed: %v\n", a, b, equal)
	first := pair{1<<uint(a) - 1, (1<<uint(b) - 1) << uint(a)}
	cur := map[string]bool{}
	addPair(sys{first}, a, b, func(p pair) {
		if equal || p.A|p.B != first.A|first.B {
			cur[certificate(sys{first, p})] = true
		}
	})
	t := 2
	for {
		fmt.Printf("  %d pairs: %d systems\n", t, len(cur))
		next := map[string]bool{}
		for c := range cur {
			s := fromCertificate(c, t)
			addPair(s, a, b, func(p pair) {
				next[certificate(append(append(sys{}, s...), p))] = true
			})
		}
		if len(next) == 0 {
			break
		}
		cur = next
		t++
	}
	last := []string{}
	for c := range cur {
		last = append(last, c)
	}
	sort.Strings(last)
	valid := true
	for _, c := range last {
		s := fromCertificate(c, t)
		valid = valid && isSystem(s, a, b)
		fmt.Printf("    on %d points:", npts(s))
		for _, p := range s {
			fmt.Printf(" %s|%s", printSet(p.A), printSet(p.B))
		}
		fmt.Println()
	}
	right := t == max && len(last) == number
	fmt.Printf("  at most %d pairs, %d systems with %d pairs, all valid: %v; as expected (%d, %d): %v\n",
		t, len(last), t, valid, max, number, right)
	if file := fromFile(a, b); len(file) > 0 {
		found := map[string]bool{}
		for _, s := range file {
			if c := certificate(s); cur[c] {
				found[c] = true
			}
		}
		same := len(file) == len(last) && len(found) == len(last)
		fmt.Printf("  data/extremal_systems.txt has exactly these systems: %v\n", same)
		right = right && same
	}
	return right && valid
}

func main() {
	types := [][]int{{2, 1, 2, 1}, {3, 1, 3, 2}, {4, 1, 4, 4}, {5, 1, 5, 6}, {2, 2, 5, 1}, {3, 2, 8, 2}, {4, 2, 13, 1}}
	args := os.Args[1:]
	equal := len(args) == 5 && args[4] == "equal"
	if equal {
		args = args[:4]
	}
	if len(args) == 4 {
		e := []int{}
		for _, x := range args {
			v, err := strconv.Atoi(x)
			if err != nil {
				panic(err)
			}
			e = append(e, v)
		}
		types = [][]int{e}
	} else if len(args) != 1 || args[0] != "all" {
		fmt.Println("arguments: all | a b max number [equal]")
		os.Exit(2)
	}
	failed := 0
	for _, e := range types {
		if !enumerate(e[0], e[1], e[2], e[3], equal) {
			failed++
		}
	}
	if failed > 0 {
		fmt.Println("FAIL")
		os.Exit(1)
	}
	fmt.Println("PASS")
}
