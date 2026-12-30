// All set-pair systems of type (a,b) with unequal unions up to isomorphism, on any ground set (Remark 6.3).
//
// usage: go run -C set_pairs_a . all                   the seven types of the README
//        go run -C set_pairs_a . a b max number        is max the largest number of pairs, attained by number systems?
//        go run -C set_pairs_a . a b max number equal  the same with equal unions allowed
//
// The systems with k+1 pairs are made from those with k pairs by adding one pair in every possible way, new points
// included. A system with k pairs is stored as the list of its points; a point is a word of 2-bit letters, letter i
// being 0, 1 or 2 if the point is in neither set of pair i, in A_i, or in B_i. The canonical form is the least
// sorted list of words over the orders of the pairs that are left after refinement of colours and branching.
// The largest systems are compared with ../data/extremal_systems.txt.
package main

import (
	"fmt"
	"os"
	"sort"
	"strconv"
	"strings"
)

type system []uint32

func letter(c uint32, i int) uint32 { return c >> (2 * uint(i)) & 3 }

func mix(a, b uint64) uint64 {
	x := a*0x9E3779B97F4A7C15 ^ (b + 0x7F4A7C159E3779B9 + (a << 6) + (a >> 2))
	x ^= x >> 31
	x *= 0xBF58476D1CE4E5B9
	x ^= x >> 27
	return x
}

func refine(s system, k int, pc []uint64) {
	qc := make([]uint64, len(s))
	for round := 0; round < 3; round++ {
		for j, c := range s {
			var sum uint64
			for i := 0; i < k; i++ {
				if l := letter(c, i); l != 0 {
					sum += mix(pc[i]+uint64(l), 77)
				}
			}
			qc[j] = mix(qc[j], sum)
		}
		for i := 0; i < k; i++ {
			var sum uint64
			for j, c := range s {
				if l := letter(c, i); l != 0 {
					sum += mix(qc[j]+uint64(l), 99)
				}
			}
			pc[i] = mix(pc[i], sum)
		}
	}
}

// If two pairs share a colour, all members of the first such class are tried. The set of orders that are reached
// depends only on the isomorphism class, whatever the colours are, so the least word list is a canonical form.
func canon(s system, k int) string {
	best := system{}
	cur := make(system, len(s))
	idx := make([]int, k)
	var search func(pc0 []uint64)
	search = func(pc0 []uint64) {
		pc := append([]uint64{}, pc0...)
		refine(s, k, pc)
		for i := range idx {
			idx[i] = i
		}
		sort.Slice(idx, func(x, y int) bool { return pc[idx[x]] < pc[idx[y]] })
		for q := 0; q+1 < k; q++ {
			if pc[idx[q]] == pc[idx[q+1]] {
				col := pc[idx[q]]
				for i := 0; i < k; i++ {
					if pc[i] == col {
						p2 := append([]uint64{}, pc...)
						p2[i] = mix(col, 12345)
						search(p2)
					}
				}
				return
			}
		}
		for j, c := range s {
			var d uint32
			for i := 0; i < k; i++ {
				d |= letter(c, idx[i]) << (2 * uint(i))
			}
			cur[j] = d
		}
		sort.Slice(cur, func(x, y int) bool { return cur[x] < cur[y] })
		less := len(best) == 0
		if !less {
			for j := range cur {
				if cur[j] != best[j] {
					less = cur[j] < best[j]
					break
				}
			}
		}
		if less {
			best = append(best[:0], cur...)
		}
	}
	search(make([]uint64, k))
	b := make([]byte, 0, 4*len(best))
	for _, c := range best {
		b = append(b, byte(c), byte(c>>8), byte(c>>16), byte(c>>24))
	}
	return string(b)
}

func decode(k string) system {
	s := make(system, len(k)/4)
	for j := range s {
		s[j] = uint32(k[4*j]) | uint32(k[4*j+1])<<8 | uint32(k[4*j+2])<<16 | uint32(k[4*j+3])<<24
	}
	return s
}

// all ways to add one pair to a system with k pairs; s is sorted, equal words are points that can be exchanged
func extend(s system, k, a, b int, emit func(system)) {
	var cl []uint32
	var mu []int
	for _, c := range s {
		if len(cl) > 0 && cl[len(cl)-1] == c {
			mu[len(mu)-1]++
		} else {
			cl = append(cl, c)
			mu = append(mu, 1)
		}
	}
	hasA := make([]uint32, len(cl))
	hasB := make([]uint32, len(cl))
	for j, c := range cl {
		for i := 0; i < k; i++ {
			switch letter(c, i) {
			case 1:
				hasA[j] |= 1 << uint(i)
			case 2:
				hasB[j] |= 1 << uint(i)
			}
		}
	}
	x := make([]int, len(cl)) // number of points of each class in the new sets A and B
	y := make([]int, len(cl))
	// ra, rb: points still to choose; needA, needB: pairs whose B (whose A) the new A (the new B) has not met yet
	var rec func(j, ra, rb int, needA, needB uint32)
	rec = func(j, ra, rb int, needA, needB uint32) {
		if needA != 0 && ra == 0 || needB != 0 && rb == 0 {
			return
		}
		if j == len(cl) {
			if needA != 0 || needB != 0 {
				return
			}
			t := make(system, 0, len(s)+ra+rb)
			for q, c := range cl {
				for z := 0; z < mu[q]; z++ {
					d := c
					if z < x[q] {
						d |= 1 << (2 * uint(k))
					} else if z < x[q]+y[q] {
						d |= 2 << (2 * uint(k))
					}
					t = append(t, d)
				}
			}
			for z := 0; z < ra; z++ { // the other points are new
				t = append(t, 1<<(2*uint(k)))
			}
			for z := 0; z < rb; z++ {
				t = append(t, 2<<(2*uint(k)))
			}
			emit(t)
			return
		}
		for p := 0; p <= mu[j] && p <= ra; p++ {
			for q := 0; p+q <= mu[j] && q <= rb; q++ {
				x[j], y[j] = p, q
				na, nb := needA, needB
				if p > 0 {
					na &^= hasB[j]
				}
				if q > 0 {
					nb &^= hasA[j]
				}
				rec(j+1, ra-p, rb-q, na, nb)
			}
		}
		x[j], y[j] = 0, 0
	}
	all := uint32(1)<<uint(k) - 1
	rec(0, a, b, all, all)
}

// canonical forms of the systems of type (a,b) in the data file, and the number of lines of this type
func listed(a, b int) (map[string]bool, int) {
	text, err := os.ReadFile("../data/extremal_systems.txt")
	if err != nil {
		panic(err)
	}
	r := map[string]bool{}
	lines := 0
	for _, line := range strings.Split(string(text), "\n") {
		head, tail, _ := strings.Cut(strings.TrimSpace(line), ":")
		if strings.TrimSpace(head) != fmt.Sprintf("%d %d", a, b) {
			continue
		}
		words := map[string]uint32{}
		pairs := strings.Fields(tail)
		for i, p := range pairs {
			A, B, _ := strings.Cut(p, "|")
			for _, x := range strings.Split(A, ",") {
				words[x] |= 1 << (2 * uint(i))
			}
			for _, x := range strings.Split(B, ",") {
				words[x] |= 2 << (2 * uint(i))
			}
		}
		s := system{}
		for _, c := range words {
			s = append(s, c)
		}
		r[canon(s, len(pairs))] = true
		lines++
	}
	return r, lines
}

func show(s system, k int) string {
	out := fmt.Sprintf("    %d points:", len(s))
	for i := 0; i < k; i++ {
		var A, B []string
		for j, c := range s {
			switch letter(c, i) {
			case 1:
				A = append(A, strconv.Itoa(j))
			case 2:
				B = append(B, strconv.Itoa(j))
			}
		}
		out += " " + strings.Join(A, ",") + "|" + strings.Join(B, ",")
	}
	return out
}

func check(a, b, max, number int, equal bool) bool {
	kind := "unequal unions"
	if equal {
		kind = "equal unions allowed"
	}
	fmt.Printf("type (%d,%d), %s\n", a, b, kind)
	first := system{}
	for i := 0; i < b; i++ {
		first = append(first, 2)
	}
	for i := 0; i < a; i++ {
		first = append(first, 1)
	}
	level := map[string]bool{canon(first, 1): true}
	k := 1
	for {
		if k >= 16 {
			panic("more than 16 pairs: a word of 2-bit letters has 32 bits")
		}
		next := map[string]bool{}
		for key := range level {
			s := decode(key)
			sort.Slice(s, func(x, y int) bool { return s[x] < s[y] })
			extend(s, k, a, b, func(t system) {
				if !equal && k == 1 && len(t) == a+b {
					return // the first two unions are different
				}
				next[canon(t, k+1)] = true
			})
		}
		if len(next) == 0 {
			break
		}
		level = next
		k++
		fmt.Printf("  systems with %d pairs: %d\n", k, len(level))
	}
	keys := []string{}
	for key := range level {
		keys = append(keys, key)
	}
	sort.Strings(keys)
	fmt.Printf("  largest number of pairs: %d, attained by %d systems\n", k, len(keys))
	for _, key := range keys {
		fmt.Println(show(decode(key), k))
	}
	ok := k == max && len(keys) == number
	fmt.Printf("  expected %d pairs and %d systems: %v\n", max, number, ok)
	if l, lines := listed(a, b); lines > 0 {
		same := len(l) == len(level) && lines == len(level)
		for key := range l {
			same = same && level[key]
		}
		fmt.Printf("  the same systems as in data/extremal_systems.txt: %v\n", same)
		ok = ok && same
	}
	return ok
}

func main() {
	ok := true
	if len(os.Args) == 2 && os.Args[1] == "all" {
		for _, e := range [][4]int{{2, 1, 2, 1}, {3, 1, 3, 2}, {4, 1, 4, 4}, {5, 1, 5, 6}, {2, 2, 5, 1}, {3, 2, 8, 2}, {4, 2, 13, 1}} {
			ok = check(e[0], e[1], e[2], e[3], false) && ok
		}
	} else if len(os.Args) == 5 || len(os.Args) == 6 && os.Args[5] == "equal" {
		var v [4]int
		for i := range v {
			var err error
			if v[i], err = strconv.Atoi(os.Args[i+1]); err != nil {
				panic(err)
			}
		}
		ok = check(v[0], v[1], v[2], v[3], len(os.Args) == 6)
	} else {
		fmt.Println("arguments: all | a b max number [equal]")
		os.Exit(2)
	}
	if !ok {
		fmt.Println("FAIL")
		os.Exit(1)
	}
	fmt.Println("PASS")
}
