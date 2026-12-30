// Weak capacity of a small signature (s_1,...,s_k;d), second program: decides whether the full box is in F_N.
//
// usage: go run -C weak_capacity_b . table          the nine entries of Table 2
//        go run -C weak_capacity_b . theorem-a      four values of Theorem A
//        go run -C weak_capacity_b . w d s1 ... sk  is wcap(s1,...,sk;d) = w?
//
// A box is a pair (Y, Z): Y is the set of hands of player 1, taken only up to permutations of the deck, and Z is
// the bit mask of the sets of hands of the players 2,...,k side by side (at most 23 bits). The sets Y are taken by
// size, and for each Y the masks Z in increasing order. The tables are kept for two sizes of Y only.
package main

import (
	"fmt"
	"math/bits"
	"os"
	"sort"
	"strconv"
)

func subsets(d, k int) []uint32 {
	var r []uint32
	for m := uint32(0); m < 1<<uint(d); m++ {
		if bits.OnesCount32(m) == k {
			r = append(r, m)
		}
	}
	return r
}

func permutations(n int) [][]int {
	var res [][]int
	p := make([]int, n)
	used := make([]bool, n)
	var rec func(i int)
	rec = func(i int) {
		if i == n {
			res = append(res, append([]int{}, p...))
			return
		}
		for v := 0; v < n; v++ {
			if !used[v] {
				used[v] = true
				p[i] = v
				rec(i + 1)
				used[v] = false
			}
		}
	}
	rec(0)
	return res
}

func move(p []int, m uint32) uint32 {
	var r uint32
	for ; m != 0; m &= m - 1 {
		r |= 1 << uint(p[bits.TrailingZeros32(m)])
	}
	return r
}

func decide(N, d int, s []int) bool {
	k := len(s)
	H := make([][]uint32, k)
	id := make([]map[uint32]int, k)
	off := make([]int, k)
	block := make([]uint32, k)
	nz := 0
	for i := 0; i < k; i++ {
		H[i] = subsets(d, s[i])
		id[i] = map[uint32]int{}
		for j, m := range H[i] {
			id[i][m] = j
		}
		if i > 0 {
			off[i] = nz
			block[i] = (uint32(1)<<uint(len(H[i])) - 1) << uint(nz)
			nz += len(H[i])
		}
	}
	if nz > 23 || len(H[0]) > 31 {
		panic("too large")
	}
	n1 := len(H[0])
	blockOf := make([]uint32, nz)
	for i := 1; i < k; i++ {
		for j := range H[i] {
			blockOf[off[i]+j] = block[i]
		}
	}
	// the deals that contain a given hand of player 1, as masks over Z
	deals := make([][]uint32, n1)
	for x, m := range H[0] {
		var rec func(i int, used, z uint32)
		rec = func(i int, used, z uint32) {
			if i == k {
				deals[x] = append(deals[x], z)
				return
			}
			for j, h := range H[i] {
				if h&used == 0 {
					rec(i+1, used|h, z|1<<uint(off[i]+j))
				}
			}
		}
		rec(1, m, 0)
	}
	P := permutations(d)
	p1 := make([][]uint8, len(P)) // action on the hands of player 1
	for q, p := range P {
		p1[q] = make([]uint8, n1)
		for i, m := range H[0] {
			p1[q][i] = uint8(id[0][move(p, m)])
		}
	}
	// the least image of Y under the permutations, and a permutation that gives it
	canon := func(y uint32) (uint32, int) {
		best, bk := ^uint32(0), 0
		for q := range P {
			var r uint32
			for t := y; t != 0; t &= t - 1 {
				r |= 1 << p1[q][bits.TrailingZeros32(t)]
			}
			if r < best {
				best, bk = r, q
			}
		}
		return best, bk
	}
	levels := make([][]uint32, n1+1) // representatives of the sets Y with l members
	levels[0] = []uint32{0}
	for l := 1; l <= n1; l++ {
		set := map[uint32]bool{}
		for _, y := range levels[l-1] {
			for i := 0; i < n1; i++ {
				if y>>uint(i)&1 == 0 {
					c, _ := canon(y | 1<<uint(i))
					set[c] = true
				}
			}
		}
		for c := range set {
			levels[l] = append(levels[l], c)
		}
		sort.Slice(levels[l], func(i, j int) bool { return levels[l][i] < levels[l][j] })
	}
	total := 1 << uint(nz)
	const CH = 12
	type part struct { // Y without one hand
		t0, t1 []uint32 // Z -> image of Z
		arr    []uint32
		inv    []uint32
	}
	var prev map[uint32][]uint32
	comp := make([]uint32, 0, 64)
	classes, answer := 0, false
	for l := 0; l <= n1; l++ {
		cur := map[uint32][]uint32{}
		for _, y := range levels[l] {
			classes++
			var ps []part
			var ds []uint32 // deals for each hand in Y, one after the other
			var st []int
			for t := y; t != 0; t &= t - 1 {
				i := bits.TrailingZeros32(t)
				st = append(st, len(ds))
				ds = append(ds, deals[i]...)
				c, q := canon(y &^ (1 << uint(i)))
				pz := make([]uint32, nz)
				for a := 1; a < k; a++ {
					for j, m := range H[a] {
						pz[off[a]+j] = uint32(off[a] + id[a][move(P[q], m)])
					}
				}
				table := func(base int) []uint32 {
					tb := make([]uint32, 1<<CH)
					for v := 1; v < 1<<CH; v++ {
						b := base + bits.TrailingZeros32(uint32(v))
						r := tb[v&(v-1)]
						if b < nz {
							r |= 1 << pz[b]
						}
						tb[v] = r
					}
					return tb
				}
				e := part{t0: table(0), t1: table(CH), arr: prev[c], inv: make([]uint32, n1)}
				for j := 0; j < n1; j++ {
					e.inv[p1[q][j]] = 1 << uint(j)
				}
				ps = append(ps, e)
			}
			st = append(st, len(ds))
			W := make([]uint32, total)  // for each block of Z the union of its subsets with the box in F_N
			U1 := make([]uint32, total) // the same for Y
			for zi := 0; zi < total; zi++ {
				Z := uint32(zi)
				in := false
				var w uint32
				for t := Z; t != 0; t &= t - 1 {
					b := t & -t
					w |= W[Z&^b] & blockOf[bits.TrailingZeros32(b)]
				}
				for i := 1; i < k; i++ {
					if w&block[i] == Z&block[i] {
						in = true // a union of proper parts, or empty
					}
				}
				var u uint32
				if !in {
					for q := range ps {
						e := &ps[q]
						for v := e.arr[e.t0[Z&(1<<CH-1)]|e.t1[Z>>CH]]; v != 0; v &= v - 1 {
							u |= e.inv[bits.TrailingZeros32(v)]
						}
						if u == y {
							break
						}
					}
					in = u == y
				}
				if !in { // components: all deals with the same hand of player 1 are in one of them
					comp = comp[:0]
					for q := 0; q+1 < len(st); q++ {
						var g uint32
						for _, z := range ds[st[q]:st[q+1]] {
							if z&^Z == 0 {
								g |= z
							}
						}
						if g == 0 {
							continue
						}
						o := 0
						for _, c := range comp {
							if c&g != 0 {
								g |= c
							} else {
								comp[o] = c
								o++
							}
						}
						comp = append(comp[:o], g)
					}
					in = len(comp) == 0 || len(comp) >= N
				}
				if in {
					W[zi] = Z
					U1[zi] = y
				} else {
					W[zi] = w
					U1[zi] = u
				}
			}
			cur[y] = U1
			if l == n1 {
				answer = U1[total-1] == y
			}
		}
		prev = cur
	}
	fmt.Printf("  N = %d: %d classes of Y, %d masks Z, full box in F_%d: %v\n", N, classes, total, N, answer)
	return answer
}

func main() {
	entries := map[string][][]int{ // w, d, s_1, ..., s_k
		"table": {{2, 4, 2, 1, 1}, {1, 5, 2, 1, 1}, {1, 6, 2, 1, 1}, {3, 5, 3, 1, 1}, {2, 6, 3, 1, 1},
			{2, 5, 2, 1, 1, 1}, {1, 6, 2, 1, 1, 1}, {3, 5, 2, 2, 1}, {3, 6, 2, 2, 1}},
		"theorem-a": {{4, 5, 2, 2}, {4, 6, 2, 2}, {3, 6, 3, 1}, {8, 6, 3, 2}},
	}
	var list [][]int
	if len(os.Args) == 2 {
		list = entries[os.Args[1]]
	} else if len(os.Args) >= 5 {
		var e []int
		for _, x := range os.Args[1:] {
			v, err := strconv.Atoi(x)
			if err != nil {
				panic(err)
			}
			e = append(e, v)
		}
		list = [][]int{e}
	}
	if len(list) == 0 {
		fmt.Println("arguments: table | theorem-a | w d s1 ... sk")
		os.Exit(2)
	}
	wrong := 0
	for _, e := range list {
		w, d, s := e[0], e[1], e[2:]
		fmt.Printf("hands %v, deck %d, weak capacity %d?\n", s, d, w)
		lower := w < 2 || decide(w, d, s)
		upper := !decide(w+1, d, s)
		if lower && upper {
			fmt.Printf("  yes, the weak capacity is %d\n", w)
		} else {
			fmt.Printf("  NO, the weak capacity is not %d\n", w)
			wrong++
		}
	}
	if wrong > 0 {
		fmt.Println("FAIL")
		os.Exit(1)
	}
	fmt.Println("PASS")
}
