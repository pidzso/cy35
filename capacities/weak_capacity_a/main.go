// Weak capacity of a small signature (s_1,...,s_k;d): decides whether the full box is in the family F_N
// (Definition 2.1 of the paper), by one pass over all boxes.
//
// usage: go run -C weak_capacity_a . table          the nine entries of Table 2
//        go run -C weak_capacity_a . theorem-a      four values of Theorem A
//        go run -C weak_capacity_a . w d s1 ... sk  is wcap(s1,...,sk;d) = w?
//
// A box is a pair (X, Q): X is the set of hands of player 1, a bit mask, and Q holds the sets of hands of all
// other players, side by side in one bit mask. X runs over all masks, Q only over one representative of each
// orbit of the permutations of the deck. Every box comes after all boxes contained in it.
package main

import (
	"fmt"
	"math/bits"
	"os"
	"runtime"
	"strconv"
	"strings"
)

// all s-subsets of {0,...,d-1}, as masks in increasing order
func hands(d, s int) []uint32 {
	if s == 0 {
		return []uint32{0}
	}
	if s > d {
		return nil
	}
	r := hands(d-1, s)
	for _, h := range hands(d-1, s-1) {
		r = append(r, h|1<<uint(d-1))
	}
	return r
}

func perms(d int) [][]int {
	if d == 0 {
		return [][]int{{}}
	}
	r := [][]int{}
	for _, p := range perms(d - 1) {
		for i := 0; i <= len(p); i++ {
			q := append(append(append([]int{}, p[:i]...), d-1), p[i:]...)
			r = append(r, q)
		}
	}
	return r
}

// image of a hand under a permutation of the deck
func image(p []int, h uint32) uint32 {
	r := uint32(0)
	for i, v := range p {
		if h>>uint(i)&1 == 1 {
			r |= 1 << uint(v)
		}
	}
	return r
}

// image of a set of hands under a permutation of the numbers of the hands
func apply(a []uint8, m uint32) uint32 {
	r := uint32(0)
	for m != 0 {
		r |= 1 << a[bits.TrailingZeros32(m)]
		m &= m - 1
	}
	return r
}

// is the full box of the signature (s;d) in F_N?
func fullBoxInF(N, d int, s []int) bool {
	runtime.GC() // frees the tables of the call before
	k := len(s)
	H0 := hands(d, s[0])
	n0 := len(H0)
	idx0 := map[uint32]int{}
	for i, h := range H0 {
		idx0[h] = i
	}
	type hand struct {
		pl int
		h  uint32
	}
	HQ := []hand{} // hands of the other players, one player after the other
	idxQ := make([]map[uint32]int, k)
	pmask := make([]uint32, k) // the bits of player i in Q
	for i := 1; i < k; i++ {
		idxQ[i] = map[uint32]int{}
		for _, h := range hands(d, s[i]) {
			idxQ[i][h] = len(HQ)
			pmask[i] |= 1 << uint(len(HQ))
			HQ = append(HQ, hand{i, h})
		}
	}
	nQ := len(HQ)
	if n0 > 20 || nQ > 21 {
		panic("too large: more than 20 hands of player 1 or more than 21 hands of the others")
	}
	P := perms(d)
	a0 := make([][]uint8, len(P))
	aQ := make([][]uint8, len(P))
	for i, p := range P {
		a0[i] = make([]uint8, n0)
		aQ[i] = make([]uint8, nQ)
		for j, h := range H0 {
			a0[i][j] = uint8(idx0[image(p, h)])
		}
		for j, h := range HQ {
			aQ[i][j] = uint8(idxQ[h.pl][image(p, h.h)])
		}
	}
	// orbits of Q: number of the orbit, and a permutation that sends the representative to Q
	rep := make([]int32, 1<<uint(nQ))
	from := make([]uint32, 1<<uint(nQ)) // uint32: a deck of 9 cards has more than 65535 permutations
	for i := range rep {
		rep[i] = -1
	}
	reps := []uint32{}
	for q := uint32(0); q < 1<<uint(nQ); q++ {
		if rep[q] >= 0 {
			continue
		}
		for i := range P {
			z := apply(aQ[i], q)
			if rep[z] < 0 {
				rep[z] = int32(len(reps))
				from[z] = uint32(i)
			}
		}
		reps = append(reps, q)
	}
	nx := 1 << uint(n0)
	// C[r*nx+X]: for the box (X, reps[r]) and each other player i the union of all subsets of the i-th set for
	// which the box is in F_N; R[X]: the same for X, with Q fixed
	C := make([]uint32, len(reps)*nx)
	R := make([]uint32, nx)
	type child struct { // Q without one hand
		tab  []uint32
		x    [2][1024]uint32 // X -> p^-1 X
		back [3][128]uint32  // bits of Q -> p Q, only for the player who loses the hand
	}
	type deal struct{ q, x uint32 } // hands of the other players, and all hands of player 1 that fit
	inF := 0
	full := false
	for r, q := range reps {
		ch := []*child{}
		for m := q; m != 0; m &= m - 1 {
			b := bits.TrailingZeros32(m)
			qq := q &^ (1 << uint(b))
			c := &child{}
			rr := int(rep[qq])
			if rr >= r {
				panic("order of the boxes")
			}
			c.tab = C[rr*nx : (rr+1)*nx]
			p := int(from[qq])
			inv := make([]uint8, n0)
			for i, v := range a0[p] {
				inv[v] = uint8(i)
			}
			for j := 0; j < 2; j++ {
				for v := uint32(0); v < 1024; v++ {
					vv := v << uint(10*j)
					if vv < uint32(nx) || v == 0 {
						c.x[j][v] = apply(inv, vv)
					}
				}
			}
			for j := 0; j < 3; j++ {
				for v := uint32(0); v < 128; v++ {
					vv := v << uint(7*j)
					if vv < 1<<uint(nQ) {
						c.back[j][v] = apply(aQ[p], vv) & pmask[HQ[b].pl]
					}
				}
			}
			ch = append(ch, c)
		}
		T := []deal{}
		var rec func(i int, used, qm uint32)
		rec = func(i int, used, qm uint32) {
			if i == k {
				x := uint32(0)
				for j, h := range H0 {
					if h&used == 0 {
						x |= 1 << uint(j)
					}
				}
				if x != 0 {
					T = append(T, deal{qm, x})
				}
				return
			}
			for m := q & pmask[i]; m != 0; m &= m - 1 {
				b := bits.TrailingZeros32(m)
				if HQ[b].h&used == 0 {
					rec(i+1, used|HQ[b].h, qm|1<<uint(b))
				}
			}
		}
		rec(1, 0, 0)
		act := make([]deal, 0, len(T))
		row := C[r*nx : (r+1)*nx]
		for X := uint32(0); X < uint32(nx); X++ {
			u := uint32(0)
			for m := X; m != 0; m &= m - 1 {
				u |= R[X&^(m&-m)]
			}
			c := uint32(0)
			for _, w := range ch {
				y := w.x[0][X&1023] | w.x[1][X>>10]
				z := w.tab[y]
				c |= w.back[0][z&127] | w.back[1][z>>7&127] | w.back[2][z>>14]
			}
			in := u == X // a union of proper parts, or empty
			for i := 1; i < k && !in; i++ {
				in = c&pmask[i] == q&pmask[i]
			}
			if !in { // count the components of the deals in the box, up to N
				act = act[:0]
				for _, t := range T {
					if t.x&X != 0 {
						act = append(act, deal{t.q, t.x & X})
					}
				}
				comps := 0
				if len(act) == 0 {
					in = true
				}
				for len(act) > 0 && comps < N {
					g := act[len(act)-1]
					act = act[:len(act)-1]
					for grown := true; grown; {
						grown = false
						j := 0
						for _, t := range act {
							if t.q&g.q != 0 || t.x&g.x != 0 {
								g.q |= t.q
								g.x |= t.x
								grown = true
							} else {
								act[j] = t
								j++
							}
						}
						act = act[:j]
					}
					comps++
				}
				if comps >= N {
					in = true
				}
			}
			if in {
				inF++
				u = X
				c = q
			}
			R[X] = u
			row[X] = c
			if r == len(reps)-1 && X == uint32(nx-1) {
				full = in
			}
		}
	}
	fmt.Printf("  F_%d: %d boxes, %d of them in F_%d; full box in F_%d: %v\n", N, len(reps)*nx, inF, N, N, full)
	return full
}

// w is the weak capacity if the full box is in F_w (for w >= 2) and not in F_(w+1)
func check(w, d int, s []int) bool {
	name := strings.ReplaceAll(strings.Trim(fmt.Sprint(s), "[]"), " ", ",")
	fmt.Printf("signature (%s;%d)\n", name, d)
	ok := w < 2 || fullBoxInF(w, d, s)
	ok = !fullBoxInF(w+1, d, s) && ok
	fmt.Printf("  wcap(%s;%d) = %d: %v\n", name, d, w, ok)
	return ok
}

func main() {
	type entry struct {
		w, d int
		s    []int
	}
	var list []entry
	switch {
	case len(os.Args) == 2 && os.Args[1] == "table":
		list = []entry{{2, 4, []int{2, 1, 1}}, {1, 5, []int{2, 1, 1}}, {1, 6, []int{2, 1, 1}},
			{3, 5, []int{3, 1, 1}}, {2, 6, []int{3, 1, 1}},
			{2, 5, []int{2, 1, 1, 1}}, {1, 6, []int{2, 1, 1, 1}},
			{3, 5, []int{2, 2, 1}}, {3, 6, []int{2, 2, 1}}}
	case len(os.Args) == 2 && os.Args[1] == "theorem-a":
		list = []entry{{4, 5, []int{2, 2}}, {4, 6, []int{2, 2}}, {3, 6, []int{3, 1}}, {8, 6, []int{3, 2}}}
	case len(os.Args) >= 5:
		v := []int{}
		for _, x := range os.Args[1:] {
			n, err := strconv.Atoi(x)
			if err != nil {
				panic(err)
			}
			v = append(v, n)
		}
		list = []entry{{v[0], v[1], v[2:]}}
	default:
		fmt.Println("arguments: table | theorem-a | w d s1 ... sk")
		os.Exit(2)
	}
	ok := true
	for _, e := range list {
		ok = check(e.w, e.d, e.s) && ok
	}
	if !ok {
		fmt.Println("FAIL")
		os.Exit(1)
	}
	fmt.Println("PASS")
}
