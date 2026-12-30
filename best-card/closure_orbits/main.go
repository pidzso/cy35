// The families F and F' (Section 2 of the paper) for a small type (a,b,e), over all boxes (X,Y), with one table row for each
// orbit of Bob's sets Y under the permutations of the bad cards. A pass for Alice lets the sets X grow, a pass for Bob the sets Y;
// the passes alternate and begin with Alice, so after r passes the marked boxes are those that can be solved with r announcements,
// where the player of pass r speaks first.
// usage: go run -C closure_orbits . a b e unsolvable    PASS if the box of all hands is never marked, for F and for F'
//
//	go run -C closure_orbits . a b e solvable r    PASS if it is marked in pass r and not earlier, for F and for F'
package main

import (
	"fmt"
	"math/bits"
	"os"
)

var a, b, e, n int
var AH, BH []uint32 // hands as sets of cards

func subsets(n, k int) []uint32 {
	var r []uint32
	for m := uint32(0); m < 1<<uint(n); m++ {
		if bits.OnesCount32(m) == k {
			r = append(r, m)
		}
	}
	return r
}

func perms(xs []int) [][]int {
	if len(xs) == 0 {
		return [][]int{{}}
	}
	var r [][]int
	for i := range xs {
		rest := append(append([]int{}, xs[:i]...), xs[i+1:]...)
		for _, p := range perms(rest) {
			r = append(r, append([]int{xs[i]}, p...))
		}
	}
	return r
}

// side: the deals seen by one player; i is a hand of this player, j a hand of the other one
type side struct {
	val   [][]int    // val[i][j] = best card of the deal, -1 if the hands are not disjoint
	nb    []uint32   // nb[i] = the hands j disjoint from i
	nbO   []uint32   // nbO[j] = the hands i disjoint from j
	byVal [][]uint32 // byVal[j][v] = the hands i for which the best card of the deal with j is v
	pairs [][][3]int // for each hand of Eve: the deals (i, j, 0 if the first player owns the best card, else 1)
}

func build(own, oth []uint32) *side {
	s := &side{val: make([][]int, len(own)), nb: make([]uint32, len(own)), nbO: make([]uint32, len(oth)), byVal: make([][]uint32, len(oth))}
	for j := range s.byVal {
		s.byVal[j] = make([]uint32, e+1)
	}
	ei := map[uint32]int{}
	for i, x := range own {
		s.val[i] = make([]int, len(oth))
		for j, y := range oth {
			s.val[i][j] = -1
			if x&y != 0 {
				continue
			}
			best := bits.TrailingZeros32(x | y)
			s.val[i][j] = best
			s.nb[i] |= 1 << uint(j)
			s.nbO[j] |= 1 << uint(i)
			s.byVal[j][best] |= 1 << uint(i)
			k, ok := ei[x|y]
			if !ok {
				k = len(s.pairs)
				ei[x|y] = k
				s.pairs = append(s.pairs, nil)
			}
			s.pairs[k] = append(s.pairs[k], [3]int{i, j, int(y >> uint(best) & 1)})
		}
	}
	return s
}

// ctx: the data for a fixed set O of hands of the other player
type ctx struct {
	informed uint32      // own hands informed over O
	inf      [][]uint32  // for each j in O that is not informed over everything: its own partners, one set for each best card
	nb       []uint32    // for the same j: all own partners
	sec      [][2]uint32 // for each hand of Eve: own hands in deals with owner "own" and with owner "other"
}

func (s *side) prep(O uint32, c *ctx) {
	c.informed = 0
	for i := range s.nb {
		v, ok := -1, true
		for t := s.nb[i] & O; t != 0 && ok; t &= t - 1 {
			w := s.val[i][bits.TrailingZeros32(t)]
			ok = v == -1 || v == w
			v = w
		}
		if ok {
			c.informed |= 1 << uint(i)
		}
	}
	c.inf, c.nb, c.sec = c.inf[:0], c.nb[:0], c.sec[:0]
	for t := O; t != 0; t &= t - 1 {
		j := bits.TrailingZeros32(t)
		var cl []uint32
		for _, m := range s.byVal[j] {
			if m != 0 {
				cl = append(cl, m)
			}
		}
		if len(cl) > 1 {
			c.inf = append(c.inf, cl)
			c.nb = append(c.nb, s.nbO[j])
		}
	}
	for _, ps := range s.pairs {
		var p [2]uint32
		for _, q := range ps {
			if O>>uint(q[1])&1 == 1 {
				p[q[2]] |= 1 << uint(q[0])
			}
		}
		if p[0]|p[1] != 0 {
			c.sec = append(c.sec, p)
		}
	}
}

// stop: (X,O) is secure and the hands R, a part of X, may stop. With R = X this says that (X,O) is a good leaf.
func (c *ctx) stop(X, R uint32) bool {
	if R&^c.informed != 0 {
		return false
	}
	for _, p := range c.sec {
		if (X&p[0] != 0) != (X&p[1] != 0) {
			return false
		}
	}
	for k, cl := range c.inf {
		if R&c.nb[k] == 0 {
			continue
		}
		cnt := 0
		for _, m := range cl {
			if X&m != 0 {
				cnt++
			}
		}
		if cnt > 1 {
			return false
		}
	}
	return true
}

// unions: v[X] becomes the union of all sets v[X'], X' a subset of X
func unions(v []uint32, nb int) {
	for i := 0; i < nb; i++ {
		st := 1 << uint(i)
		for base := 0; base < len(v); base += 2 * st {
			lo, hi := v[base:base+st], v[base+st:base+2*st]
			for j, x := range lo {
				hi[j] |= x
			}
		}
	}
}

// run returns the pass in which the box of all hands is marked (and stops there), 0 if it is never marked
func run(silent bool) int {
	nA, nB := len(AH), len(BH)
	var bad []int
	for c := e + 1; c < n; c++ {
		bad = append(bad, c)
	}
	ia, ib := map[uint32]int{}, map[uint32]int{}
	for i, h := range AH {
		ia[h] = i
	}
	for i, h := range BH {
		ib[h] = i
	}
	// each permutation of the bad cards acts on sets of hands; the action is stored in tables for the lower and the upper bits
	const LO = 10
	type gp struct{ xl, xh, yl, yh []uint32 }
	var G []gp
	for _, p := range perms(bad) {
		move := func(H []uint32, idx map[uint32]int) []int {
			q := make([]int, len(H))
			for i, h := range H {
				r := h & (1<<uint(e+1) - 1)
				for k, c := range bad {
					if h>>uint(c)&1 == 1 {
						r |= 1 << uint(p[k])
					}
				}
				q[i] = idx[r]
			}
			return q
		}
		tab := func(q []int, off int) []uint32 {
			t := make([]uint32, 1<<LO)
			for m := range t {
				for i := 0; i < LO; i++ {
					if m>>uint(i)&1 == 1 && i+off < len(q) {
						t[m] |= 1 << uint(q[i+off])
					}
				}
			}
			return t
		}
		pa, pb := move(AH, ia), move(BH, ib)
		G = append(G, gp{tab(pa, 0), tab(pa, LO), tab(pb, 0), tab(pb, LO)})
	}
	gx := func(g int, X uint32) uint32 { return G[g].xl[X&1023] | G[g].xh[X>>LO] }
	gy := func(g int, Y uint32) uint32 { return G[g].yl[Y&1023] | G[g].yh[Y>>LO] }
	NX, NY := uint32(1)<<uint(nA), uint32(1)<<uint(nB)
	orb, gOf := make([]int32, NY), make([]uint8, NY) // orbit of Y, and a permutation that takes Y to the representative
	for i := range orb {
		orb[i] = -1
	}
	var reps []uint32
	var size []int
	var stab [][]int
	for Y := uint32(0); Y < NY; Y++ {
		if orb[Y] >= 0 {
			continue
		}
		var st []int
		cnt := 0
		for g := range G {
			Z := gy(g, Y)
			if Z == Y {
				st = append(st, g)
			}
			if orb[Z] < 0 {
				cnt++
			}
			orb[Z] = int32(len(reps))
		}
		reps, size, stab = append(reps, Y), append(size, cnt), append(stab, st)
	}
	for Y := uint32(0); Y < NY; Y++ {
		for g := range G {
			if gy(g, Y) == reps[orb[Y]] {
				gOf[Y] = uint8(g)
				break
			}
		}
	}
	words := (int(NX) + 63) / 64
	F := make([][]uint64, len(reps)) // F[k]: bit X is set if (X, reps[k]) is marked
	for k := range F {
		F[k] = make([]uint64, words)
	}
	has := func(f []uint64, X uint32) bool { return f[X>>6]>>(X&63)&1 == 1 }
	put := func(f []uint64, X uint32) { f[X>>6] |= 1 << (X & 63) }
	dirtyY, dirtyX := make([]bool, len(reps)), make([]uint64, words) // what changed since it was last used
	sA, sB := build(AH, BH), build(BH, AH)
	var c ctx
	for k, Y := range reps { // good leaves
		sA.prep(Y, &c)
		dirtyY[k] = true
		for X := c.informed; ; X = (X - 1) & c.informed {
			if c.stop(X, X) {
				put(F[k], X)
				put(dirtyX, X)
			}
			if X == 0 {
				break
			}
		}
	}
	count := func() (all int) {
		for k := range F {
			for _, w := range F[k] {
				all += bits.OnesCount64(w) * size[k]
			}
		}
		return
	}
	fmt.Printf("  %d permutations, %d orbits of sets Y, good leaves %d\n", len(G), len(reps), count())
	full := func() bool { return has(F[orb[NY-1]], NX-1) }
	hv, hw, mem := make([]uint32, NX), make([]uint32, NY), make([]bool, NY)
	done, img := make([]uint64, words), make([]uint32, len(G))
	idle, before := 0, count()
	for pass := 1; idle < 2; pass++ {
		if pass%2 == 1 { // Alice
			for k, Y := range reps {
				if !dirtyY[k] {
					continue
				}
				dirtyY[k] = false
				fk := F[k]
				for X := range hv {
					hv[X] = 0
					if has(fk, uint32(X)) {
						hv[X] = uint32(X)
					}
				}
				unions(hv, nA)
				if silent {
					sA.prep(Y, &c)
				}
				for X := uint32(0); X < NX; X++ {
					if has(fk, X) {
						continue
					}
					R := X &^ hv[X]
					if R == 0 || silent && c.stop(X, R) {
						put(fk, X)
						put(dirtyX, X)
						if R != 0 {
							dirtyY[k] = true
						}
					}
				}
			}
		} else { // Bob, one X from each orbit
			for i := range done {
				done[i] = 0
			}
			for X := uint32(0); X < NX; X++ {
				if has(done, X) {
					continue
				}
				dirty := false
				for g := range G {
					img[g] = gx(g, X)
					put(done, img[g])
					dirty = dirty || has(dirtyX, img[g])
				}
				if !dirty {
					continue
				}
				for _, Z := range img {
					dirtyX[Z>>6] &^= 1 << (Z & 63)
				}
				for Y := range hw {
					mem[Y] = has(F[orb[Y]], img[gOf[Y]])
					hw[Y] = 0
					if mem[Y] {
						hw[Y] = uint32(Y)
					}
				}
				unions(hw, nB)
				if silent {
					sB.prep(X, &c)
				}
				for Y := uint32(0); Y < NY; Y++ {
					if mem[Y] {
						continue
					}
					R := Y &^ hw[Y]
					if R == 0 || silent && c.stop(Y, R) {
						k := orb[Y]
						for _, g := range stab[k] {
							put(F[k], gx(g, img[gOf[Y]]))
						}
						dirtyY[k] = true
						if R != 0 {
							put(dirtyX, X)
						}
					}
				}
			}
		}
		now := count()
		fmt.Printf("  pass %d (%s): added %d, box of all hands marked: %v\n", pass, []string{"Bob", "Alice"}[pass%2], now-before, full())
		if full() {
			return pass
		}
		if now == before {
			idle++
		} else {
			idle = 0
		}
		before = now
	}
	fmt.Printf("  marked boxes %d\n", before)
	return 0
}

func main() {
	want := 0
	if len(os.Args) > 4 {
		fmt.Sscan(os.Args[1], &a)
		fmt.Sscan(os.Args[2], &b)
		fmt.Sscan(os.Args[3], &e)
	}
	if len(os.Args) > 5 {
		fmt.Sscan(os.Args[5], &want)
	}
	if a < 1 || b < 1 || e < 1 || (os.Args[4] != "solvable" || want == 0) && os.Args[4] != "unsolvable" {
		fmt.Println("usage: closure_orbits a b e unsolvable | closure_orbits a b e solvable r")
		os.Exit(2)
	}
	n = a + b + e
	AH, BH = subsets(n, a), subsets(n, b)
	if len(AH) > 20 || len(BH) > 20 {
		fmt.Println("at most 20 hands for each player")
		os.Exit(2)
	}
	ok := true
	for _, silent := range []bool{false, true} {
		fmt.Printf("type (%d,%d,%d), %s stops, %d x %d hands\n", a, b, e, map[bool]string{true: "silent", false: "public"}[silent], len(AH), len(BH))
		first := run(silent)
		if first == 0 {
			fmt.Println("  the box of all hands is not marked: unsolvable")
		} else {
			fmt.Printf("  the box of all hands is first marked in pass %d\n", first)
		}
		ok = ok && first == want
	}
	if !ok {
		fmt.Println("FAIL")
		os.Exit(1)
	}
	fmt.Println("PASS")
}
