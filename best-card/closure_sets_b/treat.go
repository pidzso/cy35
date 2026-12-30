package main

import (
	"math/bits"
	"slices"
)

// The recursion. Fix Y. Call D calm if all deals of D with hands of Y have one class, and B calm in X if all deals of B
// with hands of X have one class. S(Y) is found in two steps.
//
// Step 1, announcements and silent stops of Bob. C'(Y) is the family of the X that are secure over Y and such that for
// each B in Y one of these holds:
//
//	(i)  X is in S(I) for some proper subset I of Y with B in I;
//	(ii) B is calm in X, and every D in X that contains B is calm.
//
// Step 2, announcements and stops of Alice. S(Y) is the least family that contains C'(Y) and every secure X in which
// each D is calm with all B in Y inside D calm in X, or lies in a set Z in S(Y) with Z inside X. The secure boxes in
// which all players are informed are included, no Z is needed for them.
//
// Let new(Y) be the part of S(Y) for which (i) fails for some B in Y. In (i) it is enough to look at new(I): if X is in
// S(I) but not in new(I), then B lies in a proper subset of I with the same property. Only the families new(I) are kept
// for all sizes; S is kept for one size and used as a short cut. For sets in the same class the hands are permuted.
//
// The bound (function shrink). Let F be a set of hands D and T a set such that every Z in C'(Y) that contains F and
// lies in the set allowed so far lies in T. Then T can be made smaller:
//
//	- Z is secure: if one owner is missing in T for a hand of Eve, its deals go;
//	- for a proper subset I let w(I) be the union of the members of new(I) that contain F, cut with T. I can serve only
//	  if F is inside w(I) and, for more than one hand in I, each hand in I has a deal with w(I) (a hand without a deal
//	  could be left out of I, so X would not be in new(I)). Let s(B) be the union of these w(I) over all I with B in I.
//	  If a D in F contains B and is not calm, (ii) fails for B, so T is cut with s(B). Otherwise a D' that contains B and
//	  that is not calm, or has another class at B than a D in F, contradicts (ii), so it goes unless it is in s(B).
//
// If T no longer contains F, there is no such Z. The program first finds, for each D alone, the set pair[D] of hands
// that can be in one Z with D, and the set U of the hands D for which there can be a Z at all. The part of C'(Y) with a
// deal over Y is then computed in pieces: Z contains D_i but none of D_1, ..., D_(i-1); and a piece "F inside Z, Z
// inside T" that takes too many nodes is split again by one more hand D: F with D, or T without D.

var (
	w                    *Bdd
	newSets              = map[uint32]*stored{} // new(Y) for the representatives for which it is not empty
	sBefore, sNow        map[uint32]*stored     // S(Y) for the size before and the present one; not stored if all X in S(Y) have no deal
	explicitBuf          []uint64
)

const (
	explicitLimit = 100     // if at most so many sets X are left, they are tested one by one
	pieceBudget = 200000 // new nodes allowed for a piece before it is split, for sets Y with at most 11 hands
	largeBudget = 1500 // the same for larger sets; both were chosen by the run time, they do not change the result
	smallPiece    = 5       // with at most so many undecided hands a piece is not split
	compactAbove  = 3000000 // nodes after which the workspace is emptied between two steps
)

// a proper subset I of Y with new(I) not empty
type image struct {
	I    uint32
	f    *stored // new of its representative
	g    uint8   // permutation that takes the representative to I
	root uint32  // the part of new(I) that matters in piece number "piece"
	at   int
	with [35]uint64 // with[D]: union of the members of new(I) that contain D
}

func withoutDeal(Y uint32) uint64 {
	r := allA
	for ; Y != 0; Y &= Y - 1 {
		r &^= xOf[bits.TrailingZeros32(Y)]
	}
	return r
}

// for a hand E of Eve that has a deal over Y: the hands of Alice of these deals in which Alice, or Bob, owns the best card
func eveDeals(Y uint32) (r [][2]uint64) {
	for k := range eH {
		var c [2]uint64
		for z := Y; z != 0; z &= z - 1 {
			j := bits.TrailingZeros32(z)
			if i := partner[k][j]; i >= 0 {
				c[btoi(bobOwns[k][j])] |= 1 << uint(i)
			}
		}
		if c[0]|c[1] != 0 {
			r = append(r, c)
		}
	}
	return r
}

func dealsWithAll(I uint32, x uint64) bool {
	for ; I != 0; I &= I - 1 {
		if xOf[bits.TrailingZeros32(I)]&x == 0 {
			return false
		}
	}
	return true
}

func treat(Y uint32) result {
	idle := withoutDeal(Y)
	occ := allA &^ idle
	eve := eveDeals(Y)
	secure := func(T uint64) uint64 { // largest part of T that can be secure
		for {
			before := T
			for _, c := range eve {
				if (T&c[0] != 0) != (T&c[1] != 0) {
					T &^= c[0] | c[1]
				}
			}
			if T == before {
				return T
			}
		}
	}
	calm := idle
	for z := occ; z != 0; z &= z - 1 {
		i := bits.TrailingZeros64(z)
		classes := 0
		for y := yOf[i] & Y; y != 0; y &= y - 1 {
			classes |= 1 << uint(deal[i][bits.TrailingZeros32(y)])
		}
		if classes&(classes-1) == 0 {
			calm |= 1 << uint(i)
		}
	}
	single := pop(Y) == 1
	all := secure(allA)
	if all&occ == 0 && !single {
		return result{} // only sets X without deals, and each of them satisfies (i)
	}

	// the proper subsets that can serve
	var imgs []image
	for I := (Y - 1) & Y; I != 0; I = (I - 1) & Y {
		f := newSets[rep[I]]
		if f == nil {
			continue
		}
		g := pid[I]
		if I&(I-1) != 0 && !dealsWithAll(I, permMask(g, f.supp)&all) {
			continue
		}
		x := image{I: I, f: f, g: g}
		with := f.pairs()
		for z := all & occ; z != 0; z &= z - 1 {
			i := bits.TrailingZeros64(z)
			x.with[i] = permMask(g, with[permA[inverse[g]][i]])
		}
		imgs = append(imgs, x)
	}
	var same [21][]uint64 // same[B][c]: the hands of Alice whose deal with B has class c
	for z := Y; z != 0; z &= z - 1 {
		j := bits.TrailingZeros32(z)
		same[j] = make([]uint64, ce+1)
		for x := xOf[j]; x != 0; x &= x - 1 {
			i := bits.TrailingZeros64(x)
			same[j][deal[i][j]] |= 1 << uint(i)
		}
	}
	classAt := func(D, j int) uint64 { return same[j][deal[D][j]] }

	// can image k serve a Z that contains F and lies in T? also returns w(I)
	usable := func(k int, F, T uint64) (uint64, bool) {
		x := &imgs[k]
		for z := F; z != 0; z &= z - 1 {
			T &= x.with[bits.TrailingZeros64(z)]
		}
		return T, F&^T == 0 && (x.I&(x.I-1) == 0 || dealsWithAll(x.I, T))
	}
	shrink := func(F, T uint64, list []int) uint64 { // the bound; 0 if there is no Z
		T = secure(T)
		for F&^T == 0 {
			var s [21]uint64
			for _, k := range list {
				if u, ok := usable(k, F, T); ok {
					for z := imgs[k].I; z != 0; z &= z - 1 {
						s[bits.TrailingZeros32(z)] |= u
					}
				}
			}
			before := T
			for z := Y; z != 0; z &= z - 1 {
				j := bits.TrailingZeros32(z)
				if xOf[j]&F&^calm != 0 {
					T &= s[j]
					continue
				}
				bad := xOf[j] &^ calm
				for x := xOf[j] & F; x != 0; x &= x - 1 {
					bad |= xOf[j] &^ classAt(bits.TrailingZeros64(x), j)
				}
				T &^= bad &^ s[j]
			}
			T = secure(T)
			if T == before {
				return T
			}
		}
		return 0
	}
	every := make([]int, len(imgs))
	for i := range every {
		every[i] = i
	}
	var pair [35]uint64
	U := all & occ
	for z := U; z != 0; z &= z - 1 {
		pair[bits.TrailingZeros64(z)] = all
	}
	for changed := true; changed; {
		changed = false
		for z := U; z != 0; z &= z - 1 {
			i := bits.TrailingZeros64(z)
			T := pair[i] & (U | idle)
			for x := T & occ; x != 0; x &= x - 1 {
				if k := bits.TrailingZeros64(x); pair[k]>>uint(i)&1 == 0 {
					T &^= 1 << uint(k)
				}
			}
			if T = shrink(1<<uint(i), T, every); T != pair[i] {
				pair[i] = T
				changed = true
				if T == 0 {
					U &^= 1 << uint(i)
				}
			}
		}
	}
	all = secure(U | calm) // every X in S(Y) lies in this set
	if all&occ == 0 && !single {
		return result{}
	}

	w.reset()
	f := w.none(occ)   // C'(Y), at first the X without deals
	fresh := uint32(0) // new(Y)
	if single {
		fresh = f
	}
	secureOnly := func(acc uint32) uint32 {
		for _, c := range eve {
			if o := (c[0] | c[1]) & all; o != 0 && acc != 0 {
				acc = w.and(acc, w.or(w.none(o), w.and(w.some(c[0]&all), w.some(c[1]&all))))
			}
		}
		return acc
	}

	// state of the present piece: all Z with forced inside Z and Z inside now
	var forced, now uint64
	piece := 1
	silent := uint32(0) // the members that need (ii) for some B
	keep := []*uint32{&f, &fresh}
	var active []int // images that can matter
	var order []int  // the hands of Bob, those with small images first
	setOrder := func() {
		var cost [21]int
		for _, i := range active {
			for z := imgs[i].I; z != 0; z &= z - 1 {
				cost[bits.TrailingZeros32(z)] += len(imgs[i].f.v)
			}
		}
		order = order[:0]
		for z := Y; z != 0; z &= z - 1 {
			order = append(order, bits.TrailingZeros32(z))
		}
		slices.SortStableFunc(order, func(x, y int) int { return cost[x] - cost[y] })
	}

	// the members of a stored family, renamed by g, that belong to the piece. The conditions of the piece are renamed
	// back once for each g and combined with the family before the renaming, which then has little to do.
	type condition struct {
		x     uint32
		piece int
		now   uint64
	}
	conditions := make([]condition, len(permA))
	cut := func(f *stored, g uint8) uint32 {
		c := &conditions[g]
		if c.piece != piece || c.now != now {
			x := w.none(allA &^ now)
			for z := forced; z != 0; z &= z - 1 {
				x = w.and(x, w.mk(uint32(bits.TrailingZeros64(z)), 0, 1))
			}
			*c = condition{w.rename(x, g, 1), piece, now}
		}
		return w.rename(w.andStored(c.x, f, uint32(len(f.v)+1)), g, 0)
	}
	var parent [21]struct {
		x     uint32
		piece int
	}
	// (ii) for B: all hands of X that contain B are calm and have one class there
	canStop := func(j int) uint32 {
		r := uint32(0)
		for _, s := range same[j] {
			r = w.or(r, w.none(xOf[j]&now&^(s&calm)))
		}
		return r
	}

	// oneByOne tests the X in acc for the hands of Bob that are not in done; false if there are too many X
	oneByOne := func(acc uint32, done uint32) (uint32, bool) {
		xs := w.members(acc, occ, explicitLimit, explicitBuf[:0])
		explicitBuf = xs
		if len(xs) > explicitLimit {
			return 0, false
		}
		var lists [21][]int
		var good, stops []uint64
		moved, seen := make([]uint64, len(permA)), make([]bool, len(permA))
		for _, X := range xs {
			clear(seen)
			back := func(g uint8) uint64 { // X renamed back by g
				if !seen[g] {
					seen[g], moved[g] = true, permMask(inverse[g], X)
				}
				return moved[g]
			}
			served := done
			for z := Y; z != 0; z &= z - 1 {
				if j := bits.TrailingZeros32(z); xOf[j]&X == 0 {
					served |= 1 << uint(j)
				}
			}
			for z := Y; z != 0 && served != Y; z &= z - 1 {
				y := Y &^ (z & -z)
				if h := sBefore[rep[y]]; y&^served != 0 && h != nil && h.has(back(pid[y])) {
					served |= y
				}
			}
			stop, bad := false, false
			for _, j := range order {
				if served>>uint(j)&1 == 1 {
					continue
				}
				if lists[j] == nil {
					lists[j] = []int{}
					for _, i := range active {
						if imgs[i].I>>uint(j)&1 == 1 {
							lists[j] = append(lists[j], i)
						}
					}
				}
				hit := false
				for _, i := range lists[j] {
					if imgs[i].f.has(back(imgs[i].g)) {
						served |= imgs[i].I
						hit = true
						break
					}
				}
				if hit {
					continue
				}
				if x := xOf[j] & X; x&^(calm&classAt(bits.TrailingZeros64(x), j)) != 0 {
					bad = true
					break
				}
				stop = true
				served |= 1 << uint(j)
			}
			if !bad {
				good = append(good, X)
				if stop {
					stops = append(stops, X)
				}
			}
		}
		silent = w.or(silent, w.build(stops, occ, 0))
		return w.build(good, occ, 0), true
	}

	// bobSide: the X in acc that satisfy (i) or (ii) for every B in Y, one B after the other
	bobSide := func(acc uint32) uint32 {
		var done uint32
		for step := 0; done != Y; step++ {
			if acc == 0 {
				return 0
			}
			if step == 1 { // hands that cannot be together
				for z := now & occ; z != 0; z &= z - 1 {
					k := bits.TrailingZeros64(z)
					if bad := now &^ pair[k]; bad != 0 {
						acc = w.and(acc, w.or(w.mk(uint32(k), 1, 0), w.none(bad)))
					}
				}
			}
			for step > 0 && acc != 0 { // the bound again, for the hands that still occur
				L := w.store(acc).occurring(-1) & now
				T := shrink(forced, L, active)
				if T == 0 {
					return 0
				}
				if T == now {
					break
				}
				now = T
				active = slices.DeleteFunc(active, func(i int) bool {
					_, ok := usable(i, forced, T)
					return !ok
				})
				setOrder()
				if T == L {
					break
				}
				acc = w.and(acc, w.none(L&^T))
			}
			if acc == 0 {
				return 0
			}
			if r, ok := oneByOne(acc, done); ok {
				return r
			}
			j := order[slices.IndexFunc(order, func(j int) bool { return done>>uint(j)&1 == 0 })]
			done |= 1 << uint(j)
			if len(w.n) > compactAbove {
				w.compact(append(slices.Clone(keep), &acc, &silent))
				piece++ // the loaded families are gone
			}
			var got []uint32
			rest := acc
			take := func(x uint32) bool { // true if nothing is left
				if t := w.and(rest, x); t != 0 {
					got = append(got, t)
					rest = w.diff(rest, t)
				}
				return rest == 0
			}
			finished := !single && take(w.none(xOf[j]&now)) // without a deal B is served by {B}
			for z := Y &^ (1 << uint(j)); z != 0 && !finished; z &= z - 1 {
				i := bits.TrailingZeros32(z)
				y := Y &^ (1 << uint(i))
				h := sBefore[rep[y]]
				if h == nil {
					finished = take(w.none(now &^ withoutDeal(y)))
					continue
				}
				if parent[i].piece != piece {
					parent[i].x, parent[i].piece = cut(h, pid[y]), piece
				}
				finished = take(parent[i].x)
			}
			for _, i := range active {
				if finished {
					break
				}
				if x := &imgs[i]; x.I>>uint(j)&1 == 1 {
					if x.at != piece {
						x.root, x.at = cut(x.f, x.g), piece
					}
					finished = take(x.root)
				}
			}
			if !finished {
				if t := w.and(rest, canStop(j)); t != 0 {
					got = append(got, t)
					silent = w.or(silent, t)
				}
			}
			acc = w.orAll(got)
		}
		return acc
	}

	// step 1
	budget, tooLarge := pieceBudget, 0
	if pop(Y) > 11 {
		budget = largeBudget
	}
	direct := func(F, T uint64, list []int) (g uint32, ok bool) { // a piece without splitting; false if it takes too much
		defer func() {
			w.budget = 0
			if r := recover(); r != nil {
				if _, is := r.(overBudget); !is {
					panic(r)
				}
				g, ok = 0, false
			}
		}()
		if pop64(T&occ&^F) > smallPiece {
			w.budget = budget
		}
		forced, now, silent = F, T, 0
		piece++
		active = slices.Clone(list)
		slices.SortStableFunc(active, func(x, y int) int {
			if imgs[x].g != imgs[y].g {
				return int(imgs[x].g) - int(imgs[y].g)
			}
			return pop(imgs[y].I) - pop(imgs[x].I)
		})
		setOrder()
		acc := w.none(allA &^ T)
		for z := F; z != 0; z &= z - 1 {
			acc = w.and(acc, w.mk(uint32(bits.TrailingZeros64(z)), 0, 1))
		}
		return secureOnly(bobSide(acc)), true
	}
	fewest := func(among uint64, inside uint64) (k int) { // the hand with the smallest set pair
		best := 99
		for z := among; z != 0; z &= z - 1 {
			i := bits.TrailingZeros64(z)
			if c := pop64(pair[i] & inside); c < best {
				k, best = i, c
			}
		}
		return k
	}
	var solve func(F, T uint64, list []int)
	solve = func(F, T uint64, list []int) {
		if T = shrink(F, T, list); T == 0 {
			return
		}
		var mine []int
		for _, i := range list {
			if _, ok := usable(i, F, T); ok {
				mine = append(mine, i)
			}
		}
		g, ok := direct(F, T, mine)
		if !ok {
			if tooLarge++; tooLarge%60 == 0 {
				budget *= 2
			}
			if len(w.n) > compactAbove {
				w.compact(keep)
			}
			k := fewest(T&occ&^F, T)
			solve(F|1<<uint(k), T&pair[k], mine)
			solve(F, T&^(1<<uint(k)), mine)
			return
		}
		f = w.or(f, g)
		fresh = w.or(fresh, w.and(g, silent)) // these fail (i) for some B
	}
	var before uint64
	for left := U; left != 0; {
		D := fewest(left, ^before)
		left &^= 1 << uint(D)
		solve(1<<uint(D), pair[D]&^before, every)
		before |= 1 << uint(D)
	}
	if len(w.n) > compactAbove {
		w.compact(keep)
	}

	// step 2: f becomes the secure X in which each D lies in a member of f inside X or can stop, until this adds nothing
	step1 := f
	inAll := w.none(allA &^ all)
	var clash [35]uint64 // for calm D: the hands that make some B inside D not calm
	for z := all & occ & calm; z != 0; z &= z - 1 {
		i := bits.TrailingZeros64(z)
		for y := yOf[i] & Y; y != 0; y &= y - 1 {
			j := bits.TrailingZeros32(y)
			clash[i] |= xOf[j] & all &^ classAt(i, j)
		}
	}
	for again := true; again; {
		type hand struct {
			i, cost int
			members uint32 // the members of f that contain the hand
		}
		var hands []hand
		for z := all & occ; z != 0; z &= z - 1 {
			i := bits.TrailingZeros64(z)
			g := w.and(f, w.mk(uint32(i), 0, 1))
			hands = append(hands, hand{i, w.size(g), g})
		}
		slices.SortStableFunc(hands, func(x, y hand) int { return x.cost - y.cost })
		acc := inAll
		for _, h := range hands {
			on := w.and(acc, w.mk(uint32(h.i), 0, 1))
			t := w.up(on, h.members)
			if calm>>uint(h.i)&1 == 1 {
				t = w.or(t, w.and(on, w.none(clash[h.i])))
			}
			acc = w.or(w.and(acc, w.mk(uint32(h.i), 1, 0)), t)
		}
		acc = secureOnly(acc)
		// If each hand of each X in acc lies in a member of f inside X, a further step adds nothing: a hand of an X added
		// then would lie in a set of acc inside X, and so in a member of f inside that set.
		again = false
		for _, h := range hands {
			if calm>>uint(h.i)&1 == 1 && !again {
				on := w.and(acc, w.mk(uint32(h.i), 0, 1))
				again = w.up(on, h.members) != on
			}
		}
		if w.diff(f, acc) != 0 {
			panic("the closure lost a member")
		}
		f = acc
	}
	fresh = w.or(fresh, w.diff(f, step1))

	r := result{all: w.contains(f, allA)}
	if fresh != 0 {
		r.fresh = w.store(fresh)
	}
	if all&occ != 0 {
		r.s = w.store(f)
		r.live = r.s.occurring(-1) & occ
	}
	return r
}
