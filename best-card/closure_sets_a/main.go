// Decides whether the type (a,b,e) is solvable when players may stop silently (family F' of the paper), by induction
// on the set Y of hands that Bob may still have.
//
//	go run -C closure_sets_a . a b e unsolvable|solvable [checkpoint-file] [minutes] [table size in 2^20 nodes]
//	go run -C closure_sets_a . a b e count
//
// A hand A of Alice is written as its complement D, the b+e cards that she does not have. A deal of the box (X,Y) is a
// D in X and a B in Y with B inside D; Eve holds E = D minus B, and v(E) is the least card outside E, the best card.
// A box is secure if for every E that occurs in it Alice owns v(E) in some deal with E and Bob owns it in another.
// A hand is informed over the other coordinate if v(E) is the same in all its deals; the owner is then known, too.
//
// Families computed. S(Y) is the family of all X with (X,Y) in F'. For a proper subset I of Y and X in S(I) say that I
// serves the hands B in I. Then
//
//	C(Y)   = the X such that every B in Y is served by some proper subset I with X in S(I)   (announcements of Bob),
//	C'(Y)  = the same, but B may instead stop silently: B is informed over X, and every D in X that contains B is
//	         informed over Y; X must be secure over Y,
//	S(Y)   = the least family that contains C'(Y) and the X that are secure over Y with one best card in all deals,
//	         and that contains a secure X whenever every D in X lies in a member Z of S(Y) with Z inside X, or is
//	         informed over Y while all B in Y inside D are informed over X   (announcements and stops of Alice),
//	new(Y) = S(Y) minus C(Y).
//
// If X is in S(I) and B is in I, then going down from I one finds I' inside I with B in I' and X in new(I'). So C(Y)
// and C'(Y) need only the families new(I), and only these are kept for good. The sets Y are treated by increasing size,
// one set for each orbit of the permutations of the bad cards e+1, e+2, ...; new(I) for another set I of the orbit is
// new of the representative with the hands of Alice permuted. The type is solvable if and only if the set of all hands
// of Alice is in S(Y) for the set Y of all hands of Bob.
//
// Bounds that keep the diagrams small (all are necessary conditions, so nothing is lost):
//
//	(1) X lies in the largest secure part of a set that is known to contain it (function prune);
//	(2) if X is in C'(Y) and D in X, then each B in Y inside D is served by a set I such that D occurs in new(I), or D
//	    is informed over Y; otherwise D is dropped. (1) and (2) are repeated until nothing changes;
//	(3) for |I| > 1 every hand in I has a deal with every X in new(I), because a hand without a deal can be left out.
//
// Output. For each size of Y one line, with "live hands", the sum over the orbits of the number of hands in M(Y), and
// "digest", the first 16 hex digits of the SHA-256 value of all pairs Y (4 bytes), M(Y) (8 bytes), low byte first, for
// the representatives Y in increasing order. M(Y) is the set of the hands of Alice that have a deal over Y and occur
// in some X in S(Y). Hand number i is bit i; the hands B and the complements D are numbered in increasing order of
// their card masks, and the representative is the least number in its orbit.
//
// If the set of all hands of Alice is in S(Y) for sets Y that together contain all hands of Bob, then the box of all
// hands is in F', because Bob can begin with the announcement of one of these sets. The larger sizes are then left
// out, except in the mode "count".
//
// The checkpoint file is described in checkpoint.go.
package main

import (
	"crypto/sha256"
	"encoding/binary"
	"fmt"
	"math/bits"
	"os"
	"slices"
	"strconv"
	"time"
)

type table [3][128]uint64 // a union over the elements of a set Y, looked up by three groups of 7 bits

func (t *table) at(Y uint32) uint64 { return t[0][Y&127] | t[1][Y>>7&127] | t[2][Y>>14] }

var (
	a, b, e      int
	nCards       int
	nAlice, nBob int
	aliceHands   []uint32 // the complements D
	bobHands     []uint32
	allAlice     uint64
	over         []uint64   // over[B]: the D that contain B
	overBest     [][]uint64 // overBest[v][B]: those with best card v in the deal (D,B)
	dealt        table      // the D that have a deal with some B in Y
	eveAliceOwns []table    // for each hand of Eve: the D of the deals over Y in which Alice, or Bob, owns the best card
	eveBobOwns   []table
	moveBob      [][3][128]uint32 // the permutations of the bad cards on sets of hands of Bob
	inverse      []uint32
	orbitRep     []uint32   // least set in the orbit of Y
	orbitMove    []uint16   // a permutation that takes orbitRep[Y] to Y, given by its inverse
	reps         [][]uint32 // the representatives of each size
)

func moveSet(g int, Y uint32) uint32 {
	t := &moveBob[g]
	return t[0][Y&127] | t[1][Y>>7&127] | t[2][Y>>14]
}

func moveHands(g uint32, s uint64) (r uint64) {
	for ; s != 0; s &= s - 1 {
		r |= 1 << moveVar[g][bits.TrailingZeros64(s)]
	}
	return r
}

func handsOf(size int) (r []uint32) { // card masks in increasing order
	for x := uint32(0); x>>nCards == 0; x++ {
		if bits.OnesCount32(x) == size {
			r = append(r, x)
		}
	}
	return r
}

func permutations(k int) [][]int { // of 0, ..., k-1; the identity is the first after sorting
	if k == 0 {
		return [][]int{{}}
	}
	var r [][]int
	for _, p := range permutations(k - 1) {
		for i := 0; i <= len(p); i++ {
			r = append(r, slices.Insert(slices.Clone(p), i, k-1))
		}
	}
	return r
}

func setup() {
	bobHands, aliceHands = handsOf(b), handsOf(b+e)
	nBob, nAlice = len(bobHands), len(aliceHands)
	allAlice = 1<<nAlice - 1
	aliceNo, bobNo := map[uint32]int{}, map[uint32]int{}
	for i, D := range aliceHands {
		aliceNo[D] = i
	}
	for i, B := range bobHands {
		bobNo[B] = i
	}
	over = make([]uint64, nBob)
	overBest = make([][]uint64, e+1)
	for v := range overBest {
		overBest[v] = make([]uint64, nBob)
	}
	for i, B := range bobHands {
		for d, D := range aliceHands {
			if B&^D == 0 {
				over[i] |= 1 << d
				overBest[bits.TrailingZeros32(^(D &^ B))][i] |= 1 << d
			}
		}
	}
	fill := func(t *table, f func(i int) uint64) {
		for x := range 3 * 128 {
			for k := range 7 {
				if i := x/128*7 + k; x>>k&1 == 1 && i < nBob {
					t[x/128][x%128] |= f(i)
				}
			}
		}
	}
	fill(&dealt, func(i int) uint64 { return over[i] })
	for _, E := range handsOf(e) {
		best := bits.TrailingZeros32(^E)
		var own [2]table
		for o := range own {
			fill(&own[o], func(i int) uint64 {
				if B := bobHands[i]; B&E == 0 && int(B>>best&1) == o {
					return 1 << aliceNo[E|B]
				}
				return 0
			})
		}
		eveAliceOwns, eveBobOwns = append(eveAliceOwns, own[0]), append(eveBobOwns, own[1])
	}

	// the permutations of the bad cards
	ps := permutations(nCards - e - 1)
	slices.SortFunc(ps, slices.Compare)
	for _, p := range ps {
		card := func(m uint32) (r uint32) {
			r = m & (1<<(e+1) - 1)
			for c, q := range p {
				r |= m >> (e + 1 + c) & 1 << (e + 1 + q)
			}
			return r
		}
		onAlice := make([]uint32, nAlice)
		for i, D := range aliceHands {
			onAlice[i] = uint32(aliceNo[card(D)])
		}
		moveVar = append(moveVar, onAlice)
		var t [3][128]uint32
		for x := range 3 * 128 {
			for k := range 7 {
				if i := x/128*7 + k; x>>k&1 == 1 && i < nBob {
					t[x/128][x%128] |= 1 << bobNo[card(bobHands[i])]
				}
			}
		}
		moveBob = append(moveBob, t)
		q := make([]int, len(p))
		for c := range p {
			q[p[c]] = c
		}
		i, _ := slices.BinarySearchFunc(ps, q, slices.Compare[[]int])
		inverse = append(inverse, uint32(i))
	}

	// orbits; the first set of an orbit that is met is its least one
	orbitRep, orbitMove = make([]uint32, 1<<nBob), make([]uint16, 1<<nBob)
	reps = make([][]uint32, nBob+1)
	for Y := uint32(1); Y < 1<<nBob; Y++ {
		if orbitRep[Y] != 0 {
			continue
		}
		k := bits.OnesCount32(Y)
		reps[k] = append(reps[k], Y)
		for g := range moveBob {
			if x := moveSet(g, Y); orbitRep[x] == 0 {
				orbitRep[x], orbitMove[x] = Y, uint16(inverse[g])
			}
		}
	}
}

// prune: the largest part of s that is secure over Y (bound 1). If only one owner occurs for a hand of Eve, all its
// deals must go.
func prune(Y uint32, s uint64) uint64 {
	for {
		s0 := s
		for i := range eveBobOwns {
			o, q := eveBobOwns[i].at(Y)&s, eveAliceOwns[i].at(Y)&s
			if (o == 0) != (q == 0) {
				s &^= o | q
			}
		}
		if s == s0 {
			return s
		}
	}
}

func without(s uint64) uint32 { // the X that contain no hand of s
	r := uint32(1)
	for s != 0 {
		d := 63 - bits.LeadingZeros64(s)
		s &^= 1 << d
		r = node(uint32(d), r, 0)
	}
	return r
}

func meeting(s uint64) uint32 { // the X that contain a hand of s
	r := uint32(0)
	for s != 0 {
		d := 63 - bits.LeadingZeros64(s)
		s &^= 1 << d
		r = node(uint32(d), r, 1)
	}
	return r
}

// securityConditions: X inside Z is secure over Y if and only if it is in all these families, one for each hand of Eve
func securityConditions(Y uint32, Z uint64) (l []uint32) {
	for i := range eveBobOwns {
		o, q := eveBobOwns[i].at(Y)&Z, eveAliceOwns[i].at(Y)&Z
		if o|q != 0 {
			l = append(l, or(and(meeting(o), meeting(q)), and(without(o), without(q))))
		}
	}
	return l
}

func secureInside(Y uint32, Z uint64) uint32 {
	r := without(allAlice &^ Z)
	l := securityConditions(Y, Z)
	for i := len(l) - 1; i >= 0; i-- {
		r = and(r, l[i])
	}
	return r
}

// informed: the hands of Alice that know the best card and its owner over Y
func informed(Y uint32) uint64 {
	one, two := uint64(0), uint64(0)
	for _, l := range overBest {
		m := uint64(0)
		for x := Y; x != 0; x &= x - 1 {
			m |= l[bits.TrailingZeros32(x)]
		}
		two |= one & m
		one |= m
	}
	return allAlice &^ two
}

// Kept families. newSets and previous, current have one entry for each representative Y that was treated: new(Y) if it
// is not empty, and S(Y) for the size before and for the present size.
var (
	newSets           = map[uint32]uint32{}
	previous, current = map[uint32]uint32{}, map[uint32]uint32{}
	newHands          []uint64 // for every set I: the hands with a deal over I that occur in new(I)
	moved             []uint32 // for every set I: new(I) as a diagram, 0 if it is not at hand
	movedSize         int      // new(I) is kept in moved for sets I up to this size
)

const movedAtMost = 6

func remember(Y, f uint32) {
	newSets[Y] = f
	m := occurring(f) & dealt.at(Y)
	for g := range moveBob {
		newHands[moveSet(g, Y)] = moveHands(uint32(g), m)
	}
}

func newOf(I uint32) uint32 {
	if moved[I] == 0 {
		moved[I] = move(newSets[orbitRep[I]], inverse[orbitMove[I]])
	}
	return moved[I]
}

func markKept() {
	clear(marks)
	for _, l := range []map[uint32]uint32{newSets, previous, current} {
		for _, f := range l {
			mark(f)
		}
	}
}

// collect frees the nodes that neither the kept families nor the given diagrams use. If much stays in use, the moved
// copies are dropped, the largest sets first.
func collect(extra ...[]uint32) {
	for {
		markKept()
		for _, l := range append(extra, moved) {
			for _, f := range l {
				mark(f)
			}
		}
		sweep()
		if !fuller(45) {
			return
		}
		if movedSize == 0 {
			if fuller(80) {
				tableFull()
			}
			return
		}
		for I := range moved {
			if bits.OnesCount32(uint32(I)) >= movedSize {
				moved[I] = 0
			}
		}
		movedSize--
	}
}

var (
	parts    []uint32 // the sets I that can serve hands of the present Y
	partOcc  []uint64 // for each of them: the hands of Alice, with a deal over I, that can occur
	stopOK   []uint32 // stopOK[B]: the X over which B is informed
	diagrams []uint32 // for each part: the members of new(I) that can matter
)

// meetsAll: does every hand in I have a deal with a hand in p (bound 3)
func meetsAll(I uint32, p uint64) bool {
	for ; I != 0; I &= I - 1 {
		if over[bits.TrailingZeros32(I)]&p == 0 {
			return false
		}
	}
	return true
}

// served drops from Z the hands D that fail bound 2 and prunes Z
func served(Y uint32, Z, quiet uint64) uint64 {
	var cover [21]uint64
	for j, I := range parts {
		for x := I; x != 0; x &= x - 1 {
			cover[bits.TrailingZeros32(x)] |= partOcc[j]
		}
	}
	for x := Y; x != 0; x &= x - 1 {
		i := bits.TrailingZeros32(x)
		Z &^= over[i] &^ (cover[i] | quiet)
	}
	return prune(Y, Z)
}

// treat returns S(Y) and new(Y); all smaller sets have been treated.
func treat(Y uint32) (S, fresh uint32) {
	deals := dealt.at(Y)
	idle := func(I uint32) uint64 { return allAlice &^ dealt.at(I) } // hands without a deal over I
	quiet := informed(Y)
	for i := range stopOK {
		stopOK[i] = 0
		for _, l := range overBest {
			stopOK[i] = or(stopOK[i], without(over[i]&^l[i]))
		}
	}
	U := prune(Y, allAlice) // every X in S(Y) lies in U
	parts, partOcc = parts[:0], partOcc[:0]
	for I := (Y - 1) & Y; I != 0; I = (I - 1) & Y {
		if m := newHands[I]; m&U != 0 {
			if p := prune(I, m&U|idle(I)) & m; meetsAll(I, p) {
				parts, partOcc = append(parts, I), append(partOcc, p)
			}
		}
	}
	Z := U // every X in C'(Y) lies in Z
	for {
		Z0 := Z
		Z = served(Y, Z, quiet)
		if Z == Z0 || Z&deals == 0 {
			break
		}
		w := 0
		for j, I := range parts {
			if p := prune(I, (partOcc[j]|idle(I))&Z) & partOcc[j]; meetsAll(I, p) {
				parts[w], partOcc[w] = I, p
				w++
			}
		}
		parts, partOcc = parts[:w], partOcc[:w]
	}

	C := without(deals)  // the family C(Y); without a deal every X belongs to it
	silent := uint32(0) // C'(Y) minus C(Y)
	if Z&deals != 0 {
		C, silent = bobSide(Y, Z, quiet)
	}

	// S(Y): first C'(Y) and the X that are secure with one best card, closed under unions
	f := or(C, silent)
	for _, l := range overBest {
		other := uint64(0) // hands that have a deal over Y with another best card
		for x := Y; x != 0; x &= x - 1 {
			i := bits.TrailingZeros32(x)
			other |= over[i] &^ l[i]
		}
		if L := prune(Y, U&^other); L&deals != 0 {
			f = or(f, secureInside(Y, L))
		}
	}
	S = f
	if f != C || Z&deals != 0 {
		// union closure: each hand of X lies in a member inside X. A hand that is no variable of f can be added to any
		// member, also to the empty set, and needs no condition.
		S = 1
		for _, d := range support(f) {
			S = and(S, choose(d, 1, supersets(with(f, d))))
		}
		if S != without(deals) { // silent stops of Alice, until nothing is added
			secure := secureInside(Y, U)
			canStop := make([]uint32, nAlice)
			for d := range canStop {
				if quiet>>d&1 == 1 {
					canStop[d] = 1
					for x := Y; x != 0; x &= x - 1 {
						if i := bits.TrailingZeros32(x); over[i]>>d&1 == 1 {
							canStop[d] = and(canStop[d], stopOK[i])
						}
					}
				}
			}
			for {
				r := secure
				for d := range canStop {
					r = and(r, choose(uint32(d), 1, or(canStop[d], supersets(with(S, uint32(d))))))
				}
				if r == S {
					break
				}
				S = r
			}
		}
	}
	if Y&(Y-1) == 0 { // one hand: there is no proper subset, C(Y) is empty
		return S, S
	}
	return S, minus(S, C)
}

// bobSide computes C(Y) and C'(Y) minus C(Y); Z is the bound for the members, parts the sets I that can serve.
func bobSide(Y uint32, Z, quiet uint64) (C, silent uint32) {
	deals := dealt.at(Y)
	acc := secureInside(Y, Z)
	diagrams = make([]uint32, len(parts))
	// First cut every new(I) down to the X in acc for which all hands in I have a deal. Fewer hands of Alice may occur
	// after that; then Z, and with it all parts, become smaller, and this is repeated.
	conditions := make([][]uint32, len(moveBob))
	for first := true; ; first = false {
		w := 0
		for j, I := range parts {
			if fuller(85) {
				clear(conditions)
				collect(diagrams, []uint32{acc}, stopOK)
			}
			t := and(diagrams[j], acc)
			if first {
				t = and(acc, without(dealt.at(I)&^partOcc[j]&Z))
				for x := I; x != 0 && t != 0; x &= x - 1 {
					t = and(t, meeting(over[bits.TrailingZeros32(x)]&partOcc[j]&Z))
				}
				if t != 0 && (moved[I] != 0 || bits.OnesCount32(I) <= movedSize) {
					t = and(t, newOf(I))
				} else if t != 0 {
					// Large sets I: the conditions for X are moved to the representative, new is cut down there, and
					// only the small rest is moved back.
					g := orbitMove[I]
					if conditions[g] == nil {
						conditions[g] = securityConditions(moveSet(int(g), Y), moveHands(uint32(g), Z))
					}
					may := Z & (partOcc[j] | allAlice&^dealt.at(I))
					t = and(newSets[orbitRep[I]], without(moveHands(uint32(g), allAlice&^may)))
					for _, c := range conditions[g] {
						t = and(t, c)
					}
					t = move(t, inverse[g])
				}
			}
			diagrams[j] = 0
			if t != 0 {
				if q := occurring(t) & dealt.at(I); meetsAll(I, q) {
					parts[w], partOcc[w], diagrams[w] = I, q, t
					w++
				}
			}
		}
		parts, partOcc, diagrams = parts[:w], partOcc[:w], diagrams[:w]
		Z0 := Z
		Z = served(Y, Z, quiet)
		if Z == Z0 {
			break
		}
		acc = secureInside(Y, Z)
		if Z&deals == 0 {
			parts, partOcc, diagrams = parts[:0], partOcc[:0], diagrams[:0]
			break
		}
	}

	// Then go through the hands B of Bob, those with few parts first; acc is the family of the X for which all hands
	// so far are served or can stop.
	type hand struct{ i, parts int }
	var hands []hand
	for x := Y; x != 0; x &= x - 1 {
		h := hand{bits.TrailingZeros32(x), 0}
		for _, I := range parts {
			h.parts += int(I >> h.i & 1)
		}
		hands = append(hands, h)
	}
	slices.SortStableFunc(hands, func(p, q hand) int { return p.parts - q.parts })
	order := make([]int, len(parts)) // sets with a kept copy first, then those with many hands of Alice
	for j := range order {
		order[j] = j
	}
	slices.SortFunc(order, func(x, y int) int {
		if p, q := moved[parts[x]] != 0, moved[parts[y]] != 0; p != q {
			if p {
				return -1
			}
			return 1
		}
		if p, q := bits.OnesCount64(partOcc[x]), bits.OnesCount64(partOcc[y]); p != q {
			return q - p
		}
		return int(parts[x]) - int(parts[y])
	})
	big := make([]uint32, nBob) // S(Y without B'), which serves all hands of Y but B'
	for x := Y; x != 0; x &= x - 1 {
		i := bits.TrailingZeros32(x)
		I := Y &^ (1 << i)
		if s, ok := previous[orbitRep[I]]; ok {
			big[i] = and(acc, move(s, inverse[orbitMove[I]]))
		}
	}
	for _, h := range hands {
		none := without(over[h.i] & Z) // B has no deal with X: it is served by {B}
		got, rest := and(acc, none), minus(acc, none)
		for i, s := range big {
			if i != h.i {
				t := and(rest, s)
				got, rest = or(got, t), minus(rest, t)
			}
		}
		for _, j := range order {
			if rest == 0 {
				break
			}
			if parts[j]>>h.i&1 == 0 {
				continue
			}
			if fuller(85) {
				collect(diagrams, big, stopOK, []uint32{acc, got, rest, silent})
			}
			if t := and(rest, diagrams[j]); t != 0 {
				got, rest = or(got, t), minus(rest, t)
			}
		}
		if rest != 0 { // the silent stop of B
			t := and(rest, and(stopOK[h.i], without(over[h.i]&^quiet&Z)))
			got, silent = or(got, t), or(silent, t)
		}
		acc = got
		if fuller(80) {
			collect(diagrams, big, stopOK, []uint32{acc, silent})
		}
	}
	silent = and(silent, acc)
	return minus(acc, silent), silent
}

// results of one size of Y
type summary struct {
	New  uint32   // orbits with new(Y) not empty
	All  uint32   // orbits for which the set of all hands of Alice is in S(Y)
	Live []uint64 // M(Y) for the representatives in increasing order
	Done uint32   // the union of the sets Y, also those that are not representatives, counted in All
}

func (s summary) print(size int) {
	live := 0
	var text []byte
	for i, m := range s.Live {
		live += bits.OnesCount64(m)
		text = binary.LittleEndian.AppendUint32(text, reps[size][i])
		text = binary.LittleEndian.AppendUint64(text, m)
	}
	fmt.Printf("size %d: orbits %d, new(Y) not empty %d, all hands of Alice solvable %d, live hands %d, digest %.8x\n",
		size, len(s.Live), s.New, s.All, live, sha256.Sum256(text))
}

func usage() {
	fmt.Println("usage: go run -C closure_sets_a . a b e unsolvable|solvable [checkpoint-file] [minutes] [table size in 2^20 nodes]")
	fmt.Println("       go run -C closure_sets_a . a b e count")
	fmt.Println("with a, b, e >= 1, a+b <= 6, at most 21 hands of Bob and 35 hands of Alice; exit code 4")
	os.Exit(4)
}

func main() {
	start := time.Now()
	arg := os.Args[1:]
	if len(arg) < 4 || len(arg) > 7 {
		usage()
	}
	var bad [5]error
	for i, p := range []*int{&a, &b, &e} {
		*p, bad[i] = strconv.Atoi(arg[i])
	}
	mode := arg[3]
	file, minutes, million := "", 0.0, 0
	if len(arg) > 4 {
		file = arg[4]
	}
	if len(arg) > 5 {
		minutes, bad[3] = strconv.ParseFloat(arg[5], 64)
	}
	if len(arg) > 6 {
		million, bad[4] = strconv.Atoi(arg[6])
	}
	if bad != [5]error{} || min(a, b, e) < 1 || a+b > 6 || a+b+e > 12 || million < 0 || million > 1024 ||
		!slices.Contains([]string{"unsolvable", "solvable", "count"}, mode) || mode == "count" && len(arg) > 4 {
		usage()
	}
	nCards = a + b + e
	if len(handsOf(b)) > 21 || len(handsOf(a)) > 35 {
		usage()
	}
	setup()
	entries := 1 << 23
	if million == 0 { // default size of the table: 16 bytes for a node and 4 bytes for a place of the hash table
		million = 140
		if nBob <= 16 {
			million, entries = 4, 1<<20
		}
	}
	initTable(million<<20, entries)
	newHands, moved, stopOK = make([]uint64, 1<<nBob), make([]uint32, 1<<nBob), make([]uint32, nBob)
	orbits := 0
	for _, l := range reps {
		orbits += len(l)
	}
	fmt.Printf("type (%d,%d,%d): %d hands of Alice, %d hands of Bob, %d permutations of the bad cards, %d orbits of sets Y\n",
		a, b, e, nAlice, nBob, len(moveBob), orbits)

	sizes := make([]summary, nBob+1)
	size, item := 1, 0
	if file != "" {
		size, item = load(file, sizes)
		for k := 1; k < size; k++ {
			sizes[k].print(k)
		}
	}
	boxes := uint64(1) << nAlice // with Y empty
	saved := time.Now()
	solved := func() bool { // is the answer "solvable" known from the finished sizes
		cover := uint32(0)
		for _, s := range sizes[:size] {
			cover |= s.Done
		}
		return cover == 1<<nBob-1
	}
	for ; size <= nBob && (mode == "count" || !solved()); size++ {
		movedSize = movedAtMost
		for ; item < len(reps[size]); item++ {
			if minutes > 0 && time.Since(start).Minutes() > minutes {
				save(file, size, item, sizes)
				fmt.Printf("stopped at size %d after %d of %d orbits\n", size, item, len(reps[size]))
				fmt.Println("NOT FINISHED, run the same command again")
				os.Exit(2)
			}
			if file != "" && time.Since(saved).Minutes() > 10 {
				save(file, size, item, sizes)
				saved = time.Now()
			}
			if fuller(70) {
				collect()
			}
			Y := reps[size][item]
			S, fresh := treat(Y)
			current[Y] = S
			s := &sizes[size]
			if fresh != 0 {
				remember(Y, fresh)
				s.New++
			}
			if containsAll(S) {
				s.All++
				for g := range moveBob {
					s.Done |= moveSet(g, Y)
				}
			}
			s.Live = append(s.Live, occurring(S)&dealt.at(Y))
			if mode == "count" {
				fixed := 0
				for g := range moveBob {
					if moveSet(g, Y) == Y {
						fixed++
					}
				}
				boxes += uint64(len(moveBob)/fixed) * members(S)
			}
		}
		item = 0
		sizes[size].print(size)
		previous, current = current, map[uint32]uint32{}
		if file != "" {
			save(file, size+1, 0, sizes)
			saved = time.Now()
		}
	}
	if mode == "count" {
		fmt.Println("marked boxes", boxes)
		return
	}
	total := 0
	orbits = 0
	for _, s := range sizes {
		orbits += len(s.Live)
		total += int(s.New)
	}
	fmt.Printf("sizes 1 to %d: orbits %d, new(Y) not empty %d\n", size-1, orbits, total)
	answer := "unsolvable"
	if solved() {
		answer = "solvable"
		fmt.Println("the box of all hands is in F': solvable")
	} else {
		fmt.Println("the box of all hands is not in F': unsolvable")
	}
	if answer != mode {
		fmt.Println("FAIL")
		os.Exit(1)
	}
	fmt.Println("PASS")
}
