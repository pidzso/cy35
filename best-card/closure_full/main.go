// The families F and F' (Section 2 of the paper) for the type (2,2,e), e = 1 or 2, over all boxes (X,Y), one bit for each box.
// The good leaves are marked first. A pass for Alice marks (X,Y) if X is the union of all X' in X with (X',Y) marked, or, for F',
// if (X,Y) is secure and the other hands of X can stop; a pass for Bob is the same with the roles exchanged.
// The passes alternate until two passes in a row add nothing.
// usage: go run -C closure_full . e unsolvable      PASS if the box of all hands is never marked, for F and for F'
//
//	go run -C closure_full . e solvable r      PASS if it is marked in pass r and not earlier, for F and for F'
package main

import (
	"fmt"
	"math/bits"
	"os"
	"strconv"
)

func combos(n, k int) []uint32 {
	var r []uint32
	for m := uint32(0); m < 1<<uint(n); m++ {
		if bits.OnesCount32(m) == k {
			r = append(r, m)
		}
	}
	return r
}

var (
	H    []uint32 // all hands of two cards, as sets of cards
	n    uint     // number of hands
	typ  [][]int  // typ[a][b] = 0: no deal; else 1 + 2*(best card) + (0 if Alice owns it, 1 if Bob does)
	eve  [][]int  // index of Eve's hand
	nE   int
	mark []uint64
)

func get(X, Y uint32) bool { i := uint64(Y)<<n | uint64(X); return mark[i>>6]>>(i&63)&1 == 1 }
func set(X, Y uint32)      { i := uint64(Y)<<n | uint64(X); mark[i>>6] |= 1 << (i & 63) }

func setup(deck int) {
	H = combos(deck, 2)
	n = uint(len(H))
	typ = make([][]int, n)
	eve = make([][]int, n)
	ei := map[uint32]int{}
	for a := range H {
		typ[a] = make([]int, n)
		eve[a] = make([]int, n)
		for b := range H {
			if H[a]&H[b] != 0 {
				continue
			}
			E := (uint32(1)<<uint(deck) - 1) &^ (H[a] | H[b])
			if _, ok := ei[E]; !ok {
				ei[E] = len(ei)
			}
			eve[a][b] = ei[E]
			best := bits.TrailingZeros32(H[a] | H[b])
			typ[a][b] = 1 + 2*best + int(H[b]>>uint(best)&1)
		}
	}
	nE = len(ei)
}

func secure(X, Y uint32) bool {
	var m [64]uint8 // owners seen for each hand of Eve
	for x := X; x != 0; x &= x - 1 {
		a := bits.TrailingZeros32(x)
		for y := Y; y != 0; y &= y - 1 {
			b := bits.TrailingZeros32(y)
			if t := typ[a][b]; t > 0 {
				m[eve[a][b]] |= 1 << uint((t-1)&1)
			}
		}
	}
	for i := 0; i < nE; i++ {
		if m[i] == 1 || m[i] == 2 {
			return false
		}
	}
	return true
}

// informed: all deals of the hand h with a partner in S have the same best card and owner; alice: h is a hand of Alice
func informed(h int, S uint32, alice bool) bool {
	s := 0
	for ; S != 0; S &= S - 1 {
		p := bits.TrailingZeros32(S)
		t := typ[h][p]
		if !alice {
			t = typ[p][h]
		}
		if t > 0 {
			if s == 0 {
				s = t
			} else if s != t {
				return false
			}
		}
	}
	return true
}

// run returns the pass in which the box of all hands is marked, 0 if it is never marked
func run(silent bool) int {
	N := uint32(1) << n
	mark = make([]uint64, (uint64(N)*uint64(N)+63)/64)
	infoA := make([]uint32, N) // infoA[Y]: the hands of Alice that are informed over Y (hands without a partner included)
	infoB := make([]uint32, N) // infoB[X]: the same for Bob
	for S := uint32(0); S < N; S++ {
		for a := 0; a < int(n); a++ {
			if informed(a, S, true) {
				infoA[S] |= 1 << uint(a)
			}
			if informed(a, S, false) {
				infoB[S] |= 1 << uint(a)
			}
		}
	}
	leaves := 0
	for Y := uint32(0); Y < N; Y++ {
		al := infoA[Y]
		for X := al; ; X = (X - 1) & al {
			if Y&^infoB[X] == 0 && secure(X, Y) {
				set(X, Y)
				leaves++
			}
			if X == 0 {
				break
			}
		}
	}
	disj := make([]uint32, n) // disj[a]: the hands disjoint from the hand a
	for a := range H {
		for b := range H {
			if H[a]&H[b] == 0 {
				disj[a] |= 1 << uint(b)
			}
		}
	}
	U := make([]uint32, N)
	idle, pass, first := 0, 0, 0
	for idle < 2 {
		alice := pass%2 == 0
		pass++
		added := 0
		for Z := uint32(0); Z < N; Z++ { // Z: the set of the player who does not move
			for x := uint32(0); x < N; x++ {
				g := false
				if alice {
					g = get(x, Z)
				} else {
					g = get(Z, x)
				}
				U[x] = 0
				if g {
					U[x] = x
				}
			}
			for b := uint32(1); b < N; b <<= 1 { // U[x] becomes the union of all marked subsets of x
				for s := uint32(0); s < N; s += 2 * b {
					lo := U[s : s+b]
					hi := U[s+b : s+2*b]
					for i := range lo {
						hi[i] |= lo[i]
					}
				}
			}
			for x := uint32(0); x < N; x++ {
				S := x &^ U[x] // the hands that would have to stop
				if S != 0 {
					if !silent {
						continue
					}
					own, oth := infoA[Z], infoB[x]
					if !alice {
						own, oth = infoB[Z], infoA[x]
					}
					if S&^own != 0 {
						continue
					}
					var p uint32
					for s := S; s != 0; s &= s - 1 {
						p |= disj[bits.TrailingZeros32(s)]
					}
					if p&Z&^oth != 0 {
						continue
					}
				}
				X, Y := x, Z
				if !alice {
					X, Y = Z, x
				}
				if get(X, Y) || S != 0 && !secure(X, Y) {
					continue
				}
				set(X, Y)
				added++
			}
		}
		if first == 0 && get(N-1, N-1) {
			first = pass
		}
		fmt.Printf("  pass %d (%s): added %d, box of all hands marked: %v\n", pass, map[bool]string{true: "Alice", false: "Bob"}[alice], added, get(N-1, N-1))
		if added == 0 {
			idle++
		} else {
			idle = 0
		}
	}
	c := 0
	for _, w := range mark {
		c += bits.OnesCount64(w)
	}
	fmt.Printf("  good leaves %d, marked boxes %d\n", leaves, c)
	return first
}

func main() {
	e, want := 0, 0
	if len(os.Args) > 2 {
		e, _ = strconv.Atoi(os.Args[1])
	}
	if len(os.Args) > 3 {
		want, _ = strconv.Atoi(os.Args[3])
	}
	if e != 1 && e != 2 || (os.Args[2] != "solvable" || want == 0) && os.Args[2] != "unsolvable" {
		fmt.Println("usage: closure_full e unsolvable | closure_full e solvable r   (e = 1 or 2)")
		os.Exit(2)
	}
	setup(4 + e)
	ok := true
	for _, silent := range []bool{false, true} {
		fmt.Printf("type (2,2,%d), %s stops, %d x %d hands\n", e, map[bool]string{true: "silent", false: "public"}[silent], n, n)
		first := run(silent)
		if first == 0 {
			fmt.Println("  the box of all hands is not marked: unsolvable")
		} else {
			fmt.Printf("  the box of all hands is first marked in pass %d: solvable, least number of announcements %d\n", first, first)
		}
		ok = ok && first == want
	}
	if !ok {
		fmt.Println("FAIL")
		os.Exit(1)
	}
	fmt.Println("PASS")
}
