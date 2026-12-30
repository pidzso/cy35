// Is the box of all hands of the type (a,b,e) in the family F' of the paper, in which players may also stop silently?
//
//	go run -C closure_sets_b . a b e unsolvable|solvable [checkpoint-file] [minutes] [workspace in million nodes]
//	go run -C closure_sets_b . a b e count
//
// The program goes through the sets Y of hands of Bob by increasing size, one set for each class of sets that differ by
// a permutation of the bad cards, and computes the family S(Y) of all sets X of hands of Alice with (X,Y) in F'. The
// method and its proof idea are described in treat.go, the checkpoint file in file.go, the diagrams in workspace.go.
//
// Notation. Hands are masks of cards. A hand of Alice is given by its complement D, so (D,B) is a deal if B is inside
// D, and then Eve holds D minus B. The class of a deal is its best card, the least card that Eve does not hold. For
// given D or given B the class also tells the owner. "Hand i" is the hand with number i; the hands B and the
// complements D are numbered in increasing order of their masks, and sets of hands are masks of these numbers. The
// representative of a class of sets Y is its least mask.
//
// The line of a size gives the number of classes of sets Y, the number of those with new(Y) not empty (treat.go), the
// number of those for which the set of all hands of Alice is in S(Y), and two values for the comparison with another
// program. Let M(Y) be the set of the hands of Alice that have a deal over Y and occur in some X in S(Y). "live hands"
// is the sum of the sizes of the sets M(Y); "digest" is the beginning, 16 hex digits, of the SHA-256 value of the
// sequence of all Y, 4 bytes, and M(Y), 8 bytes, least byte first, Y increasing.
package main

import (
	"crypto/sha256"
	"fmt"
	"math/bits"
	"os"
	"strconv"
	"time"
)

var (
	ca, cb, ce int          // cards of Alice, Bob, Eve
	aH, bH, eH []uint32     // the hands; Alice's by their complements
	m, n       int          // numbers of hands of Alice and Bob
	deal       [35][21]int8 // class of the deal, -1 if there is none
	partner    [35][21]int8 // partner[E][B] = number of the complement E u B, -1 if E and B meet
	bobOwns    [35][21]bool // in this deal
	yOf        [35]uint32   // the hands of Bob that have a deal with D
	xOf        [21]uint64   // the hands of Alice that have a deal with B
	permA      [][]uint8    // the permutations of the bad cards on the hands of Alice
	permB      [][]uint8    // and of Bob
	inverse    []uint8
	permT      [][5][128]uint64 // permA for sets, 7 hands at a time
	rep        []uint32         // representative of the class of Y
	pid        []uint8          // a permutation that takes rep[Y] to Y
	classes    [][]uint32       // the representatives of each size, increasing
	classSize  = map[uint32]uint64{}
	allA       uint64
)

func pop(x uint32) int   { return bits.OnesCount32(x) }
func pop64(x uint64) int { return bits.OnesCount64(x) }

func choose(size, k int) (r int) { // binomial coefficient
	r = 1
	for i := 1; i <= k; i++ {
		r = r * (size - k + i) / i
	}
	return r
}

// all hands of k cards, by the next larger mask with the same number of cards
func hands(k int) []uint32 {
	cards := uint(ca + cb + ce)
	var r []uint32
	for x := uint64(1)<<k - 1; x < 1<<cards; {
		r = append(r, uint32(x))
		low := x & -x
		up := x + low
		x = up | (x^up)/low>>2
	}
	return r
}

func position(l []uint32, x uint32) int {
	for i, y := range l {
		if x == y {
			return i
		}
	}
	return -1
}

func setup() {
	aH, bH, eH = hands(cb+ce), hands(cb), hands(ce)
	m, n = len(aH), len(bH)
	allA = 1<<uint(m) - 1
	for i := range deal {
		for j := range deal[i] {
			deal[i][j], partner[i][j] = -1, -1
		}
	}
	for k, E := range eH {
		best := bits.TrailingZeros32(^E)
		for j, B := range bH {
			if B&E != 0 {
				continue
			}
			i := position(aH, B|E)
			partner[k][j] = int8(i)
			bobOwns[k][j] = B>>uint(best)&1 == 1
			deal[i][j] = int8(best)
			yOf[i] |= 1 << uint(j)
			xOf[j] |= 1 << uint(i)
		}
	}
	// the permutations of the bad cards ce+1, ..., the identity first
	cards := ca + cb + ce
	image := make([]int, 0, cards)
	taken := uint32(0)
	var extend func()
	extend = func() {
		c := len(image)
		if c < cards {
			for d := range cards {
				if taken>>uint(d)&1 == 0 && (c > ce || d == c) {
					taken |= 1 << uint(d)
					image = append(image, d)
					extend()
					image = image[:c]
					taken &^= 1 << uint(d)
				}
			}
			return
		}
		on := func(l []uint32) []uint8 {
			q := make([]uint8, len(l))
			for i, h := range l {
				x := uint32(0)
				for c, d := range image {
					x |= h >> uint(c) & 1 << uint(d)
				}
				q[i] = uint8(position(l, x))
			}
			return q
		}
		permA, permB = append(permA, on(aH)), append(permB, on(bH))
	}
	extend()
	for _, p := range permA {
		var t [5][128]uint64
		for i, q := range p {
			for x := range 128 {
				if x>>uint(i%7)&1 == 1 {
					t[i/7][x] |= 1 << q
				}
			}
		}
		permT = append(permT, t)
		for h, q := range permA {
			same := true
			for i := range p {
				same = same && int(q[p[i]]) == i
			}
			if same {
				inverse = append(inverse, uint8(h))
			}
		}
	}
	// the classes of sets of hands of Bob
	rep = make([]uint32, 1<<uint(n))
	pid = make([]uint8, 1<<uint(n))
	classes = make([][]uint32, n+1)
	half := uint(n+1) / 2
	left, right := make([][]uint32, len(permB)), make([][]uint32, len(permB)) // images of the two halves of Y
	for g, p := range permB {
		table := func(from, to uint) []uint32 {
			t := make([]uint32, 1<<(to-from))
			for x := 1; x < len(t); x++ {
				t[x] = t[x&(x-1)] | 1<<p[from+uint(bits.TrailingZeros(uint(x)))]
			}
			return t
		}
		left[g], right[g] = table(0, half), table(half, uint(n))
	}
	for y := uint32(1); y < 1<<uint(n); y++ {
		if rep[y] != 0 {
			continue
		}
		for g := range permB {
			z := left[g][y&(1<<half-1)] | right[g][y>>half]
			if rep[z] == 0 {
				rep[z] = y
				pid[z] = uint8(g)
				classSize[y]++
			}
		}
		classes[pop(y)] = append(classes[pop(y)], y)
	}
}

// permute a set of hands of Alice
func permMask(g uint8, x uint64) uint64 {
	t := &permT[g]
	return t[0][x&127] | t[1][x>>7&127] | t[2][x>>14&127] | t[3][x>>21&127] | t[4][x>>28&127]
}

func wrongUse() {
	fmt.Println("usage: go run -C closure_sets_b . a b e unsolvable|solvable [checkpoint-file] [minutes] [workspace in million nodes]")
	fmt.Println("       go run -C closure_sets_b . a b e count")
	fmt.Println("a, b, e at least 1, a+b at most 6, at most 21 hands of Bob and 35 of Alice; exit code 4")
	os.Exit(4)
}

func main() {
	t0 := time.Now()
	args := os.Args[1:]
	if len(args) < 4 || len(args) > 7 {
		wrongUse()
	}
	number := func(i int, low, high float64) float64 {
		if i >= len(args) {
			return 0
		}
		x, err := strconv.ParseFloat(args[i], 64)
		if err != nil || !(x >= low && x <= high) {
			wrongUse()
		}
		return x
	}
	whole := func(i, low, high int) int {
		x := number(i, float64(low), float64(high))
		if x != float64(int(x)) {
			wrongUse()
		}
		return int(x)
	}
	ca, cb, ce = whole(0, 1, 5), whole(1, 1, 5), whole(2, 1, 10)
	stated := args[3]
	limit, million := number(5, 0, 1e6), whole(6, 1, 500)
	if ca+cb > 6 || choose(ca+cb+ce, ca) > 35 || choose(ca+cb+ce, cb) > 21 ||
		stated != "solvable" && stated != "unsolvable" && (stated != "count" || len(args) > 4) {
		wrongUse()
	}
	setup()
	sum := 0
	for _, l := range classes {
		sum += len(l)
	}
	fmt.Printf("type (%d,%d,%d): %d hands of Alice, %d hands of Bob, %d permutations of the bad cards, %d orbits of sets Y\n",
		ca, cb, ce, m, n, len(permA), sum)

	// 12 bytes for each node of the workspace, 4 for each place of the hash table, 16 for each entry of the cache
	if n > 16 {
		w = newBdd(max(million, 60*btoi(million == 0))*1000000, 24, 23)
	} else {
		w = newBdd(max(million, 4*btoi(million == 0))*1000000, 21, 20)
	}
	var file *recordFile
	if len(args) > 4 {
		file = openRecords(args[4])
	}
	boxes := uint64(1) << uint(m) // with Y empty
	// covered: the hands of Bob in the sets Y so far, with all sets of their classes, for which the set of all hands of
	// Alice is in S(Y). When these are all his hands, the box of all hands is the union of such boxes, so it is in F'
	// and the larger sizes tell nothing new. The set Y of all hands is the last one, so this also covers the full run.
	covered, everyHand := uint32(0), uint32(1)<<uint(n)-1
	allNew, treated, last := 0, 0, 0
	for size := 1; size <= n && (covered != everyHand || stated == "count"); size++ {
		last = size
		treated += len(classes[size])
		sBefore, sNow = sNow, map[uint32]*stored{}
		news, full, live := 0, 0, 0
		digest := sha256.New()
		for k, y := range classes[size] {
			r, known := file.next(y)
			if !known {
				if limit > 0 && time.Since(t0).Minutes() > limit {
					file.close()
					fmt.Printf("stopped at size %d after %d of %d orbits\n", size, k, len(classes[size]))
					fmt.Println("NOT FINISHED, run the same command again")
					os.Exit(2)
				}
				r = treat(y)
				file.add(y, r)
			}
			if r.fresh != nil {
				newSets[y] = r.fresh.register()
				news++
			}
			if r.s != nil {
				sNow[y] = r.s.register()
			}
			if r.all {
				full++
				for _, p := range permB {
					for z := y; z != 0; z &= z - 1 {
						covered |= 1 << p[bits.TrailingZeros32(z)]
					}
				}
			}
			live += pop64(r.live)
			var b [12]byte
			for i := range b {
				if i < 4 {
					b[i] = byte(y >> uint(8*i))
				} else {
					b[i] = byte(r.live >> uint(8*(i-4)))
				}
			}
			digest.Write(b[:])
			if stated == "count" {
				if r.s != nil {
					boxes += classSize[y] * r.s.count()
				} else {
					boxes += classSize[y] << uint(pop64(withoutDeal(y)))
				}
			}
		}
		allNew += news
		fmt.Printf("size %d: orbits %d, new(Y) not empty %d, all hands of Alice solvable %d, live hands %d, digest %x\n",
			size, len(classes[size]), news, full, live, digest.Sum(nil)[:8])
	}
	file.end()
	if stated == "count" {
		fmt.Println("marked boxes", boxes)
		return
	}
	fmt.Printf("sizes 1 to %d: orbits %d, new(Y) not empty %d\n", last, treated, allNew)
	answer := covered == everyHand
	if answer {
		fmt.Println("the box of all hands is in F': solvable")
	} else {
		fmt.Println("the box of all hands is not in F': unsolvable")
	}
	if answer != (stated == "solvable") {
		fmt.Println("FAIL")
		os.Exit(1)
	}
	fmt.Println("PASS")
}

func btoi(x bool) int {
	if x {
		return 1
	}
	return 0
}
