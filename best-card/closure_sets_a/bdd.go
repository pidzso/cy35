package main

import (
	"fmt"
	"math/bits"
	"os"
)

// Binary decision diagrams. A diagram stands for a family of sets X of hands of Alice; variable d is "hand d is in X".
// All diagrams share one table of nodes; 0 is the empty family, 1 the family of all sets. Equal families have equal
// numbers. The table has a fixed size; nodes that no kept diagram uses are swept away now and then.

type Node struct{ lo, hi, next, v uint32 }  // next: chain of the hash table, or the list of free nodes
type Entry struct{ a, b, op, result uint32 } // one place of the cache of results

const terminal = 1 << 20 // level of 0 and 1, below all variables

const (
	opAnd = 1 + iota
	opOr
	opMinus
	opUp
	opIf   // plus the variable, shifted by 8
	opWith // the same
	opMove // plus the number of the permutation, shifted by 8
)

var (
	nodes   []Node
	heads   []uint32
	cache   []Entry
	free    uint32 // first node of the list of free nodes
	top     uint32 // nodes from here on were never used
	used    uint32 // nodes in use
	marks   []uint64
	visited = map[uint32]bool{}
	moveVar [][]uint32 // moveVar[g][d]: image of hand d under permutation g
)

func initTable(size int, cacheSize int) {
	h := 1 << (bits.Len(uint(size)) - 1)
	nodes, heads, cache = make([]Node, size), make([]uint32, h), make([]Entry, cacheSize)
	marks = make([]uint64, (size+63)/64)
	nodes[0].v, nodes[1].v = terminal, terminal
	top, used = 2, 2
}

func fuller(percent int) bool { return int(used) > len(nodes)/100*percent }

func tableFull() {
	fmt.Println("the table of nodes is full; take a larger one (last argument)")
	fmt.Println("NOT FINISHED, run the same command again with a larger table")
	os.Exit(3)
}

func hash(a, b, c uint32) uint32 {
	x := uint64(a)*0x9E3779B97F4A7C15 ^ uint64(b)*0xC2B2AE3D27D4EB4F ^ uint64(c)*0x165667B19E3779F9
	x ^= x >> 29
	x *= 0x9FB21C651E98DF25
	return uint32(x >> 32)
}

func place(op, a, b uint32) *Entry { return &cache[hash(a, b, op)&uint32(len(cache)-1)] }

// node: if variable v then hi else lo
func node(v, lo, hi uint32) uint32 {
	if lo == hi {
		return lo
	}
	h := hash(v, lo, hi) & uint32(len(heads)-1)
	for i := heads[h]; i != 0; i = nodes[i].next {
		if p := &nodes[i]; p.v == v && p.lo == lo && p.hi == hi {
			return i
		}
	}
	i := free
	if i != 0 {
		free = nodes[i].next
	} else {
		if int(top) >= len(nodes) {
			tableFull()
		}
		i = top
		top++
	}
	used++
	nodes[i] = Node{lo, hi, heads[h], v}
	heads[h] = i
	return i
}

func mark(i uint32) {
	for i > 1 && marks[i>>6]>>(i&63)&1 == 0 {
		marks[i>>6] |= 1 << (i & 63)
		mark(nodes[i].lo)
		i = nodes[i].hi
	}
}

// sweep frees every node without a mark and empties the cache.
func sweep() {
	clear(heads)
	clear(cache)
	free, used = 0, 2
	for i := top - 1; i >= 2; i-- {
		p := &nodes[i]
		if marks[i>>6]>>(i&63)&1 != 0 {
			h := hash(p.v, p.lo, p.hi) & uint32(len(heads)-1)
			p.next = heads[h]
			heads[h] = i
			used++
		} else {
			p.next = free
			free = i
		}
	}
}

func and(a, b uint32) uint32 {
	if a > b {
		a, b = b, a
	}
	if a == 0 {
		return 0
	}
	if a == 1 || a == b {
		return b
	}
	c := place(opAnd, a, b)
	if c.a == a && c.b == b && c.op == opAnd {
		return c.result
	}
	p, q := nodes[a], nodes[b]
	var r uint32
	switch {
	case p.v == q.v:
		r = node(p.v, and(p.lo, q.lo), and(p.hi, q.hi))
	case p.v < q.v:
		r = node(p.v, and(p.lo, b), and(p.hi, b))
	default:
		r = node(q.v, and(a, q.lo), and(a, q.hi))
	}
	*c = Entry{a, b, opAnd, r}
	return r
}

func or(a, b uint32) uint32 {
	if a > b {
		a, b = b, a
	}
	if a == 1 {
		return 1
	}
	if a == 0 || a == b {
		return b
	}
	c := place(opOr, a, b)
	if c.a == a && c.b == b && c.op == opOr {
		return c.result
	}
	p, q := nodes[a], nodes[b]
	var r uint32
	switch {
	case p.v == q.v:
		r = node(p.v, or(p.lo, q.lo), or(p.hi, q.hi))
	case p.v < q.v:
		r = node(p.v, or(p.lo, b), or(p.hi, b))
	default:
		r = node(q.v, or(a, q.lo), or(a, q.hi))
	}
	*c = Entry{a, b, opOr, r}
	return r
}

// minus: the members of a that are not in b
func minus(a, b uint32) uint32 {
	if a == 0 || b == 1 || a == b {
		return 0
	}
	if b == 0 {
		return a
	}
	c := place(opMinus, a, b)
	if c.a == a && c.b == b && c.op == opMinus {
		return c.result
	}
	p, q := nodes[a], nodes[b]
	var r uint32
	switch {
	case p.v == q.v:
		r = node(p.v, minus(p.lo, q.lo), minus(p.hi, q.hi))
	case p.v < q.v:
		r = node(p.v, minus(p.lo, b), minus(p.hi, b))
	default:
		r = node(q.v, minus(a, q.lo), minus(a, q.hi))
	}
	*c = Entry{a, b, opMinus, r}
	return r
}

// supersets: all X that contain some member of a
func supersets(a uint32) uint32 {
	if a < 2 {
		return a
	}
	c := place(opUp, a, 0)
	if c.a == a && c.op == opUp {
		return c.result
	}
	p := nodes[a]
	l := supersets(p.lo)
	r := node(p.v, l, or(l, supersets(p.hi)))
	*c = Entry{a, 0, opUp, r}
	return r
}

// with: the members of a that contain hand v
func with(a, v uint32) uint32 {
	if a == 0 {
		return 0
	}
	p := nodes[a]
	if p.v > v {
		return node(v, 0, a)
	}
	if p.v == v {
		return node(v, 0, p.hi)
	}
	op := opWith | v<<8
	c := place(op, a, 0)
	if c.a == a && c.op == op {
		return c.result
	}
	r := node(p.v, with(p.lo, v), with(p.hi, v))
	*c = Entry{a, 0, op, r}
	return r
}

// choose: the X that are in h if they contain hand v, and in l otherwise
func choose(v, l, h uint32) uint32 {
	if l == h {
		return l
	}
	p, q := nodes[l], nodes[h]
	if p.v > v && q.v > v {
		return node(v, l, h)
	}
	op := opIf | v<<8
	c := place(op, l, h)
	if c.a == l && c.b == h && c.op == op {
		return c.result
	}
	t := min(p.v, q.v)
	if t >= v {
		if p.v == v {
			l = p.lo
		}
		if q.v == v {
			h = q.hi
		}
		return node(v, l, h)
	}
	l0, l1, h0, h1 := l, l, h, h
	if p.v == t {
		l0, l1 = p.lo, p.hi
	}
	if q.v == t {
		h0, h1 = q.lo, q.hi
	}
	r := node(t, choose(v, l0, h0), choose(v, l1, h1))
	*c = Entry{l, h, op, r}
	return r
}

// move: the family with permutation g applied to all hands
func move(a uint32, g uint32) uint32 {
	if a < 2 || g == 0 {
		return a
	}
	op := opMove | g<<8
	c := place(op, a, 0)
	if c.a == a && c.op == op {
		return c.result
	}
	p := nodes[a]
	r := choose(moveVar[g][p.v], move(p.lo, g), move(p.hi, g))
	*c = Entry{a, 0, op, r}
	return r
}

// variables that occur in the diagram, in increasing order
func support(a uint32) (r []uint32) {
	clear(visited)
	var in uint64
	var walk func(uint32)
	walk = func(i uint32) {
		if i > 1 && !visited[i] {
			visited[i] = true
			in |= 1 << nodes[i].v
			walk(nodes[i].lo)
			walk(nodes[i].hi)
		}
	}
	walk(a)
	for ; in != 0; in &= in - 1 {
		r = append(r, uint32(bits.TrailingZeros64(in)))
	}
	return r
}

// occurring: the hands that are in at least one member
func occurring(a uint32) uint64 {
	if a == 0 {
		return 0
	}
	clear(visited)
	r := uint64(0)
	skipped := func(from, to uint32) { // levels that a path jumps over: both values are possible
		for v := from; v < min(to, uint32(nAlice)); v++ {
			r |= 1 << v
		}
	}
	var walk func(uint32)
	walk = func(i uint32) {
		if i < 2 || visited[i] {
			return
		}
		visited[i] = true
		p := nodes[i]
		if p.hi != 0 {
			r |= 1 << p.v
			skipped(p.v+1, nodes[p.hi].v)
			walk(p.hi)
		}
		if p.lo != 0 {
			skipped(p.v+1, nodes[p.lo].v)
			walk(p.lo)
		}
	}
	skipped(0, nodes[a].v)
	walk(a)
	return r
}

// members: number of sets X in the family
func members(a uint32) uint64 {
	memo := map[uint32]uint64{}
	level := func(i uint32) uint32 { return min(nodes[i].v, uint32(nAlice)) }
	var count func(uint32) uint64 // over the variables from the level of the node on
	count = func(i uint32) uint64 {
		if i < 2 {
			return uint64(i)
		}
		if r, ok := memo[i]; ok {
			return r
		}
		p := nodes[i]
		r := count(p.lo)<<(level(p.lo)-p.v-1) + count(p.hi)<<(level(p.hi)-p.v-1)
		memo[i] = r
		return r
	}
	return count(a) << level(a)
}

func containsAll(a uint32) bool { // is the set of all hands of Alice a member
	for a > 1 {
		a = nodes[a].hi
	}
	return a == 1
}
