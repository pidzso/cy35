package main

import (
	"fmt"
	"math/bits"
	"os"
)

// Workspace of reduced ordered decision diagrams for families of sets of hands of Alice. It serves one set Y of hands
// of Bob at a time and is emptied afterwards; nothing in it is freed one by one. Node 0 is false, node 1 is true. A
// node is one word: variable (6 bits), the diagram for "true" (29 bits), the diagram for "false" (29 bits).

const idBits = 29
const idMask = 1<<idBits - 1

type centry struct {
	key uint64
	res uint32
	ep  uint32 // entries of an earlier use of the workspace have another number here
}

type Bdd struct {
	n      []uint64
	next   []uint32 // chain of the hash table
	tab    []uint32
	tmask  uint64
	cache  []centry
	cmask  uint64
	ep     uint32
	budget int // if positive: number of new nodes that are still allowed
}

type overBudget struct{} // thrown when the budget is used up

func newBdd(maxNodes int, tabBits, cacheBits uint) *Bdd {
	w := &Bdd{
		n:     make([]uint64, 2, maxNodes),
		next:  make([]uint32, 2, maxNodes),
		tab:   make([]uint32, 1<<tabBits),
		cache: make([]centry, 1<<cacheBits),
	}
	w.n[0] = 63 << 58
	w.n[1] = 63<<58 | 1
	w.reset()
	return w
}

func mix(k uint64) uint64 {
	k ^= k >> 32
	k *= 0xd6e8feb86659fd93
	k ^= k >> 32
	k *= 0xd6e8feb86659fd93
	return k ^ k>>32
}

func (w *Bdd) reset() {
	clear(w.tab[:w.tmask+1])
	w.tmask = 1<<12 - 1 // small tables for the many small sets; they grow with the number of nodes
	w.cmask = 1<<13 - 1
	w.n = w.n[:2]
	w.next = w.next[:2]
	w.ep++
}

func (w *Bdd) v(x uint32) uint32  { return uint32(w.n[x] >> 58) }
func (w *Bdd) lo(x uint32) uint32 { return uint32(w.n[x] & idMask) }
func (w *Bdd) hi(x uint32) uint32 { return uint32(w.n[x] >> idBits & idMask) }

// four times larger tables; a cache entry is found only by its full key, so old entries do no harm
func (w *Bdd) grow() {
	clear(w.tab[:w.tmask+1])
	w.tmask = min(w.tmask*4+3, uint64(len(w.tab)-1))
	w.cmask = min(w.cmask*4+3, uint64(len(w.cache)-1))
	for i := 2; i < len(w.n); i++ {
		h := mix(w.n[i]) & w.tmask
		w.next[i] = w.tab[h]
		w.tab[h] = uint32(i)
	}
}

func (w *Bdd) mk(v, lo, hi uint32) uint32 {
	if lo == hi {
		return lo
	}
	word := uint64(v)<<58 | uint64(hi)<<idBits | uint64(lo)
	h := mix(word) & w.tmask
	for i := w.tab[h]; i != 0; i = w.next[i] {
		if w.n[i] == word {
			return i
		}
	}
	if len(w.n) >= cap(w.n) {
		fmt.Println("the workspace is full; take a larger one (last argument)")
		fmt.Println("NOT FINISHED, run the same command again with a larger workspace")
		os.Exit(3)
	}
	if w.budget > 0 {
		if w.budget--; w.budget == 0 {
			panic(overBudget{})
		}
	}
	if uint64(len(w.n)) > w.tmask && w.tmask+1 < uint64(len(w.tab)) {
		w.grow()
		h = mix(word) & w.tmask
	}
	i := uint32(len(w.n))
	w.n = append(w.n, word)
	w.next = append(w.next, w.tab[h])
	w.tab[h] = i
	return i
}

const (
	opAnd    = iota
	opOr
	opDiff
	opUp
	opStored
	opRename
	opIte // plus the variable
)

func (w *Bdd) get(op uint32, x, y uint32) (uint32, bool, uint64, uint64) {
	k := uint64(op)<<58 | uint64(x)<<idBits | uint64(y)
	h := mix(k) & w.cmask
	e := &w.cache[h]
	if e.key == k && e.ep == w.ep {
		return e.res, true, k, h
	}
	return 0, false, k, h
}

func (w *Bdd) put(k, h uint64, r uint32) uint32 {
	w.cache[h] = centry{k, r, w.ep}
	return r
}

// split: the two diagrams below x for the variable v, which is not below the variable of x
func (w *Bdd) split(x, v uint32) (uint32, uint32) {
	if w.v(x) == v {
		return w.lo(x), w.hi(x)
	}
	return x, x
}

func (w *Bdd) and(x, y uint32) uint32 {
	if x > y {
		x, y = y, x
	}
	if x == 0 {
		return 0
	}
	if x == 1 || x == y {
		return y
	}
	r, ok, k, h := w.get(opAnd, x, y)
	if ok {
		return r
	}
	v := min(w.v(x), w.v(y))
	x0, x1 := w.split(x, v)
	y0, y1 := w.split(y, v)
	r = w.and(x0, y0)
	return w.put(k, h, w.mk(v, r, w.and(x1, y1)))
}

func (w *Bdd) or(x, y uint32) uint32 {
	if x > y {
		x, y = y, x
	}
	if x == 0 || x == y {
		return y
	}
	if x == 1 {
		return 1
	}
	r, ok, k, h := w.get(opOr, x, y)
	if ok {
		return r
	}
	v := min(w.v(x), w.v(y))
	x0, x1 := w.split(x, v)
	y0, y1 := w.split(y, v)
	r = w.or(x0, y0)
	return w.put(k, h, w.mk(v, r, w.or(x1, y1)))
}

// x and not y
func (w *Bdd) diff(x, y uint32) uint32 {
	if x == 0 || y == 1 || x == y {
		return 0
	}
	if y == 0 {
		return x
	}
	r, ok, k, h := w.get(opDiff, x, y)
	if ok {
		return r
	}
	v := min(w.v(x), w.v(y))
	x0, x1 := w.split(x, v)
	y0, y1 := w.split(y, v)
	r = w.diff(x0, y0)
	return w.put(k, h, w.mk(v, r, w.diff(x1, y1)))
}

// { X in x : some Z in f is a subset of X }
func (w *Bdd) up(x, f uint32) uint32 {
	if x == 0 || f == 0 {
		return 0
	}
	if f == 1 || x == f {
		return x
	}
	r, ok, k, h := w.get(opUp, x, f)
	if ok {
		return r
	}
	v := min(w.v(x), w.v(f))
	x0, x1 := w.split(x, v)
	f0, f1 := w.split(f, v)
	if f0 != f1 && x1 != 0 {
		f1 = w.or(f0, f1)
	}
	r = w.up(x0, f0)
	return w.put(k, h, w.mk(v, r, w.up(x1, f1)))
}

// if variable v then t else f
func (w *Bdd) ite(v, f, t uint32) uint32 {
	if f == t {
		return f
	}
	top := min(w.v(f), w.v(t))
	if v < top {
		return w.mk(v, f, t)
	}
	r, ok, k, h := w.get(opIte+v, f, t)
	if ok {
		return r
	}
	f0, f1 := w.split(f, top)
	t0, t1 := w.split(t, top)
	if top == v {
		return w.put(k, h, w.mk(v, f0, t1))
	}
	r = w.ite(v, f0, t0)
	return w.put(k, h, w.mk(top, r, w.ite(v, f1, t1)))
}

// no variable of the mask is true
func (w *Bdd) none(mask uint64) uint32 {
	r := uint32(1)
	for mask != 0 {
		v := 63 - bits.LeadingZeros64(mask)
		mask &^= 1 << uint(v)
		r = w.mk(uint32(v), r, 0)
	}
	return r
}

// some variable of the mask is true
func (w *Bdd) some(mask uint64) uint32 {
	r := uint32(0)
	for mask != 0 {
		v := 63 - bits.LeadingZeros64(mask)
		mask &^= 1 << uint(v)
		r = w.mk(uint32(v), r, 1)
	}
	return r
}

func (w *Bdd) orAll(l []uint32) uint32 {
	if len(l) == 0 {
		return 0
	}
	for len(l) > 1 {
		j := 0
		for i := 0; i < len(l); i += 2 {
			l[j] = l[i]
			if i+1 < len(l) {
				l[j] = w.or(l[i], l[i+1])
			}
			j++
		}
		l = l[:j]
	}
	return l[0]
}

// Stored families: diagrams outside the workspace, nodes with children first; 0 false, 1 true, node number i has
// number i+2, the last node is the root. A family without nodes is not stored.
type stored struct {
	v      []uint8
	lo, hi []uint32
	supp   uint64   // variables that occur in some member
	base   uint32   // its nodes have the numbers base+2, base+3, ... among all stored nodes; used by the cache
	with   []uint64 // with[D]: the union of the members that contain D; computed when it is asked for
}

var nextBase uint32

func (f *stored) register() *stored {
	f.base = nextBase
	nextBase += uint32(len(f.v)) + 2
	if nextBase > idMask {
		panic("too many stored nodes")
	}
	f.supp = f.occurring(-1)
	return f
}

var (
	stamp   []uint32 // stamp[x] = stampNo: node x of the workspace was visited
	stampNo uint32
	idOf    []uint32
	someBuf []bool // buffers for a pass over a stored family
	unBuf   []uint64
	rootBuf []uint32
)

func (w *Bdd) newStamp() {
	if len(stamp) < len(w.n) {
		stamp, idOf = nil, nil
		stamp, idOf, stampNo = make([]uint32, len(w.n)*5/4), make([]uint32, len(w.n)*5/4), 0
	}
	stampNo++
}

// size of a diagram
func (w *Bdd) size(x uint32) int {
	w.newStamp()
	c := 0
	var rec func(x uint32)
	rec = func(x uint32) {
		for x > 1 && stamp[x] != stampNo {
			stamp[x] = stampNo
			c++
			rec(w.lo(x))
			x = w.hi(x)
		}
	}
	rec(x)
	return c
}

// store copies a diagram out of the workspace
func (w *Bdd) store(x uint32) *stored {
	f := &stored{}
	w.newStamp()
	var rec func(x uint32) uint32
	rec = func(x uint32) uint32 {
		if x < 2 {
			return x
		}
		if stamp[x] != stampNo {
			l := rec(w.lo(x))
			h := rec(w.hi(x))
			f.v, f.lo, f.hi = append(f.v, uint8(w.v(x))), append(f.lo, l), append(f.hi, h)
			stamp[x] = stampNo
			idOf[x] = uint32(len(f.v) + 1)
		}
		return idOf[x]
	}
	rec(x)
	return f
}

// load brings a stored family back
func (w *Bdd) load(f *stored) uint32 {
	k := len(f.v)
	if cap(rootBuf) < k+2 {
		rootBuf = make([]uint32, 2*k+2)
	}
	r := rootBuf[:k+2]
	r[0], r[1] = 0, 1
	for i, v := range f.v {
		r[i+2] = w.mk(uint32(v), r[f.lo[i]], r[f.hi[i]])
	}
	return r[k+1]
}

// compact empties the workspace and keeps the diagrams in l
func (w *Bdd) compact(l []*uint32) {
	budget := w.budget
	w.budget = 0
	fs := make([]*stored, len(l))
	for i, x := range l {
		if *x > 1 {
			fs[i] = w.store(*x)
		}
	}
	w.reset()
	for i, x := range l {
		if fs[i] != nil {
			*x = w.load(fs[i])
		}
	}
	w.budget = budget
}

// occurring: the variables that occur in some member; for D >= 0 only members that contain D count
func (f *stored) occurring(D int) uint64 {
	k := len(f.v)
	if cap(unBuf) < k+2 {
		someBuf, unBuf = make([]bool, 2*k+2), make([]uint64, 2*k+2)
	}
	has, un := someBuf[:k+2], unBuf[:k+2] // for the part below a node: is there a member; the union of the members
	has[0], has[1], un[0], un[1] = false, true, 0, 0
	level := func(x uint32) uint {
		if x < 2 {
			return uint(m)
		}
		return uint(f.v[x-2])
	}
	for i := 0; i < k; i++ {
		v := uint(f.v[i])
		l, h := f.lo[i], f.hi[i]
		var u uint64
		t := false
		if int(v) != D && has[l] { // variables between two levels are free, so they occur
			t = true
			u |= un[l] | (1<<level(l) - 1<<(v+1))
		}
		if has[h] {
			t = true
			u |= un[h] | (1<<level(h) - 1<<(v+1)) | 1<<v
		}
		has[i+2], un[i+2] = t, u
	}
	r := uint32(k + 1)
	if !has[r] {
		return 0
	}
	return un[r] | (1<<level(r) - 1)
}

func (f *stored) pairs() []uint64 {
	if f.with == nil {
		f.with = make([]uint64, m)
		for D := range f.with {
			if f.supp>>uint(D)&1 == 1 {
				f.with[D] = f.occurring(D)
			}
		}
	}
	return f.with
}

func (f *stored) has(X uint64) bool {
	i := uint32(len(f.v) + 1)
	for i > 1 {
		if X>>f.v[i-2]&1 == 1 {
			i = f.hi[i-2]
		} else {
			i = f.lo[i-2]
		}
	}
	return i == 1
}

// number of members; the variables above the root and between two levels are free
func (f *stored) count() uint64 {
	k := len(f.v)
	c := make([]uint64, k+2)
	c[1] = 1
	level := func(x uint32) uint {
		if x < 2 {
			return uint(m)
		}
		return uint(f.v[x-2])
	}
	for i := range f.v {
		v := uint(f.v[i])
		c[i+2] = c[f.lo[i]]<<(level(f.lo[i])-v-1) + c[f.hi[i]]<<(level(f.hi[i])-v-1)
	}
	return c[k+1] << level(uint32(k+1))
}

// x and (node i of f)
func (w *Bdd) andStored(x uint32, f *stored, i uint32) uint32 {
	if x == 0 || i == 0 {
		return 0
	}
	if i == 1 {
		return x
	}
	r, ok, k, h := w.get(opStored, x, f.base+i)
	if ok {
		return r
	}
	vf := uint32(f.v[i-2])
	v := min(w.v(x), vf)
	x0, x1 := w.split(x, v)
	i0, i1 := i, i
	if vf == v {
		i0, i1 = f.lo[i-2], f.hi[i-2]
	}
	r = w.andStored(x0, f, i0)
	return w.put(k, h, w.mk(v, r, w.andStored(x1, f, i1)))
}

// rename the variables by permutation g of the bad cards (back = 0) or by its inverse (back = 1)
func (w *Bdd) rename(x uint32, g uint8, back uint32) uint32 {
	if x < 2 {
		return x
	}
	r, ok, k, h := w.get(opRename, x, uint32(g)*2+back)
	if ok {
		return r
	}
	q := permA[g]
	if back == 1 {
		q = permA[inverse[g]]
	}
	r = w.rename(w.lo(x), g, back)
	return w.put(k, h, w.ite(uint32(q[w.v(x)]), r, w.rename(w.hi(x), g, back)))
}

// the members of x inside mask, at most lim+1 of them
func (w *Bdd) members(x uint32, mask uint64, lim int, r []uint64) []uint64 {
	var rec func(x uint32, l int, X uint64)
	rec = func(x uint32, l int, X uint64) {
		if x == 0 || len(r) > lim {
			return
		}
		if l == m {
			r = append(r, X)
			return
		}
		x0, x1 := x, x
		if x > 1 && int(w.v(x)) == l {
			x0, x1 = w.lo(x), w.hi(x)
		}
		rec(x0, l+1, X)
		if mask>>uint(l)&1 == 1 {
			rec(x1, l+1, X|1<<uint(l))
		}
	}
	rec(x, 0, 0)
	return r
}

// the diagram of the sets whose part inside mask is in the list
func (w *Bdd) build(l []uint64, mask uint64, v int) uint32 {
	if len(l) == 0 {
		return 0
	}
	for v < m && mask>>uint(v)&1 == 0 {
		v++
	}
	if v == m {
		return 1
	}
	i, j := 0, len(l)
	for i < j {
		if l[i]>>uint(v)&1 == 0 {
			i++
		} else {
			j--
			l[i], l[j] = l[j], l[i]
		}
	}
	r := w.build(l[:i], mask, v+1)
	return w.mk(uint32(v), r, w.build(l[i:], mask, v+1))
}

func (w *Bdd) contains(x uint32, X uint64) bool {
	for x > 1 {
		if X>>w.v(x)&1 == 1 {
			x = w.hi(x)
		} else {
			x = w.lo(x)
		}
	}
	return x == 1
}
