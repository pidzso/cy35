package main

import (
	"bufio"
	"bytes"
	"crypto/sha256"
	"encoding/binary"
	"fmt"
	"io"
	"math/bits"
	"os"
	"slices"
)

// Checkpoint file: a copy of all kept families and results. All numbers have 4 bytes, low byte first: a word for the
// format, a, b, e, the size of Y and the number of orbits of this size that are done; for each size the counts New
// and All, the set Done, and the sets M(Y), 8 bytes each; the numbers of families in newSets, previous and current, the number of nodes; the nodes;
// the families, each as its set Y and the number of its node; the SHA-256 value of everything before. The nodes in use
// are numbered 2, 3, ... in the order of the table, so reading them back gives a table without gaps.
//
// The copy is written to a second file, name with .tmp, which then takes the place of the first in one step. So a run
// that is killed while it writes leaves the last complete copy. A file of another type or with any damage is refused.

const format = 0x31415343

func refuse(file, why string) {
	fmt.Printf("%s: %s\n", file, why)
	fmt.Println("REFUSED, nothing was computed")
	os.Exit(4)
}

func try(err error) {
	if err != nil {
		fmt.Println("the checkpoint file cannot be written:", err)
		fmt.Println("NOT FINISHED")
		os.Exit(4)
	}
}

func save(file string, size, item int, sizes []summary) {
	if file == "" {
		return
	}
	markKept()
	before := make([]uint32, len(marks)) // number of marked nodes in the words before
	count := uint32(0)
	for i, m := range marks {
		before[i] = count
		count += uint32(bits.OnesCount64(m))
	}
	number := func(i uint32) uint32 {
		if i < 2 {
			return i
		}
		return 2 + before[i>>6] + uint32(bits.OnesCount64(marks[i>>6]&(1<<(i&63)-1)))
	}

	f, err := os.Create(file + ".tmp")
	try(err)
	sum := sha256.New()
	w := bufio.NewWriterSize(io.MultiWriter(f, sum), 1<<20)
	var word [4]byte
	put := func(l ...uint32) {
		for _, x := range l {
			binary.LittleEndian.PutUint32(word[:], x)
			w.Write(word[:])
		}
	}
	put(format, uint32(a), uint32(b), uint32(e), uint32(size), uint32(item))
	for _, s := range sizes {
		put(s.New, s.All, s.Done)
		for _, m := range s.Live {
			put(uint32(m), uint32(m>>32))
		}
	}
	put(uint32(len(newSets)), uint32(len(previous)), uint32(len(current)), count)
	for i, m := range marks {
		for ; m != 0; m &= m - 1 {
			p := nodes[i<<6+bits.TrailingZeros64(m)]
			put(p.v, number(p.lo), number(p.hi))
		}
	}
	for _, l := range []map[uint32]uint32{newSets, previous, current} {
		keys := make([]uint32, 0, len(l))
		for Y := range l {
			keys = append(keys, Y)
		}
		slices.Sort(keys)
		for _, Y := range keys {
			put(Y, number(l[Y]))
		}
	}
	try(w.Flush())
	_, err = f.Write(sum.Sum(nil))
	try(err)
	try(f.Sync())
	try(f.Close())
	try(os.Rename(file+".tmp", file))
}

func load(file string, sizes []summary) (size, item int) {
	f, err := os.Open(file)
	if os.IsNotExist(err) {
		return 1, 0
	}
	if err != nil {
		refuse(file, err.Error())
	}
	defer f.Close()

	// first the check sum, so that nothing is taken from a damaged file
	info, err := f.Stat()
	if err != nil || info.Size() < sha256.Size {
		refuse(file, "the file is not complete")
	}
	sum := sha256.New()
	in := bufio.NewReaderSize(f, 1<<20)
	want := make([]byte, sha256.Size)
	if _, err := io.CopyN(sum, in, info.Size()-sha256.Size); err != nil {
		refuse(file, err.Error())
	}
	if _, err := io.ReadFull(in, want); err != nil || !bytes.Equal(want, sum.Sum(nil)) {
		refuse(file, "the file is damaged, its check sum is wrong")
	}
	if _, err := f.Seek(0, io.SeekStart); err != nil {
		refuse(file, err.Error())
	}
	in.Reset(f)

	buffer := make([]byte, 4)
	word := func() uint32 {
		if _, err := io.ReadFull(in, buffer); err != nil {
			refuse(file, "the file is not complete")
		}
		return binary.LittleEndian.Uint32(buffer)
	}
	if word() != format {
		refuse(file, "this is not a checkpoint file of this program")
	}
	if x, y, z := word(), word(), word(); x != uint32(a) || y != uint32(b) || z != uint32(e) {
		refuse(file, fmt.Sprintf("the file belongs to the type (%d,%d,%d)", x, y, z))
	}
	size, item = int(word()), int(word())
	for k := range sizes {
		done := 0
		if k < size {
			done = len(reps[k])
		} else if k == size {
			done = item
		}
		sizes[k] = summary{New: word(), All: word(), Done: word()}
		for range done {
			sizes[k].Live = append(sizes[k].Live, uint64(word())|uint64(word())<<32)
		}
	}
	n := [3]uint32{word(), word(), word()}
	count := word()
	if int(count)+2 > len(nodes)/2 {
		fmt.Println("the families of the checkpoint file fill more than half of the table of nodes")
		tableFull()
	}
	for i := uint32(2); i < count+2; i++ {
		p := Node{v: word(), lo: word(), hi: word()}
		h := hash(p.v, p.lo, p.hi) & uint32(len(heads)-1)
		p.next = heads[h]
		nodes[i], heads[h] = p, i
	}
	top, used = count+2, count+2
	for k, l := range []map[uint32]uint32{newSets, previous, current} {
		for range n[k] {
			if Y, f := word(), word(); k == 0 {
				remember(Y, f)
			} else {
				l[Y] = f
			}
		}
	}
	return size, item
}
