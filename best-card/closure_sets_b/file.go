package main

import (
	"bufio"
	"crypto/sha256"
	"encoding/binary"
	"fmt"
	"io"
	"os"
	"time"
)

// Checkpoint file: a head with the type and one record for each finished set Y, in the order in which the sets are
// treated; records are only added at the end. A record holds Y, whether all hands of Alice are solvable, M(Y), the
// families new(Y) and S(Y), and a seal, 8 bytes of a SHA-256 value of this record together with the seal before it. So
// a record is good only if it and everything before it is unchanged.
//
// The results of a run come from the records as long as there are any, and are computed from then on. If the program
// is killed while it writes, the last record is torn. The file is cut before the first record that is not complete or
// has a wrong seal, and what was cut is computed again. A file with another head, or with a good record for a set that
// is not the next one, is refused.

type result struct {
	fresh *stored // new(Y), nil if it is empty
	s     *stored // S(Y), nil if it consists of the sets without a deal over Y
	live  uint64  // M(Y)
	all   bool    // the set of all hands of Alice is in S(Y)
}

type recordFile struct {
	name    string
	f       *os.File
	in      *bufio.Reader // nil when all records are read
	out     *bufio.Writer
	seal    [8]byte
	good    int64 // length of the part of the file that is read and right
	length  int64
	records int
	flushed time.Time
}

func stopFile(name string, why any) {
	fmt.Printf("%s: %v\n", name, why)
	fmt.Println("REFUSED, the checkpoint file cannot be used")
	os.Exit(4)
}

func openRecords(name string) *recordFile {
	r := &recordFile{name: name}
	var err error
	if r.f, err = os.OpenFile(name, os.O_RDWR|os.O_CREATE, 0o644); err != nil {
		stopFile(name, err)
	}
	head := []byte(fmt.Sprintf("closure_sets_b records 1, type (%d,%d,%d)\n", ca, cb, ce))
	if r.length, err = r.f.Seek(0, io.SeekEnd); err != nil {
		stopFile(name, err)
	}
	if r.length == 0 {
		if _, err = r.f.Write(head); err != nil {
			stopFile(name, err)
		}
		r.length = int64(len(head))
	}
	r.f.Seek(0, io.SeekStart)
	r.in = bufio.NewReaderSize(r.f, 1<<20)
	found := make([]byte, len(head))
	if _, err = io.ReadFull(r.in, found); err != nil || string(found) != string(head) {
		stopFile(name, fmt.Sprintf("this is not a checkpoint file of this program for the type (%d,%d,%d)", ca, cb, ce))
	}
	r.good = int64(len(head))
	h := sha256.Sum256(head)
	copy(r.seal[:], h[:])
	return r
}

const recordHead = 24 // Y, all, M(Y), numbers of nodes of new(Y) and S(Y)

func sealed(before [8]byte, text []byte) (s [8]byte) {
	h := sha256.New()
	h.Write(before[:])
	h.Write(text)
	copy(s[:], h.Sum(nil))
	return s
}

// next reads the record for y; false if there is none
func (r *recordFile) next(y uint32) (result, bool) {
	if r == nil || r.in == nil {
		return result{}, false
	}
	if r.good == r.length {
		r.append()
		return result{}, false
	}
	text := make([]byte, recordHead)
	_, err := io.ReadFull(r.in, text)
	var nodes [2]int64
	if err == nil {
		nodes[0], nodes[1] = int64(binary.LittleEndian.Uint32(text[16:])), int64(binary.LittleEndian.Uint32(text[20:]))
		if rest := 9 * (nodes[0] + nodes[1]); r.good+recordHead+rest+8 > r.length {
			err = io.ErrUnexpectedEOF
		} else {
			text = append(text, make([]byte, rest+8)...)
			_, err = io.ReadFull(r.in, text[recordHead:])
		}
	}
	if err == nil {
		body := text[:len(text)-8]
		if s := sealed(r.seal, body); string(s[:]) == string(text[len(body):]) {
			r.seal = s
		} else {
			err = io.ErrUnexpectedEOF
		}
	}
	if err != nil {
		fmt.Printf("%s: record %d is torn or damaged; the file is cut there and the rest is computed again\n", r.name, r.records+1)
		if err := r.f.Truncate(r.good); err != nil {
			stopFile(r.name, err)
		}
		r.append()
		return result{}, false
	}
	if binary.LittleEndian.Uint32(text) != y {
		stopFile(r.name, "the records are not those of this program")
	}
	r.good += int64(len(text))
	r.records++
	x := result{all: text[4] == 1, live: binary.LittleEndian.Uint64(text[8:])}
	rest := text[recordHead:]
	for i, k := range nodes {
		if k == 0 {
			continue
		}
		f := &stored{v: make([]uint8, k), lo: make([]uint32, k), hi: make([]uint32, k)}
		copy(f.v, rest)
		for j := range k {
			f.lo[j] = binary.LittleEndian.Uint32(rest[k+4*j:])
			f.hi[j] = binary.LittleEndian.Uint32(rest[5*k+4*j:])
		}
		rest = rest[9*k:]
		if i == 0 {
			x.fresh = f
		} else {
			x.s = f
		}
	}
	return x, true
}

// append ends the reading; new records go to the end of the part that was read
func (r *recordFile) append() {
	r.in = nil
	if _, err := r.f.Seek(r.good, io.SeekStart); err != nil {
		stopFile(r.name, err)
	}
	r.out = bufio.NewWriterSize(r.f, 1<<20)
	r.flushed = time.Now()
}

func (r *recordFile) add(y uint32, x result) {
	if r == nil {
		return
	}
	text := binary.LittleEndian.AppendUint32(nil, y)
	text = binary.LittleEndian.AppendUint32(text, uint32(btoi(x.all)))
	text = binary.LittleEndian.AppendUint64(text, x.live)
	families := []*stored{x.fresh, x.s}
	for i, f := range families {
		if f == nil {
			families[i] = &stored{}
		}
		text = binary.LittleEndian.AppendUint32(text, uint32(len(families[i].v)))
	}
	for _, f := range families {
		text = append(text, f.v...)
		for _, l := range [][]uint32{f.lo, f.hi} {
			for _, c := range l {
				text = binary.LittleEndian.AppendUint32(text, c)
			}
		}
	}
	r.seal = sealed(r.seal, text)
	r.out.Write(text)
	_, err := r.out.Write(r.seal[:])
	if err == nil && time.Since(r.flushed).Seconds() > 5 {
		err = r.out.Flush()
		r.flushed = time.Now()
	}
	if err != nil {
		stopFile(r.name, err)
	}
}

func (r *recordFile) close() {
	if r == nil {
		return
	}
	if r.out != nil {
		if err := r.out.Flush(); err != nil {
			stopFile(r.name, err)
		}
	}
	if err := r.f.Close(); err != nil {
		stopFile(r.name, err)
	}
}

// end is called when all sets are done
func (r *recordFile) end() {
	if r != nil && r.in != nil && r.good != r.length {
		stopFile(r.name, "there is something behind the last record")
	}
	r.close()
}
