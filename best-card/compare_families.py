# Compares the families N(Y) of Section 9 (after Lemma 9.1), "new(Y)" in the output, that closure_sets_a and
# closure_sets_b have written to their checkpoint files, class by class. The lines that the two programs print
# compare only the sets M(Y) of hands that occur and the numbers of classes with N(Y) not empty.
#
#   python compare_families.py a b e FILE-A FILE-B
#
# FILE-A is a checkpoint file of closure_sets_a, FILE-B one of closure_sets_b, for the type (a,b,e).
#
# Both programs keep a family as a reduced ordered decision diagram with the same variables (hand number i of Alice,
# smaller numbers first) and the same class representatives, so equal families have equal diagrams. For each family
# the program computes the number of members (over all hands of Alice) and a 64-bit value of the shape of the
# diagram, and compares both. It also compares, as far as the files hold them, M(Y) for every class, and S(Y) for the
# classes of the last sizes that closure_sets_a still keeps. The check sums of both files are verified. Nothing is
# taken from the code of the two programs but the file formats (closure_sets_a/checkpoint.go, closure_sets_b/file.go).
# The files are only read.
import sys, struct, hashlib, itertools, mmap
import numpy as np

a, b, e = map(int, sys.argv[1:4])
file_a, file_b = sys.argv[4], sys.argv[5]
N = a + b + e


def subsets(k):
    return sorted(sum(1 << c for c in cs) for cs in itertools.combinations(range(N), k))


bob = subsets(b)
n = len(bob)
m = len(subsets(b + e))

# class representatives: the least mask under the permutations of the cards e+1, ...
Yv = np.arange(1 << n, dtype=np.uint32)
rep = Yv.copy()
for p in itertools.permutations(range(e + 1, N)):
    image = list(range(e + 1)) + list(p)
    q = [bob.index(sum(1 << image[c] for c in range(N) if B >> c & 1)) for B in bob]
    z = np.zeros(1 << n, dtype=np.uint32)
    for j in range(n):
        z |= (Yv >> np.uint32(j) & np.uint32(1)) << np.uint32(q[j])
    np.minimum(rep, z, out=rep)
reps = np.nonzero(rep == Yv)[0][1:]
size_of = np.array([bin(int(y)).count("1") for y in reps])
reps_by_size = [[int(y) for y in reps[size_of == k]] for k in range(n + 1)]
del rep, Yv

C1, C2, C3, C5 = (np.uint64(x) for x in (0x9E3779B97F4A7C15, 0xC2B2AE3D27D4EB4F, 0x165667B19E3779F9,
                                          0xFF51AFD7ED558CCD))


def evaluate(v, lo, hi):
    """v, lo, hi indexed by node number (0 and 1 are the ends): numbers of members below each node and shape values"""
    k = len(v)
    cnt = np.zeros(k, dtype=np.uint64)
    hsh = np.zeros(k, dtype=np.uint64)
    lev = v.astype(np.int8)
    lev[0] = lev[1] = m
    cnt[1] = 1
    hsh[0], hsh[1] = 0x1234567, 0x89ABCDEF
    order = (np.argsort(lev[2:], kind="stable") + 2).astype(np.uint32)
    levels = lev[order]
    cuts = np.flatnonzero(np.diff(levels)) + 1
    for idx in reversed(np.split(order, cuts)):
        L = int(lev[idx[0]])
        l, h = lo[idx], hi[idx]
        assert (lev[l] > L).all() and (lev[h] > L).all() and (l != h).all(), "not a reduced ordered diagram"
        cnt[idx] = (cnt[l] << (lev[l] - L - 1).astype(np.uint64)) + (cnt[h] << (lev[h] - L - 1).astype(np.uint64))
        x = (hsh[l] * C1) ^ (hsh[h] * C2 + C3) ^ np.uint64((L + 1) * 0xD6E8FEB86659FD93 & 0xFFFFFFFFFFFFFFFF)
        x ^= x >> np.uint64(29)
        x *= C5
        x ^= x >> np.uint64(32)
        hsh[idx] = x
    return cnt, hsh, lev


def value(cnt, hsh, lev, root):  # (number of members over all hands, shape)
    return (int(cnt[root]) << int(lev[root]), int(hsh[root]))


# ------------------------------------------------------------------ file of closure_sets_a
fa = open(file_a, "rb")
ma = mmap.mmap(fa.fileno(), 0, access=mmap.ACCESS_READ)
h = hashlib.sha256()
for off in range(0, len(ma) - 32, 1 << 24):
    h.update(ma[off:min(off + (1 << 24), len(ma) - 32)])
assert h.digest() == ma[len(ma) - 32:], "check sum of the file of closure_sets_a is wrong"
pos = 0


def words(k):
    global pos
    r = struct.unpack_from("<%dI" % k, ma, pos)
    pos += 4 * k
    return r


fmt_word, ta, tb, te, size_a, item_a = words(6)
assert fmt_word == 0x31415343 and (ta, tb, te) == (a, b, e), "not a file of closure_sets_a for this type"
live_a, new_count_a, all_count_a = {}, {}, {}
for k in range(n + 1):
    new_count_a[k], all_count_a[k], _ = words(3)
    done = len(reps_by_size[k]) if k < size_a else item_a if k == size_a else 0
    w = words(2 * done)
    for i in range(done):
        live_a[reps_by_size[k][i]] = w[2 * i] | w[2 * i + 1] << 32
n_new, n_prev, n_cur, count = words(4)
tab = np.frombuffer(ma, dtype="<u4", count=3 * count, offset=pos).reshape(count, 3)
pos += 12 * count
v = np.concatenate([np.zeros(2, dtype=np.uint8), tab[:, 0].astype(np.uint8)])
lo = np.concatenate([np.zeros(2, dtype=np.uint32), tab[:, 1]])
hi = np.concatenate([np.zeros(2, dtype=np.uint32), tab[:, 2]])
cnt, hsh, lev = evaluate(v, lo, hi)
fam = words(2 * (n_new + n_prev + n_cur))
assert pos == len(ma) - 32
new_a = {fam[2 * i]: value(cnt, hsh, lev, fam[2 * i + 1]) for i in range(n_new)}
s_a = {fam[2 * i]: value(cnt, hsh, lev, fam[2 * i + 1]) for i in range(n_new, n_new + n_prev + n_cur)}
print("file of closure_sets_a: check sum right; sizes finished: %d, then %d classes of size %d; %d nodes; new(Y) for %d "
      "classes; S(Y) kept for %d classes" % (size_a - 1, item_a, size_a, count, n_new, len(s_a)))
del v, lo, hi, cnt, hsh, lev

# ------------------------------------------------------------------ file of closure_sets_b
fb = open(file_b, "rb")
mb = mmap.mmap(fb.fileno(), 0, access=mmap.ACCESS_READ)
end = mb.find(b"\n") + 1
head = mb[:end]
assert head == b"closure_sets_b records 1, type (%d,%d,%d)\n" % (a, b, e), "not a file of closure_sets_b for this type"
seal = hashlib.sha256(head).digest()[:8]
pos = end
order_b = [y for l in reps_by_size for y in l]
new_b, s_b, live_b, all_b = {}, {}, {}, {}
records = 0
while pos < len(mb):
    Y, allf, live, n0, n1 = struct.unpack_from("<IIQII", mb, pos)
    stop = pos + 24 + 9 * (n0 + n1)
    assert stop + 8 <= len(mb), "the file of closure_sets_b ends inside record %d" % (records + 1)
    seal = hashlib.sha256(seal + mb[pos:stop]).digest()[:8]
    assert seal == mb[stop:stop + 8], "wrong seal of record %d" % (records + 1)
    assert Y == order_b[records], "record %d is not for the next class" % (records + 1)
    off = pos + 24
    for which, k in ((new_b, n0), (s_b, n1)):
        if k:
            fv = np.concatenate([np.zeros(2, dtype=np.uint32), np.frombuffer(mb, dtype=np.uint8, count=k, offset=off)])
            fl = np.concatenate([np.zeros(2, dtype=np.uint32), np.frombuffer(mb, dtype="<u4", count=k, offset=off + k)])
            fh = np.concatenate([np.zeros(2, dtype=np.uint32), np.frombuffer(mb, dtype="<u4", count=k, offset=off + 5 * k)])
            which[Y] = value(*evaluate(fv, fl, fh), k + 1)
            off += 9 * k
    live_b[Y], all_b[Y] = live, allf
    pos = stop + 8
    records += 1
print("file of closure_sets_b: all seals right; %d records; new(Y) for %d classes" % (records, len(new_b)))

# ------------------------------------------------------------------ comparison
common = [y for y in order_b[:records] if y in live_a]
print("classes in both files: %d (of %d classes of the type)" % (len(common), len(order_b)))
bad = 0
for k in range(1, n + 1):
    ys = [y for y in common if bin(y).count("1") == k]
    if not ys:
        continue
    na = sum(1 for y in ys if y in new_a)
    nb = sum(1 for y in ys if y in new_b)
    same = sum(1 for y in ys if new_a.get(y) == new_b.get(y))
    members = sum(new_b[y][0] for y in ys if y in new_b)
    lives = sum(1 for y in ys if live_a[y] == live_b[y])
    ss = [y for y in ys if y in s_a]
    s_same = 0
    for y in ss:
        if y in s_b:
            s_same += s_a[y] == s_b[y]
        else:  # closure_sets_b does not store S(Y) if it consists of the sets without a deal: compare the number
            idle = sum(1 for D in subsets(b + e) if not any(B & ~D == 0 for j, B in enumerate(bob) if y >> j & 1))
            s_same += s_a[y][0] == 1 << idle
    bad += len(ys) - same + len(ys) - lives + len(ss) - s_same
    print("size %d: classes %d; new(Y) not empty: a %d, b %d; new(Y) equal (members and shape): %d of %d; members of "
          "new(Y) in all: %d; M(Y) equal: %d of %d%s" % (k, len(ys), na, nb, same, len(ys), members, lives, len(ys),
                                                       "; S(Y) equal: %d of %d kept by a" % (s_same, len(ss)) if ss else ""))
extra = [y for y in new_a if y not in live_b]
print("classes with new(Y) only in the file of a (b has not reached them): %d" % len(extra))
print("differences:", bad)
print("PASS" if bad == 0 and common else "FAIL")
