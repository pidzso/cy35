# Can the type (a,b,e) be solved with two announcements? The formulation of Section 9 of the paper, decided by a SAT solver:
# for a hand h of the first speaker there must be a set X of his hands with h in X such that for every hand of the second speaker
# there is a set Y that contains it with (X,Y) a good leaf (with silent stops the second speaker may stop instead).
# One problem for each class of h under the permutations of the bad cards, one variable for each hand in X and in each set Y.
# usage: python two_announcements.py a b e impossible|possible     PASS if this holds for both orders and both kinds of stops
import sys, itertools
from pysat.solvers import Cadical153
a, b, e = map(int, sys.argv[1:4]); claim = sys.argv[4]; n = a + b + e; deck = frozenset(range(n))

def value(E):  # the best card that Eve does not hold
    v = 0
    while v in E: v += 1
    return v

def possible(first, silent):
    p, q = (a, b) if first == 'Alice' else (b, a)
    HP = [frozenset(h) for h in itertools.combinations(range(n), p)]
    HQ = [frozenset(h) for h in itertools.combinations(range(n), q)]
    np, nq = len(HP), len(HQ)
    st = {}  # deal -> (best card, the first speaker owns it)
    for i, x in enumerate(HP):
        for j, y in enumerate(HQ):
            if not x & y:
                v = value(deck - x - y); st[i, j] = (v, v in x)
    pp = [[j for j in range(nq) if (i, j) in st] for i in range(np)]
    pq = [[i for i in range(np) if (i, j) in st] for j in range(nq)]
    byE = {}; flips = {}  # flips: the deals with the same hand of Eve and the other owner
    for (i, j), s in st.items(): byE.setdefault(deck - HP[i] - HQ[j], []).append((i, j, s[1]))
    for lst in byE.values():
        for i, j, o in lst: flips[i, j] = [(i2, j2) for i2, j2, o2 in lst if o2 != o]
    free = [len({st[i, j] for j in pp[i]}) == 1 for i in range(np)]  # the first speaker is informed before any announcement
    # the first speaker cannot stop at the beginning: no deal has both players informed
    assert not any(free[i] and any(len({st[k, j] for k in pq[j]}) == 1 for j in pp[i]) for i in range(np))
    res = []; reps = {}
    for i, h in enumerate(HP): reps.setdefault(frozenset(x for x in h if x <= e), i)
    for g, i0 in sorted(reps.items(), key=lambda t: sorted(t[0])):
        cnt = np; X = list(range(1, np + 1)); cl = [[X[i0]]]
        for j0 in range(nq):
            Y = list(range(cnt + 1, cnt + nq + 1)); cnt += nq
            aux = {}  # aux[d]: both hands of the deal d are in X and Y
            for d in st: cnt += 1; aux[d] = cnt; cl += [[-cnt, X[d[0]]], [-cnt, Y[d[1]]]]
            for d, f in flips.items(): cl.append([-X[d[0]], -Y[d[1]]] + [aux[x] for x in f])  # secure
            for i in range(np):  # informed
                for j, k in itertools.combinations(pp[i], 2):
                    if st[i, j] != st[i, k]: cl.append([-X[i], -Y[j], -Y[k]])
            for j in range(nq):
                for i, k in itertools.combinations(pq[j], 2):
                    if st[i, j] != st[k, j]: cl.append([-Y[j], -X[i], -X[k]])
            if silent:  # s: the hand j0 of the second speaker stops
                cnt += 1; s = cnt; cl.append([Y[j0], s])
                for i in pq[j0]:
                    if not free[i]: cl.append([-s, -X[i]])
                for i, k in itertools.combinations(pq[j0], 2):
                    if st[i, j0] != st[k, j0]: cl.append([-s, -X[i], -X[k]])
                for (i, j), f in flips.items(): cl.append([-s, -X[i]] + [X[x[0]] for x in f])
            else: cl.append([Y[j0]])
        with Cadical153(bootstrap_with=cl) as S: ok = S.solve()
        res.append(ok); print('   first hand', *sorted(HP[i0]), 'set X exists' if ok else 'no set X', flush=True)
    print((a, b, e), first, 'first,', 'silent' if silent else 'public', 'stops: two announcements', 'possible' if all(res) else 'impossible', flush=True)
    return all(res)

found = [possible(first, silent) for first in ('Alice', 'Bob') for silent in (False, True)]
ok = all(found) if claim == 'possible' else not any(found)
print('PASS' if ok else 'FAIL'); sys.exit(0 if ok else 1)
