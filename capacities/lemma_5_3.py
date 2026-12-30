# Lemma 5.3: the values of D(t) = t - f_a(t) - f_b(t) for a >= b >= 1, a + b <= 15 and all t.
# f_c(t) is computed twice: by counting in the colexicographic list, and by Lemma 5.1 with the formula for the least
# shadow. Integers only.
# usage: python lemma_5_3.py [control]      control: the statement without its exceptions; must fail
import sys
from itertools import combinations
from math import comb

TOP = 15
control = sys.argv[1:] == ['control']


def by_list(c, r):
    """f_c(0), ..., f_c(C(r,c)): the number of sets without 1 among the first t c-sets"""
    f = [0]
    for T in sorted(combinations(range(1, r + 1), c), key=lambda T: T[::-1]):
        f.append(f[-1] + (1 not in T))
    return f


def least_shadow(c, e):
    """Kruskal-Katona: e = C(n_c,c) + C(n_(c-1),c-1) + ... gives the shadow C(n_c,c-1) + C(n_(c-1),c-2) + ..."""
    m = 0
    while e > 0:
        n = c
        while comb(n + 1, c) <= e:
            n += 1
        e -= comb(n, c)
        m += comb(n, c - 1)
        c -= 1
    return m


def by_shadow(c, top):
    """the largest e with e + least_shadow(c, e) <= t, for t = 0, ..., top"""
    f, e = [], 0
    for t in range(top + 1):
        while e + 1 + least_shadow(c, e + 1) <= t:
            e += 1
        f.append(e)
    return f


def stated(a, b, t):
    """Lemma 5.3: the exact value of D(t), or None if the lemma says D(t) >= b"""
    C = comb(a + b, a)
    if t <= b:
        return t
    if t >= C - b:
        return C - t    # D(C - t) = D(t)
    if not control:
        if a == b >= 2 and t in (b + 1, C - b - 1):
            return b - 1
        if a == b == 3 and t == 10:
            return 2
    return None


checked = wrong = 0
same = True
for s in range(2, TOP + 1):
    for b in range(1, s // 2 + 1):
        a = s - b
        C = comb(s, a)
        fa, fb = by_list(a, s), by_list(b, s)
        same = same and fa == by_shadow(a, C) and fb == by_shadow(b, C)
        D = [t - fa[t] - fb[t] for t in range(C + 1)]
        low = [(t, D[t]) for t in range(b + 1, C - b) if D[t] < b]
        if low:
            print(f'a = {a}, b = {b}: D(t) < b between b and C - b only for (t, D(t)) =', *low)
        for t in range(C + 1):
            v = stated(a, b, t)
            checked += 1
            wrong += (D[t] < b) if v is None else (D[t] != v)
print('the two computations of f_c agree:', same)
print(f'values D(t) checked: {checked}, against the statement{" without its exceptions" if control else ""}: {wrong}')
ok = same and wrong == 0
print('PASS' if ok else 'FAIL')
sys.exit(0 if ok else 1)
