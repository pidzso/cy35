# Reads Table 1, Table 2, Table 3 and Figure 1 from cy35-best-card.tex and checks them from the definitions.
# Table 1: the protocol of Section 4.3; every end is a good leaf (all deals are listed, every hand of a player and of Eve is tested),
# the printed deals are all deals, and the sets offered at each step contain all hands that can still occur. Table 3: the same.
# Table 2: the recursion given by Lemmas 3.2 to 3.4 and Theorem A. Figure 1: every cell, from Theorems A, B, C and the recursion.
# usage: python check_tables.py            PASS
#        python check_tables.py control    five copies of the source with one false entry each; each must be rejected, ends with FAIL
import re, sys
from itertools import combinations
from functools import lru_cache
sys.setrecursionlimit(100000)
DECK = frozenset(range(5))
ALL = [frozenset(x) for x in combinations(range(5), 2)]
H = lambda s: [frozenset(map(int, w)) for w in s.split()]

def leaf(sets):
    """sets: one list of hands for each player; returns (good leaf or not, set of all deals)"""
    deals = []
    def rec(i, used, cur):
        if i == len(sets): deals.append(tuple(cur)); return
        for h in sets[i]:
            if not h & used: rec(i + 1, used | h, cur + [h])
    rec(0, frozenset(), [])
    know = {}; eve = {}
    for d in deals:
        u = frozenset().union(*d); best = min(u); own = [best in h for h in d].index(True)
        for i, h in enumerate(d): know.setdefault((i, h), set()).add((best, own))
        eve.setdefault(DECK - u, set()).add(own)
    return all(len(v) == 1 for v in know.values()) and all(len(v) == len(sets) for v in eve.values()), set(deals)

def rows(tex, label):  # the lines of a table with two sets of hands and a list of deals
    t = tex[:tex.index(r'\label{%s}' % label)]; t = t[t.rindex(r'\begin{tabular}'):]
    t = re.sub(r'\\\\\s*\n\s*&\s*&', ' ', t)
    r = [re.match(r'^\$([\d\\ ]+)\$ & \$([\d\\ ]+)\$ & (.*)', l) for l in t.split('\n')]
    return [(m[1].replace('\\', ''), m[2].replace('\\', ''), m[3]) for m in r if m]
def swap(hs, x, y): return [frozenset({x: y, y: x}.get(c, c) for c in h) for h in hs]
def occurring(hs, partners): return [h for h in hs if any(not h & k for k in partners)]
def covered(hs, parts): return set(hs) <= set().union(*map(set, parts))

def table1(tex):
    sets = re.search(r'\\mathcal B_1=\\\{([\d,]+)\\\},\\qquad \\mathcal B_2=\\\{([\d,]+)\\\}', tex)
    B1, B2 = H(sets[1].replace(',', ' ')), H(sets[2].replace(',', ' ')); T = rows(tex, 'tab:base'); good = True
    for a, b, d in T:
        ok, deals = leaf([H(a), H(b)]); printed = set()
        for e, part in re.findall(r'\\ev(\d) ((?:\$\d\d\|\d\d\$(?:, )?)+)', d):
            for x, y in re.findall(r'(\d\d)\|(\d\d)', part):
                x, y = H(x)[0], H(y)[0]; printed.add((x, y)); good &= DECK - x - y == {int(e)}
        print(f'  {a} | {b}: good leaf {ok}, {len(deals)} deals, printed deals complete {printed == deals}'); good &= ok and printed == deals
    A = [H(r[0]) for r in T]; B = [H(r[1]) for r in T]  # the ends in the order of the table
    steps = {'the first step of Bob': covered([h for h in ALL if h != {3, 4}], [B1, B2]),
             'B_1 and B_2 are invariant': set(swap(B1, 2, 3)) == set(B1) and set(swap(B2, 3, 4)) == set(B2),
             'the ends after B_1': set(B[0]) == set(B1) and B[2] == B[3] and covered(B1, [B[1], B[2]]) and set(B[1]) | set(B[2]) <= set(B1) and set(A[2]) | set(A[3]) <= set(A[1]),
             'Alice after B_1': covered(occurring(ALL, B1), [A[0], A[1], swap(A[1], 2, 3)]),
             'Bob, second row': covered(occurring(B1, A[1]), [B[1], B[2]]), 'Alice, rows three and four': covered(occurring(A[1], B[2]), [A[2], A[3]]),
             'the ends after B_2': set(B[4]) | set(B[5]) <= set(B2) and A[6] == A[7] and set(A[5]) | set(A[6]) <= set(A[4]) and set(B[6]) | set(B[7]) <= set(B[5]),
             'Alice after B_2': covered(occurring(ALL, B2), [A[4], swap(A[4], 3, 4)]), 'Bob, rows five and six': covered(occurring(B2, A[4]), [B[4], B[5]]),
             'Alice, rows six and seven': covered(occurring(A[4], B[5]), [A[5], A[6]]), 'Bob, rows seven and eight': covered(occurring(B[5], A[6]), [B[6], B[7]])}
    print('  sets offered at each step contain all hands that occur:', all(steps.values()), *[k for k, v in steps.items() if not v])
    return good and len(T) == 8 and all(steps.values())

def table3(tex):
    P2 = H('0 1 2'); groups = {}; good = True; T = rows(tex, 'tab:three')
    for p1, p0, d in T:
        ok, deals = leaf([H(p0), H(p1), P2]); printed = {tuple(H(' '.join(x))) for x in re.findall(r'(\d\d)\|(\d\d)\|(\d)', d)}
        good &= ok and printed == deals; groups.setdefault(p1, []).append(H(p0))
    cover = covered(ALL, map(H, groups))
    for p1, parts in groups.items():
        cover &= covered([h for h in ALL if any(not h & k and any(not c & (h | k) for c in P2) for k in H(p1))], parts)
    print(f'  {len(T)} rows, good leaves with complete lists of deals: {good}; sets offered at each step contain all hands that occur: {cover}')
    return good and cover and [len(v) for v in groups.values()] == [3, 3, 3, 3]

@lru_cache(None)
def solv(a, b, eps, key):  # the state <a,b,eps;key> is solved by the rules, with Theorem A as a further starting point
    if a < 1 or b < 1: return False
    if eps == 0 or key >= eps + 1: return True
    if a >= eps + 1 and b >= eps + 1: return True
    if key >= 2 and solv(a, b, eps - (key - 1), 1): return True
    for x, y, exchanged in ((a, b, False), (b, a, True)):
        if y >= 2:
            for mu in range(2, x - eps + 1):
                no = (x - mu + 1, y, eps - 1, min(key, eps)); yes = (x - mu + 1, y - 1, eps, min(key * mu, eps + 1))
                if exchanged: no = (no[1], no[0]) + no[2:]; yes = (yes[1], yes[0]) + yes[2:]
                if solv(*no) and solv(*yes): return True
    return False

def table2(tex):
    t = tex[:tex.index(r'\label{tab:least}')]; t = t[t.rindex(r'\begin{tabular}'):]; printed = {}
    for l in t.split('\n'):
        m = re.match(r'^(\d) & (.*?)(\\\\)?$', l.strip())
        if m: printed.update({(int(m[1]), i + 2): int(v) for i, v in enumerate(m[2].split('&'))})
    least = {(e, b): next(a for a in range(1, 60) if solv(a, b, e, 1)) for e in range(2, 9) for b in range(2, e + 2)}
    larger = all(solv(a, b, e, 1) for (e, b), v in least.items() for a in range(v, 45)); quad = all(least[e, 2] == e * (e + 1) // 2 + 2 for e in range(2, 9))
    print(f'  {len(printed)} entries, equal to the computed ones: {printed == least}; larger a (up to 44) solved too: {larger}; b = 2 gives e(e+1)/2+2: {quad}')
    return printed == least and larger and quad

def theorem_ab(a, b, e):
    r = a >= e + 1 and b >= e + 1
    for x, y in ((a, b), (b, a)):
        r |= y >= 2 and x >= e * (e + 1) // 2 + 2
        r |= any(mu**t >= e + 1 and y >= t + 1 and x >= (mu - 1) * (e + t - 1) + 2 for mu in range(2, e + 3) for t in range(1, 8))
    return r

def figure1(tex):
    f1, f2 = re.findall(r'\\foreach \\b/\\s(?:/\\t)? in \{(.*?)\}\{', tex)[:2]
    light = {(a, int(b)) for b, s in (x.split('/') for x in f1.split(',')) for a in range(int(s), 19)}
    mid = {(a, int(b)) for b, s, u in (x.split('/') for x in f2.split(',')) for a in range(int(s), int(u) + 1)}
    dark = r'\fill[black!85] (0,0) rectangle (18,1); \fill[black!85] (0,0) rectangle (1,18); \fill[black!85] (1,1) rectangle (2,2); \fill[black!85] (2,1) rectangle (3,2); \fill[black!85] (1,2) rectangle (2,3);' in tex
    cells = [(a, b) for a in range(1, 19) for b in range(1, 19)]; unsolvable = {p for p in cells if 1 in p or p in ((2, 2), (3, 2), (2, 3))}
    L = {p for p in cells if theorem_ab(*p, 5)}; M = {p for p in cells if solv(*p, 5, 1)} - L
    print(f'  Theorems A and B: {light == L}; Table 2: {mid == M}; Theorem C: {dark and not unsolvable & (L | M)}; open cells {324 - len(L | M | unsolvable)}')
    print(f'  (9,4,5) by Theorem B: {theorem_ab(9, 4, 5)}; (8,4,5) by Theorems A, B: {theorem_ab(8, 4, 5)}, by the rules: {solv(8, 4, 5, 1)}')
    return light == L and mid == M and dark and not unsolvable & (L | M) and theorem_ab(9, 4, 5) and solv(8, 4, 5, 1)

def check(tex):
    ok = True
    for name, f in (('Table 1', table1), ('Table 3', table3), ('Table 2', table2), ('Figure 1', figure1)):
        print(name); r = f(tex); print(name, 'correct' if r else 'NOT CORRECT'); ok &= r
    return ok

tex = open('cy35-best-card.tex', encoding='utf-8').read()
if sys.argv[1:] == ['control']:
    accepted = 0
    for what, old, new in (('Table 1, first row: the hand 14 added to the set of Alice', r'$01\ 02\ 03\ 04\ 12\ 13\ 23$ & $01', r'$01\ 02\ 03\ 04\ 12\ 13\ 14\ 23$ & $01'),
                           ('Table 1, last row: the hand 14 removed from the set of Bob', r'$04\ 13\ 23\ 34$ & $03\ 14\ 24$', r'$04\ 13\ 23\ 34$ & $03\ 24$'),
                           ('Table 3, second row: the hand 14 removed from the set of P_0', r'$03\ 04\ 12\ 14\ 23\ 34$ & $03|24|1$', r'$03\ 04\ 12\ 23\ 34$ & $03|24|1$'),
                           ('Table 2: 7 instead of 8 for e = 5, b = 4', '5 & 17 & 10 & 8 & 8 & 6', '5 & 17 & 10 & 7 & 8 & 6'),
                           ('Figure 1: the cell (7,4) grey', ',4/8/8,', ',4/7/8,')):
        assert tex.count(old) == 1
        print('=== changed copy:', what); accepted += check(tex.replace(old, new))
    print('changed copies accepted:', accepted, 'of 5'); print('FAIL' if accepted < 5 else 'PASS'); sys.exit(1 if accepted < 5 else 0)
ok = check(tex); print('PASS' if ok else 'FAIL'); sys.exit(0 if ok else 1)
