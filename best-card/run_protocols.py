# Runs the two-player protocols of Theorems A and B from the definitions.
# A protocol is a tree of nodes (who, say, nxt): say(hand) lists the statements open to a hand, from the hand and the public run only;
# nxt(statement) is the next node, None is the end. So the deals that fit a run are the disjoint pairs of X x Y, X and Y the hands that
# can have made their statements. Checked: every hand that occurs can say something; at every end all deals are listed, every hand of
# a player knows the best card and its owner, and for every hand of Eve both owners occur. All answers are followed. Of the questions,
# which differ only by a permutation of cards that are not live, all or only the first few are followed, as the output says.
# Consecutive statements of one player are one announcement; the largest number over all runs is compared with the bound of the theorem.
# usage: python run_protocols.py theorem-a | theorem-b | table2 | control
import sys, itertools, functools
from collections import defaultdict
sys.setrecursionlimit(100000)

def cards(m):
    r = []; i = 0
    while m:
        if m & 1: r.append(i)
        m >>= 1; i += 1
    return r
def mask(c):
    m = 0
    for x in c: m |= 1 << x
    return m
def low(m): return (m & -m).bit_length() - 1

class Bad(Exception): pass

class Run:
    def __init__(s, a, b, e, few=None):
        s.n = a + b + e; s.full = (1 << s.n) - 1; s.few = few
        s.X = [mask(c) for c in itertools.combinations(range(s.n), a)]
        s.Y = [mask(c) for c in itertools.combinations(range(s.n), b)]
        s.ends = 0; s.most = 0; s.deals = 0
    def leaf(s, X, Y, hist, count):
        s.ends += 1; s.most = max(s.most, count)
        ka = {}; kb = {}; ow = defaultdict(set)
        for A in X:
            for B in Y:
                if A & B: continue
                s.deals += 1
                u = A | B; v = low(u); o = B >> v & 1
                if ka.setdefault(A, (v, o)) != (v, o): raise Bad(('Alice is not informed, her hand', cards(A), 'run', hist))
                if kb.setdefault(B, (v, o)) != (v, o): raise Bad(('Bob is not informed, his hand', cards(B), 'run', hist))
                ow[s.full ^ u].add(o)
        for E, w in ow.items():
            if len(w) < 2: raise Bad(('Eve knows the owner, her hand', cards(E), 'run', hist))
    def go(s, node, X=None, Y=None, hist=(), last=None, count=0):
        if X is None: X, Y = s.X, s.Y
        if node is None: return s.leaf(X, Y, hist, count)
        who, say, nxt = node
        P, O = (X, Y) if who == 0 else (Y, X)
        by = defaultdict(list)
        for h in P:
            ms = say(h)
            if not ms and any(not (h & g) for g in O): raise Bad(('no statement for the hand', cards(h), 'run', hist))
            for m in ms: by[m].append(h)
        ks = sorted(by, key=repr)
        if s.few:  # keep the first few questions (tuples of cards) and first few cards d at the start; all answers are kept
            sym = [m for m in ks if isinstance(m, tuple) and all(type(x) is int for x in m) or type(m) is int and not hist]
            ks = [m for m in ks if m not in sym[s.few:]]
        for m in ks:
            Q = by[m]
            s.go(nxt(m), Q if who == 0 else X, Y if who == 0 else Q, hist + (m,), who, count + (who != last))

MUT = set()  # the spoiled protocols of the control

# ---------- Section 4: the state <2,2,1>_N, the pair question, Theorem A
def tab(s): return [frozenset(map(int, w)) for w in s.split()]
def perm(L, p): return [frozenset(p.get(x, x) for x in h) for h in L]

def near221(namer, R, d):
    # the hand of the player "namer" meets N = {R0, R1, d}; the other one is free
    rest = [x for x in R[2:] if x != d]
    m = {0: R[0], 1: R[1], 2: d, 3: rest[0], 4: rest[1]}; Rm = mask(R)
    def T(L): return {mask(m[x] for x in h) for h in L}
    def choose(who, opts):  # opts: list of (set of hands, next node)
        opts = [(T(L), nx) for L, nx in opts]
        return (who, lambda h: [i for i, (S, _) in enumerate(opts) if (h & Rm) in S], lambda i: opts[i][1])
    A, B = 1 - namer, namer
    B1 = tab('01 04 12 13 23'); B2 = tab('02 03 04 13 14 23 24')
    if 'table' in MUT: B1 = tab('01 04 12 13 23 24')
    def after12(p):
        P = lambda s: perm(tab(s), p)
        return choose(B, [(P('01 12'), None), (P('04 13 23'), choose(A, [(P('03 04 13 23'), None), (P('03 14 24'), None)]))])
    def after21(p):
        P = lambda s: perm(tab(s), p)
        return choose(B, [(P('02 03 23'), None), (P('03 04 13 14 23 24'),
               choose(A, [(P('01 02 12 34'), None), (P('04 13 23 34'), choose(B, [(P('03 04 13 23'), None), (P('03 14 24'), None)]))]))])
    s23 = {2: 3, 3: 2}; s34 = {3: 4, 4: 3}; A12 = tab('03 04 13 14 23 24'); A21 = tab('01 02 04 12 13 23 34')
    return choose(B, [(B1, choose(A, [(tab('01 02 03 04 12 13 23'), None), (A12, after12({})), (perm(A12, s23), after12(s23))])),
                      (B2, choose(A, [(A21, after21({})), (perm(A21, s34), after21(s34))]))])

def question(asker, R, near, a, b, eps):
    """state without key; near None: all hands allowed; near = d: the hand of the other player meets the live cards and d; asker has a cards"""
    if eps == 0: return None
    if near is not None and (a, b, eps) == (2, 2, 1): return near221(1 - asker, R, near)
    live = R[:eps + 1]; Rm = mask(R); zero = R[0]
    N = mask(live) | (1 << near if near is not None else 0)
    O = [x for x in R if not N >> x & 1]
    def say(h):
        r = []
        if near is not None and not (h & Rm & ~N): r.append('in N')
        r += [(u, v) for u, v in itertools.combinations(O, 2) if (h >> u & 1) != (h >> v & 1)]
        return r
    def nxt(m):
        if m == 'in N': return None
        u, v = m; uv = 1 << u | 1 << v
        R1 = [x for x in R if x not in (u, v)]
        def ans(h):
            c = bin(h & uv).count('1')
            if c == 2: return []
            if c == 1: return [('one', bool(h >> zero & 1) if 'nomask' in MUT else (h >> u & 1) == (h >> zero & 1))]
            if near is None: return ['neither']
            return [('neither', d) for d in (live[-1], near) if h & (mask(live[:-1]) | 1 << d)]
        def after(m2):
            if m2 == 'neither': return question(asker, R1, None, a - 1, b, eps - 1)
            if m2[0] == 'neither': return question(asker, R1, m2[1], a - 1, b, eps - 1)
            def status(h):
                other = m2[1] if 'nomask' in MUT else ((h >> u & 1) == 0) == m2[1]  # the other player holds the lowest card
                mine = h >> zero & 1
                if other and mine: return []
                return ['0 with us'] if other or mine else ['Eve has 0']
            return (asker, status, lambda m3: None if m3 == '0 with us' else question(asker, R1[1:], near, a - 1, b - 1, eps - 1))
        return (1 - asker, ans, after)
    return (asker, say, nxt)

def theorem_a(a, b, e):
    R = list(range(a + b + e))
    if a >= e + 2: return question(0, R, None, a, b, e)
    if b >= e + 2: return question(1, R, None, b, a, e)
    if 'noN' in MUT: return question(0, R, e + 1, a, b, e)
    L = mask(range(e + 1))
    return (1, lambda h: [d for d in range(e + 1, len(R)) if h & (L | 1 << d)], lambda d: question(0, R, d, a, b, e))

# ---------- Section 3: questions with sets U, and the mask
@functools.lru_cache(None)
def plan(a, b, eps, kap):
    """a next step of Lemmas 3.2 to 3.4 or Theorem A that solves the state <a,b,eps;kap>, or None"""
    if a < 1 or b < 1: return None
    if eps == 0: return ('end',)
    if kap >= eps + 1 or kap >= 2 and plan(a, b, eps - kap + 1, 1): return ('mask',)
    if kap == 1 and a >= eps + 1 and b >= eps + 1: return ('theorem A',)
    for asker, p, q in ((0, a, b), (1, b, a)):
        if q < 2: continue
        for m in range(2, p - eps + 1):
            f = (lambda x, y, z, k: plan(x, y, z, k)) if asker == 0 else (lambda x, y, z, k: plan(y, x, z, k))
            if f(p - m + 1, q, eps - 1, kap) and f(p - m + 1, q - 1, eps, kap * m): return ('ask', asker, m)
            if kap * m >= eps + 1: break
    return None
def rule_i(a, b, eps, kap):  # the strategy of Theorem B (i)
    return ('end',) if eps == 0 else ('mask',) if kap >= eps + 1 else ('ask', 0, eps + 1)
def rule_ii(mu, t):          # the strategy of Theorem B (ii)
    return lambda a, b, eps, kap: ('end',) if eps == 0 else ('mask',) if kap >= mu ** t else ('ask', 0, mu)

def keyed(R, a, b, eps, blocks, rule):
    """blocks: the answered sets U with their askers; their missing cards are the key"""
    kap = 1
    for _, U in blocks: kap *= len(U)
    p = rule(a, b, eps, kap)
    if p[0] == 'end': return None
    if p[0] == 'theorem A':
        if a >= eps + 2: return question(0, R, None, a, b, eps)
        if b >= eps + 2: return question(1, R, None, b, a, eps)
        L = mask(R[:eps + 1])
        return (1, lambda h: [d for d in R[eps + 1:] if h & (L | 1 << d)], lambda d: question(0, R, d, a, b, eps))
    def key(h, who):
        k = 0
        for asker, U in blocks:
            i = [j for j, x in enumerate(U) if (h >> x & 1) == (1 if who != asker else 0)]
            k = k * len(U) + i[0]
        return k
    if p[0] == 'mask':
        c = min(eps, kap - 1); first = 1 - blocks[-1][0]  # the player who answered last announces his masked class
        def cls(h): return next((j for j in range(c) if h >> R[j] & 1), c)
        def nxt(t):
            def ans(h):
                j = t if 'nokey' in MUT else (t - key(h, 1 - first)) % kap
                w = min(cls(h), j)
                return [] if j > c or cls(h) == j < c else [('best', R[w]) if w < c else 'Eve has them']
            return (1 - first, ans, lambda m: None if m != 'Eve has them' else keyed(R[c:], a, b, eps - c, (), rule))
        return (first, lambda h: [cls(h) if 'nokey' in MUT else (cls(h) + key(h, first)) % kap], nxt)
    _, asker, m = p; free = R[eps + 1:]
    def nxt(U):
        Um = mask(U); R1 = [x for x in R if not Um >> x & 1]
        def after(x):
            a1, b1 = (a - m + 1, b) if asker == 0 else (a, b - m + 1)
            if x == 'neither': return keyed(R1, a1, b1, eps - 1, blocks, rule)
            return keyed(R1, a1 - (asker == 1), b1 - (asker == 0), eps, blocks + ((asker, U),), rule)
        def ans(h):
            c = bin(h & Um).count('1')
            return [] if c > 1 else ['one' if c else 'neither']
        return (1 - asker, ans, after)
    return (asker, lambda h: [U for U in itertools.combinations(free, m) if bin(h & mask(U)).count('1') == m - 1], nxt)

def test(name, a, b, e, node, bound=None, few=None):
    r = Run(a, b, e, few); what = f'all answers, first {few} questions of each step' if few else 'all runs'
    try: r.go(node)
    except Bad as x: print(f'{name} ({a},{b},{e}): NOT CORRECT,', *x.args[0], flush=True); return False
    good = bound is None or r.most <= bound
    print(f'{name} ({a},{b},{e}): correct, {what}, {r.ends} ends, {r.deals} deals at the ends, at most {r.most} announcements'
          + (f', bound {bound}' if bound else '') + ('' if good else ' EXCEEDED'), flush=True)
    return good

mode = sys.argv[1]; ok = True
if mode == 'theorem-a':
    for a, b, e, few in [(2, 2, 1, None), (3, 2, 1, None), (2, 3, 1, None), (3, 3, 1, None), (3, 3, 2, None), (4, 3, 2, None), (3, 4, 2, None), (4, 4, 3, 3), (5, 4, 3, 3)]:
        ok &= test('Theorem A', a, b, e, theorem_a(a, b, e), 2 * e + 5 if a == b == e + 1 else 2 * e + 1, few)
if mode == 'theorem-b':
    start = lambda a, b, e, rule: keyed(list(range(a + b + e)), a, b, e, (), rule)
    for a, b, e, few in [(3, 2, 1, None), (5, 2, 2, None), (8, 2, 3, 1)]: ok &= test('Theorem B (i)', a, b, e, start(a, b, e, rule_i), 2 * e + 1, few)
    for a, b, e, mu, t, few in [(5, 3, 2, 2, 2, None), (6, 2, 2, 3, 1, None), (6, 3, 3, 2, 2, 3), (8, 3, 2, 3, 2, 3)]:
        ok &= test(f'Theorem B (ii), mu = {mu}, t = {t},', a, b, e, start(a, b, e, rule_ii(mu, t)), 2 * (e + t) - 1, few)
    ok &= test('Table 2', 7, 4, 4, start(7, 4, 4, plan), None, 1)
if mode == 'table2':
    printed = {2: [5, 3], 3: [8, 6, 4], 4: [12, 8, 7, 5], 5: [17, 10, 8, 8, 6], 6: [23, 12, 10, 9, 9, 7], 7: [30, 14, 11, 10, 10, 10, 8], 8: [38, 16, 13, 12, 11, 11, 11, 9]}
    for e in printed:
        row = [next(a for a in itertools.count(1) if plan(a, b, e, 1)) for b in range(2, e + 2)]
        print(f'e = {e}, b = 2 to {e + 1}: least a', *row); ok &= row == printed[e]
if mode == 'control':
    good = 0
    for m, what, t, f in (('noN', 'Bob does not name a set N', (3, 3, 2), theorem_a), ('nomask', 'Bob says openly whether he holds 0', (3, 2, 1), theorem_a), ('table', 'the hand 24 added to B_1', (2, 2, 1), theorem_a),
                          ('nokey', 'the class is sent without the key', (5, 2, 2), lambda a, b, e: keyed(list(range(9)), a, b, e, (), rule_i)),
                          ('', 'three cards of Alice less than in Theorem B (ii) with mu = 4, t = 1', (8, 2, 3), lambda a, b, e: keyed(list(range(13)), a, b, e, (), rule_ii(4, 1)))):
        MUT.add(m); good += test('spoiled: ' + what + ',', *t, f(*t)); MUT.clear()
    print('spoiled protocols that pass:', good, 'of 5'); ok = good == 5
print('PASS' if ok else 'FAIL'); sys.exit(0 if ok else 1)
