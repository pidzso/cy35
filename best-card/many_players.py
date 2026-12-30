# Section 7: more than two players.
# plays:    random plays of the protocols of Theorem 7.7 and Theorem D (iii) on the explicit list of all deals. Every announcement keeps
#           the deals in which the speaker can say it. Checked: every hand that occurs can speak, the set of deals is secure after every
#           announcement, Lemma 7.5 holds after every question and retirement, retired players cannot answer, and every end is a good leaf.
# counters: the numbers of cards in the proof of Theorem D (iii), over all orders of answers and all choices of the rule, for e = 0 to 8,
#           and the comparison with Corollary 7.3 of van Ditmarsch et al.
# usage: python many_players.py plays | counters | control      control: one card less than the proofs need; ends with FAIL
import itertools as it, random, sys
rnd = random.Random(1)
size = lambda x: bin(x).count('1')
mk = lambda cs: sum(1 << c for c in cs)
def cards(x):
    r = []
    while x: r.append((x & -x).bit_length() - 1); x &= x - 1
    return r
class Bad(Exception): pass

class Game:
    def __init__(s, h, e):
        s.h, s.e, s.m = h, e, len(h); s.n = sum(h) + e; s.full = (1 << s.n) - 1; D = []
        def rec(i, used, hs):
            if i == s.m: D.append(tuple(hs)); return
            for c in it.combinations([x for x in range(s.n) if not used >> x & 1], h[i]):
                b = mk(c); rec(i + 1, used | b, hs + [b])
        rec(0, 0, []); s.D = s.D0 = D
    def hands(s, i): return {d[i] for d in s.D}
    def pick(s, i): return rnd.choice(sorted(s.hands(i)))
    def say(s, i, pred):
        ok = {x: pred(x) for x in s.hands(i)}; s.D = [d for d in s.D if ok[d[i]]]; s.secure()
    def best(s, d):  # (cards of the players, best card, owner)
        u = 0
        for x in d: u |= x
        b = u & -u; return u, b, next(j for j in range(s.m) if d[j] & b)
    def secure(s):
        own = {}
        for d in s.D: u, b, o = s.best(d); own.setdefault(u, set()).add(o)
        if any(len(v) < s.m for v in own.values()): raise Bad('not secure')
    def end(s):
        s.secure(); info = {}
        for d in s.D:
            u, b, o = s.best(d)
            for j in range(s.m):
                if info.setdefault((j, d[j]), (b, o)) != (b, o): raise Bad('not informed')

def play(g, mode, mu, t):
    """mode 'star': P_0 asks (Theorem 7.7); mode 'three': the rule of Theorem D (iii), mu = 2, t = K. Returns the number of missed questions"""
    g.D = g.D0; m = g.m; R = g.full; n = list(g.h); eps = g.e; ret = []; T = []; keys = []  # keys: (U, asker, answerer)
    def lemma75():
        L = cards(R)[:eps + 1]; have = set()
        for d in g.D:
            E = R & ~g.best(d)[0]
            for j in range(m):
                for z in L:
                    if d[j] >> z & 1: have.add((E, z, j))
        for E in it.combinations(cards(R), eps):
            if any((mk(E), z, j) not in have for z in L if z not in E for j in range(m)): raise Bad('Lemma 7.5')
    def shared(p, q): return sum(1 for _, x, y in keys if {x, y} == {p, q})
    def retire(p):
        top = T[-1] if T else mk(cards(R)[:eps + 1]); need = top | g.pick(p) & R
        M = need | mk(rnd.sample(cards(R & ~need), size(top) + n[p] - size(need))); g.say(p, lambda x: not x & R & ~M); ret.append(p); T.append(M); lemma75()
    while True:
        act = [p for p in range(m) if p not in ret]
        if mode == 'star':
            for p in act[1:]:
                if shared(0, p) == t: retire(p)
            act = [p for p in act if p not in ret]
            if act == [0]: break
            P = 0
        else:
            deg = [sum(shared(p, q) for q in range(3) if q != p) for p in range(3)]
            if not ret and max(deg) == t: retire(rnd.choice([p for p in range(3) if deg[p] == t])); act = [p for p in act if p not in ret]
            if ret:
                if shared(*act) == t: break
                P = rnd.choice(act)
            else:
                pairs = [(0, 1), (0, 2), (1, 2)]; most = max(shared(*x) for x in pairs); P = 3 - sum(rnd.choice([x for x in pairs if shared(*x) == most]))
        # a question of P with a set U of mu cards outside T
        O = R & ~(T[-1] if T else mk(cards(R)[:eps + 1]))
        if any(size(h & O) < mu - 1 or not O & ~h for h in g.hands(P)): raise Bad('a hand cannot ask')
        h = g.pick(P); U = mk(rnd.sample(cards(h & O), mu - 1)) | 1 << rnd.choice(cards(O & ~h)); g.say(P, lambda x: size(x & U) == mu - 1); n[P] -= mu - 1; ans = None
        if any(x & U for q in ret for x in g.hands(q)): raise Bad('a retired player can answer')
        for q in act:
            if q != P and ans is None:
                y = bool(g.pick(q) & U); g.say(q, lambda x: bool(x & U) == y); ans = q if y else None
        R &= ~U
        if ans is not None: keys.append((U, P, ans)); n[ans] -= 1
        else:  # Eve holds the missing card; every set T_j loses one card
            eps -= 1; prev = mk(cards(R)[:eps + 1])
            for i, q in enumerate(ret):
                C = T[i] & ~prev
                if size(C) != n[q] + 1 or prev & ~T[i]: raise Bad('sizes')
                y = 1 << rnd.choice(cards(C & ~g.pick(q))); g.say(q, lambda x: not x & y); T[i] &= ~y; prev = T[i]
        lemma75()
    # the public key
    def last(h, p, U, asker): c = (U & ~h) if p == asker else (U & h); return cards(U).index(cards(c)[0])
    if mode == 'star':
        q = mu ** t
        def edge(h, p, j):
            v = 0
            for U, a, b in keys:
                if {a, b} == {0, j}: v = v * mu + last(h, p, U, a)
            return v
        dif = lambda h: tuple((edge(h, 0, j) - edge(h, 0, 1)) % q for j in range(2, m))
        c = dif(g.pick(0)); g.say(0, lambda h: dif(h) == c); key = lambda h, p: edge(h, p, 1) if p < 2 else (edge(h, p, p) - c[p - 2]) % q
    else:
        w = ret[0]; q = 2 ** t; X = [k for k in keys if w not in k[1:]]; Y = [k for k in keys if w in k[1:]]; pub = {}
        if len(X) != t or len(Y) != t: raise Bad('number of keys')
        for p in range(3):
            if p != w:
                idx = [i for i in range(t) if p in Y[i][1:]]; dif = lambda h: tuple(last(h, p, *X[i][:2]) ^ last(h, p, *Y[i][:2]) for i in idx)
                c = dif(g.pick(p)); g.say(p, lambda h: dif(h) == c); pub.update(zip(idx, c))
        key = lambda h, p: sum((last(h, p, *X[i][:2]) if p != w else last(h, p, *Y[i][:2]) ^ pub[i]) << i for i in range(t))
    # Lemma 7.6
    used = set()
    for z in cards(R)[:eps + 1]:
        named = set()
        for p in range(m):
            opt = lambda h: {key(h, p)} - used if h >> z & 1 else set(range(q)) - used - {key(h, p)}
            if not all(opt(h) for h in g.hands(p)): raise Bad('no value left')
            s = rnd.choice(sorted(opt(g.pick(p)))); g.say(p, lambda h: s in opt(h)); used.add(s); named.add(s)
        y = key(g.pick(0), 0) in named; g.say(0, lambda h: (key(h, 0) in named) == y)
        if y: g.end(); return g.e - eps
    raise Bad('no end')

def plays(name, h, e, mode, mu, t, N):
    g = Game(h, e); errors = {}; missed = 0
    for _ in range(N):
        try: missed += play(g, mode, mu, t) > 0
        except Bad as x: errors[str(x)] = errors.get(str(x), 0) + 1
    print(f'{name}, type ({",".join(map(str, h))};{e}), mu = {mu}, t = {t}: {N} plays on {len(g.D0)} deals, {missed} with a missed question, failures', errors or 'none', flush=True)
    return not errors

def clog(q):  # ceil(log2 q)
    k = 0
    while 2 ** k < q: k += 1
    return k
def hand(e): K = clog(3 * (e + 1)); return e + K + (K + 1) // 2 + 1  # the bound of Theorem D (iii)
def counters(e, h):
    """all plays of the rule with three hands of h cards: can every question be asked and every player keep a card?"""
    K = clog(3 * (e + 1)); seen = set(); stack = [((0, 0, 0), (0, 0, 0), None)]  # d_01, d_02, d_12; missed questions; the retired player
    ix = {(0, 1): 0, (0, 2): 1, (1, 2): 2}; g = lambda p, q: ix[min(p, q), max(p, q)]
    while stack:
        st = stack.pop()
        if st in seen: continue
        seen.add(st); d, ms, w = st; deg = [sum(d[g(p, q)] for q in range(3) if q != p) for p in range(3)]; eps = e - sum(ms); n = [h - deg[p] - ms[p] for p in range(3)]
        if min(n) < 1 or w is None and max(deg) > K: return False, len(seen)
        if w is None and max(deg) == K: stack += [(d, ms, p) for p in range(3) if deg[p] == K]; continue
        if w is None: moves = [(3 - sum(pr), pr) for pr in ix if d[ix[pr]] == max(d)]
        else:
            u, v = [p for p in range(3) if p != w]
            if max(d[g(w, u)], d[g(w, v)]) > (K + 1) // 2 or d[g(u, v)] > K: return False, len(seen)
            if d[g(u, v)] == K: continue
            moves = [(u, (v,)), (v, (u,))]
        for P, others in moves:
            if n[P] < eps + 2 or any(n[q] < 2 for q in others): return False, len(seen)
            for q in others: dd = list(d); dd[g(P, q)] += 1; stack.append((tuple(dd), ms, w))
            if eps > 0: mm = list(ms); mm[P] += 1; stack.append((d, tuple(mm), w))
    return True, len(seen)

mode = sys.argv[1]; res = []
if mode == 'plays':
    for name, h, e, md, mu, t, N in (('Theorem 7.7', (4, 3), 1, 'star', 2, 2, 400), ('Theorem 7.7', (7, 2), 1, 'star', 4, 1, 300), ('Theorem 7.7', (5, 2, 2), 0, 'star', 3, 1, 400),
                                     ('Theorem 7.7', (5, 3, 3), 0, 'star', 2, 2, 100), ('Theorem 7.7', (16, 2, 2), 1, 'star', 6, 1, 12), ('Theorem D (iii)', (4, 4, 4), 0, 'three', 2, 2, 60)):
        res.append(plays(name, h, e, md, mu, t, N))
if mode == 'counters':
    for e in range(9): r, c = counters(e, hand(e)); res.append(r); print(f'Theorem D (iii), e = {e}, K = {clog(3 * (e + 1))}: three hands of {hand(e)} cards, {c} positions of the counters, every move possible: {r}')
    least = lambda e: 2 * (e + 1 + clog(e + 2)) + 1  # least hand in Corollary 7.3 of van Ditmarsch et al.
    print('least hands for e = 1, 2: Theorem D (iii)', hand(1), hand(2), '; Corollary 7.3', least(1), least(2)); res.append((hand(1), hand(2), least(1), least(2)) == (7, 9, 9, 11))
    r = all(least(e) >= e + 2 * clog(3 * (e + 1)) + 1 and least(e) >= clog(3 * (e + 1)) + 1 for e in range(1, 2001)); res.append(r); print('the types of Corollary 7.3 satisfy Theorem D (i), e = 1 to 2000:', r)
if mode == 'control':
    res = [plays('one card less, P_0 has 6 cards instead of 7', (6, 2), 1, 'star', 4, 1, 200)]
    for e in range(9): r, c = counters(e, hand(e) - 1); res.append(r); print(f'one card less, e = {e}: three hands of {hand(e) - 1} cards, every move possible: {r}')
    print('controls that pass:', sum(res), 'of', len(res))
print('PASS' if res and all(res) else 'FAIL'); sys.exit(0 if res and all(res) else 1)
