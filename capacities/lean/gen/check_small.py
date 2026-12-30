# Checks the explicit objects of the Lean files on small cases with plain integer arithmetic.
# 1. the system with C(a+b,a) - min(a,b) pairs and unequal unions, 2. the skew system with
# C(a+b,a) pairs, 3. the pentagon, 4. the protocol for seven small signatures,
# as a derivation in boxes, with every leaf checked by its components.
from itertools import combinations
from math import comb


def system(pairs, a, b, skew=False):
    n = len(pairs)
    for i in range(n):
        A, B = pairs[i]
        if len(A) != a or len(B) != b or A & B:
            return False
        for k in range(n):
            if (i < k if skew else i != k) and not A & pairs[k][1]:
                return False
    return True


def unequal(pairs):
    return len({A | B for A, B in pairs}) > 1


F = frozenset
for a in range(1, 6):
    for b in range(1, 6):
        if (a, b) != (1, 1):
            x, y = max(a, b), min(a, b)
            S = F(range(x + y))
            P = F(range(x - 1))
            B0 = F(sorted(S - P)[:y])
            ps = [(P | {x + y}, B0)]
            ps += [(F(T), S - F(T)) for T in combinations(sorted(S), x) if not P <= F(T)]
            if a < b:
                ps = [(B, A) for A, B in ps]
            assert len(ps) == comb(a + b, a) - min(a, b)
            assert system(ps, a, b) and unequal(ps)
        S = F(range(a + b))
        ps = [(F(T), S - F(T)) for T in combinations(sorted(S), a)]
        ps[-1] = (F(range(a + b, 2 * a + b)), ps[-1][1])
        assert len(ps) == comb(a + b, a) and system(ps, a, b, True) and unequal(ps)
        assert not system(ps, a, b)
print('systems and skew systems: a, b <= 5 checked')

pent = [(F({i, (i + 1) % 5}), F({(i + 2) % 5, (i + 4) % 5})) for i in range(5)]
assert system(pent, 2, 2) and unequal(pent) and len(pent) > comb(4, 2) - 2
print('pentagon: a system with 5 pairs')


def components(X, Y):
    left = [('A', A) for A in X] + [('B', B) for B in Y]
    adj = {v: [] for v in left}
    for A in X:
        for B in Y:
            if not A & B:
                adj[('A', A)].append(('B', B))
                adj[('B', B)].append(('A', A))
    seen, n = set(), 0
    for v in left:
        if v in seen or not adj[v]:
            continue
        n += 1
        todo = [v]
        while todo:
            u = todo.pop()
            if u not in seen:
                seen.add(u)
                todo += adj[u]
    return n


leaves = 0


def play(X, Y, K, a, b, N):
    # the derivation of good_closure and good_end; X hands of a cards, Y hands of b cards in K
    global leaves
    assert Y == {F(U) for U in combinations(sorted(K), b)}
    if len(K) == a + b:
        parts = [{A for A in X if A & K == P or len(A & K) == a}
                 for P in map(F, combinations(sorted(K), a - 1))]
        assert set().union(*parts) == X
        for Q in parts:
            assert components(Q, Y) >= N
            leaves += 1
        return
    parts = [(W, {A for A in X if len(A & K) == a or not A & W})
             for W in map(F, combinations(sorted(K), b + 1))]
    assert set().union(*[Q for _, Q in parts]) == X
    for W, Q in parts:
        assert set().union(*[{U for U in Y if w not in U} for w in W]) == Y
        for w in W:
            play(Q, {U for U in Y if w not in U}, K - {w}, a, b, N)


for a, b, d in ((2, 1, 4), (2, 1, 5), (2, 1, 6), (3, 1, 5), (2, 2, 5), (3, 2, 6), (1, 2, 5)):
    leaves = 0
    D = F(range(d))
    X = {F(A) for A in combinations(D, a)}
    Y = {F(B) for B in combinations(D, b)}
    assert set().union(*[{U for U in Y if z not in U} for z in D]) == Y
    for z in D:
        play(X, {U for U in Y if z not in U}, D - {z}, a, b, comb(a + b, a) - b)
    print('protocol (%d,%d;%d): %d leaves, each with at least %d components' %
          (a, b, d, leaves, comb(a + b, a) - b))
