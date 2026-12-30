# Checks, without Lean, the protocol for the smallest state (five cards 0..4, two cards for each
# player, Bob's hand contains 0, 1 or 2): every end is a good leaf, and every step covers its set.
from itertools import combinations

def H(s):
    return frozenset(frozenset(int(c) for c in w) for w in s.split())

ALL = frozenset(frozenset(c) for c in combinations(range(5), 2))
NEAR = frozenset(B for B in ALL if B & {0, 1, 2})

# a tree: ('leaf',) or ('A' or 'B', [(set, subtree), ...])
L = ('leaf',)
FIRST = ('A', [
    (H('01 02 03 04 12 13 23'), L),
    (H('03 04 13 14 23 24'), ('B', [(H('01 12'), L),
        (H('04 13 23'), ('A', [(H('03 04 13 23'), L), (H('03 14 24'), L)]))])),
    (H('02 04 12 14 23 34'), ('B', [(H('01 13'), L),
        (H('04 12 23'), ('A', [(H('02 04 12 23'), L), (H('02 14 34'), L)]))]))])
SECOND = ('A', [
    (H('01 02 04 12 13 23 34'), ('B', [(H('02 03 23'), L),
        (H('03 04 13 14 23 24'), ('A', [(H('01 02 12 34'), L),
            (H('04 13 23 34'), ('B', [(H('03 04 13 23'), L), (H('03 14 24'), L)]))]))])),
    (H('01 02 03 12 14 24 34'), ('B', [(H('02 04 24'), L),
        (H('03 04 13 14 23 24'), ('A', [(H('01 02 12 34'), L),
            (H('03 14 24 34'), ('B', [(H('03 04 14 24'), L), (H('04 13 23'), L)]))]))]))])
TREE = ('B', [(H('01 04 12 13 23'), FIRST), (H('02 03 04 13 14 23 24'), SECOND)])

def outcome(A, B):
    best = min(A | B)
    return best, 'A' if best in A else 'B'

def good_leaf(X, Y):
    deals = [(A, B) for A in X for B in Y if not A & B]
    for side in (0, 1):
        for hand in {d[side] for d in deals}:
            if len({outcome(*d) for d in deals if d[side] == hand}) != 1:
                return False
    owners = {}
    for A, B in deals:
        owners.setdefault(frozenset(range(5)) - A - B, set()).add(outcome(A, B)[1])
    return all(o == {'A', 'B'} for o in owners.values())

def check(X, Y, tree):
    if tree[0] == 'leaf':
        assert good_leaf(X, Y)
        return 1, 0
    mover = X if tree[0] == 'A' else Y
    assert frozenset().union(*(s for s, _ in tree[1])) == mover
    res = [check(s, Y, t) if tree[0] == 'A' else check(X, s, t) for s, t in tree[1]]
    return sum(r[0] for r in res), 1 + max(r[1] for r in res)

ends, depth = check(ALL, NEAR, TREE)
print('protocol correct:', ends, 'ends, at most', depth, 'announcements')
# controls: the test of an end must reject these boxes
assert not good_leaf(ALL, NEAR)
assert not good_leaf(H('03 04 13 14 23 24'), H('03 04 13 14 23 24'))
assert not good_leaf(H('01 02 03 04 12 13 23'), H('01 04 12 13 24'))
print('three boxes that are no good leaves are rejected')
