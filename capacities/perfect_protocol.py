# The protocol of Section 7 for a perfect key, checked over all permutations of the deck, and Table 1.
# usage: python perfect_protocol.py            Table 1 and the protocol for five of its signatures
#        python perfect_protocol.py control    two blocks with b common cards; must fail
# A set of cards is a bit mask.
import sys
from collections import Counter
from itertools import combinations, permutations
from math import comb, factorial


def sets(points, k):
    return [sum(1 << x for x in c) for c in combinations(points, k)]


def packing(d, p, b, enough):
    """a largest family of p-subsets of a d-set, no two with b common points (exhaustive, one block fixed by symmetry);
    the search stops when a family has as many blocks as the upper bound allows"""
    S = sets(range(d), p)
    best = []

    def go(cur, rest):
        nonlocal best
        if len(cur) > len(best):
            best = cur
        for i, x in enumerate(rest):
            if len(cur) + len(rest) - i <= len(best) or len(best) >= enough:
                return
            go(cur + [x], [y for y in rest[i + 1:] if (x & y).bit_count() < b])

    go(S[:1], [y for y in S[1:] if (S[0] & y).bit_count() < b])
    return best


def protocol(a, b, d, blocks):
    # Alice's hand A, the block F and the permutation s with s(F) = complement of A are counted for all s and F: s and F
    # determine A.
    points = {F: [x for x in range(d) if F >> x & 1] for F in blocks}
    choices = Counter()    # number of permutations for each (A, F)
    bob = True
    for s in permutations(range(d)):
        listed = [sum(1 << s[x] for x in points[F]) for F in blocks]
        for F, G in zip(blocks, listed):
            choices[(1 << d) - 1 - G, F] += 1
        # Bob's hand is in the announced set that belongs to the key; it must be in no other announced set
        held = Counter()
        for G in listed:
            held.update(sets([x for x in range(d) if G >> x & 1], b))
        bob = bob and max(held.values()) == 1
    # A and F are uniform and independent. If every pair (A, F) has the same number of permutations, then every
    # pair (s, F) has the same probability: the key F is uniform given the announcement s.
    n = len(blocks)
    uniform = len(choices) == comb(d, a) * n and set(choices.values()) == {factorial(a) * factorial(d - a)}
    print(f'  protocol ({a},{b};{d}) with {n} blocks: Bob knows the key: {bob}; '
          f'key uniform given the announcement: {uniform}')
    return bob and uniform


# signature: weak capacity, lower and upper bound of Theorem D
TABLE1 = {(2, 1, 5): (2, 1, 1), (3, 1, 5): (3, 2, 2), (2, 2, 5): (4, 2, 3), (2, 2, 6): (4, 1, 2), (3, 2, 6): (8, 4, 5),
          (4, 2, 7): (13, 7, 7), (4, 3, 8): (32, 14, 14)}
ok = True
if sys.argv[1:] == ['control']:
    ok = protocol(2, 2, 5, [0b00111, 0b01011])
else:
    for (a, b, d), printed in TABLE1.items():
        weak, upper = comb(a + b, a) - min(a, b), comb(d, b) // comb(d - a, b)
        P = packing(d, d - a, b, upper)
        other = len(packing(d, d - b, a, upper)) if len(P) < upper else None
        lower = max(len(P), other or 0)
        good = (weak, lower, upper) == printed
        print(f'({a},{b};{d}): wcap {weak}; pi({d},{d - a},{b}) = {len(P)}' +
              (f', pi({d},{d - b},{a}) = {other}' if other is not None else '') +
              f'; {lower} <= pcap <= {upper}; as printed: {good}')
        ok = ok and good
        if len(P) > 1:
            ok = protocol(a, b, d, P) and ok
print('PASS' if ok else 'FAIL')
sys.exit(0 if ok else 1)
