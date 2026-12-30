# The protocol of Section 3.2 for a weak key with C(a+b,a) - b values, b <= a, d >= a+b+1, followed through all
# conversations and all choices of the players, and Example 1.1 with Figure 1.
# usage: python weak_protocol.py            eleven signatures and Example 1.1
#        python weak_protocol.py control    three spoiled protocols; each must fail
import sys
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from math import comb


def subsets(S, k):
    return [frozenset(c) for c in combinations(sorted(S), k)]


# What Alice may say, from her hand A and the live cards K only.
def names_W(A, K, b, spoil):
    t, a = A & K, len(A)
    if spoil == 'any W':          # she may name her own card although her trace is short, and so may lose a second card
        return subsets(K, b + 1)
    if spoil == 'W off trace':    # she never names a card of her trace, also if the trace is full
        return [W for W in subsets(K, b + 1) if not W & t]
    return [W for W in subsets(K, b + 1) if len(t) == a or not W & t]


def names_P(A, K, spoil):
    t, a = A & K, len(A)
    if len(t) == a - 1:
        return [t]
    if spoil == 'P in trace':     # with a full trace she names cards of her own only
        return subsets(t, a - 1)
    return subsets(K, a - 1)


def protocol(a, b, d, spoil=None):
    want = comb(a + b, a) - b
    seen, count, bad, messages = set(), [0], [0], set()

    def end(K, X, Y, sent):
        by_P = defaultdict(set)
        for A in X:
            for P in names_P(A, K, spoil):
                by_P[P].add(A)
        for P, X2 in by_P.items():
            count[0] += 1
            messages.add(sent + 1)
            values, alice = set(), defaultdict(set)
            for A in X2:
                for U in Y:
                    if not A & U:    # a deal that can produce this conversation
                        v = 'subset of K - P' if U <= K - P else U    # a function of U and P: Bob knows it
                        values.add(v)
                        alice[A].add(v)
            if len(values) != want or any(len(v) > 1 for v in alice.values()):
                bad[0] += 1

    def play(K, X, Y, sent):    # X, Y: the hands that can produce the conversation so far
        state = (K, frozenset(X), frozenset(Y))
        if state in seen:
            return
        seen.add(state)
        if len(K) == a + b:
            return end(K, X, Y, sent)
        by_W = defaultdict(set)
        for A in X:
            for W in names_W(A, K, b, spoil):
                by_W[W].add(A)
        for W, X2 in by_W.items():
            for w in W:
                Y2 = {U for U in Y if w not in U}
                if any(not A & U for A in X2 for U in Y2):
                    play(K - {w}, X2, Y2, sent + 2)

    deck = frozenset(range(d))
    for z in deck:
        play(deck - {z}, set(subsets(deck, a)), {U for U in subsets(deck, b) if z not in U}, 1)
    ok = bad[0] == 0 and count[0] > 0 and messages == {2 * (d - a - b)}
    print(f'({a},{b};{d}) {spoil or "protocol"}: {want} values wanted, end positions {count[0]}, '
          f'without {want} values or without agreement {bad[0]}, messages {sorted(messages)}: {"OK" if ok else "FAILS"}')
    return ok


def example():
    # (2,1;5), conversation: Bob 5; Alice 3,4; Bob 4; Alice 1. All choices with equal probabilities.
    before, after = set(), {}
    for A in subsets(range(1, 6), 2):
        for u in set(range(1, 6)) - A:
            U, K = {u}, frozenset(range(1, 6))
            p = Fraction(1)
            bob = K - U
            if 5 not in bob:
                continue
            p /= len(bob)
            K -= {5}
            Ws = names_W(A, K, 1, None)
            if frozenset({3, 4}) not in Ws:
                continue
            p /= len(Ws)
            bob = {3, 4} - U
            if 4 not in bob:
                continue
            p /= len(bob)
            K -= {4}
            hand = ''.join(map(str, sorted(A)))
            before.add((hand, u))
            Ps = names_P(A, K, None)
            if frozenset({1}) in Ps:
                after[hand, u] = p / len(Ps)
    total = sum(after.values())
    no = sum(p for (A, u), p in after.items() if u != 1) / total
    for name, deals in (('before', before), ('after', after)):
        print(f'Figure 1, {name} the last message: {len(deals)} deals,', ' '.join(f'{A}-{u}' for A, u in sorted(deals)))
    print(f'Example 1.1: probability of the answer no: {no}')
    left = {('12', 3), ('13', 2), ('14', 2), ('14', 3), ('15', 2), ('15', 3), ('23', 1), ('24', 1), ('24', 3), ('25', 1),
            ('25', 3), ('34', 1), ('34', 2)}
    right = {('23', 1), ('12', 3), ('13', 2), ('14', 2), ('14', 3), ('15', 2), ('15', 3)}
    return before == left and set(after) == right and no == Fraction(30, 31)


if sys.argv[1:] == ['control']:
    results = [protocol(2, 2, 6, 'any W'), protocol(2, 2, 6, 'W off trace'), protocol(2, 2, 5, 'P in trace')]
    print('spoiled protocols that pass:', sum(results))
    ok = any(results)
else:
    ok = all([protocol(*s) for s in ((1, 1, 3), (2, 1, 4), (2, 1, 5), (2, 1, 6), (2, 2, 5), (2, 2, 6), (3, 1, 5), (3, 1, 6),
                                     (3, 2, 6), (3, 2, 7), (3, 3, 7))])
    ok = example() and ok
print('PASS' if ok else 'FAIL')
sys.exit(0 if ok else 1)
