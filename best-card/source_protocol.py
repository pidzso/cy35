# Section 8: the public code protocol (Protocol 6.1 of van Ditmarsch et al.) for two players, with the card pair protocol (Protocol 5.3) in step 2.
# For a fixed hand of Eve the program keeps the list of all states (deal, cards set aside, private choices) that fit the public run.
# The run reveals the owner if the owner of the best card is the same in all of them.
# usage: python source_protocol.py runs             the executions named in Section 8
#        python source_protocol.py repair           every run, step 1 changed: each player sets aside exactly e+1 cards; PASS if none reveals the owner
#        python source_protocol.py repair printed   control: the same with step 1 as printed; ends with FAIL
import sys
from itertools import combinations
sys.setrecursionlimit(10000)

class Protocol:
    def __init__(s, a, b, e, stop, step1):
        """stop: 'cards' (the exchange ends when a player has no unnamed card, as printed) or 'bits' (as soon as l bits are shared);
        step1: 'printed' or 'changed'"""
        s.a, s.b, s.e, s.stop, s.step1 = a, b, e, stop, step1
        s.l = 0
        while 2 ** s.l < e + 1: s.l += 1
    def asides(s, H):  # the possible sets of cards that a player with the hand H sets aside
        g = [c for c in H if c <= s.e]; bad = [c for c in H if c > s.e]
        if s.step1 == 'printed': return [frozenset(g)] if g else [frozenset([c]) for c in bad]
        return [frozenset(g) | frozenset(x) for x in combinations(bad, s.e + 1 - len(g))]
    def states(s, E):  # (Alice's hand, Bob's hand, unnamed cards of Alice, of Bob, shared bits, owner)
        rest = [c for c in range(s.a + s.b + s.e) if c not in E]
        return [(frozenset(A), B, frozenset(A) - DA, B - DB, (), 'Alice' if min(rest) in A else 'Bob')
                for A in combinations(rest, s.a) for B in [frozenset(rest) - set(A)] for DA in s.asides(A) for DB in s.asides(B)]
    def stopped(s, st): return not st[2] or not st[3] or s.stop == 'bits' and len(st[4]) >= s.l
    def askers(s, st):  # a player with a maximal number of unnamed cards asks
        return [p for p, x, y in (('Alice', st[2], st[3]), ('Bob', st[3], st[2])) if len(x) >= len(y)]
    def asks(s, st, named):  # all questions possible in this state: (asker, pair, answer) and the new state
        for p in s.askers(st):
            mine, other = (st[2], st[3]) if p == 'Alice' else (st[3], st[2])
            for v in range(s.e + 1, s.a + s.b + s.e):
                if v in named or v in mine: continue
                yes = v in other
                for w in mine:
                    pair = (min(v, w), max(v, w)); bits = st[4] + (int((w if p == 'Alice' else v) == pair[1]),) if yes else st[4]
                    x, y = mine - {w}, other - {v}
                    yield (p, pair, 'yes' if yes else 'no'), (st[0], st[1]) + ((x, y) if p == 'Alice' else (y, x)) + (bits, st[5])
    def finish(s, S):  # steps 3 and 4, either player announcing the masked value: the owners for each pair of announcements
        G = {}
        for st in S:
            x = sum(bit << i for i, bit in enumerate(st[4][:s.l]))
            for first, H in (('Alice', st[0]), ('Bob', st[1])):
                G.setdefault((first, (min(min(H), s.e) + x) % (s.e + 1), min(st[0] | st[1])), set()).add(st[5])
        return G
    def follow(s, E, run):
        """the states that fit the run; asker, pair, answer in each step"""
        S = s.states(E); named = set()
        for step in run:
            S = [t for st in S if not s.stopped(st) for q, t in s.asks(st, named) if q == step]; named |= set(step[1])
        return S
    def search(s, E):
        """all runs for this hand of Eve; returns (number of runs seen, first run that reveals the owner or None)"""
        seen = [0]
        def rec(run, S, named):
            seen[0] += 1
            if len({st[5] for st in S}) == 1: return run
            end = [st for st in S if s.stopped(st)]; G = {}
            if end:
                for k, own in s.finish(end).items():
                    seen[0] += 1
                    if len(own) == 1: return run + ('stop', k)
            for st in S:
                if not s.stopped(st):
                    for q, t in s.asks(st, named): G.setdefault(q, []).append(t)
            kinds = set()
            for q in sorted(G):
                if not run:  # before the first question the bad cards of Eve are alike, and so are the other bad cards
                    kind = (q[0], q[2], sum(c in E for c in q[1]))
                    if kind in kinds: continue
                    kinds.add(kind)
                r = rec(run + (q,), G[q], named | set(q[1]))
                if r: return r
        return rec((), s.states(E), frozenset()), seen[0]

owners = lambda S: sorted({st[5] for st in S})
ok = True
if sys.argv[1] == 'runs':
    print('Proposition 8.1: Alice holds all good cards, Bob asks and every answer is yes; the exchange as printed')
    for a, b, e in ((3, 4, 1), (4, 4, 1), (4, 5, 1), (5, 6, 2), (6, 6, 2)):
        P = Protocol(a, b, e, 'cards', 'printed'); d = a + b + e; E = frozenset(range(d - e, d))
        run = [('Bob', (e + 1 + 2 * i, e + 2 + 2 * i), 'yes') for i in range(a - e - 1)]
        S = [st for st in P.follow(E, run) if P.stopped(st)]; o = owners(S); ok &= o == ['Alice'] and all(set(range(e + 1)) <= st[0] for st in S)
        print(f'  type ({a},{b},{e}), Eve', *sorted(E), 'run', *run, f'and the exchange ends: {len(S)} states fit, owners', *o, '' if len(o) > 1 else '-> Eve knows the owner')
    E = frozenset([7]); run = [('Bob', (2, 3), 'yes')]
    P = Protocol(3, 4, 1, 'cards', 'printed'); S = [st for st in P.follow(E, run) if P.stopped(st)]
    deal = any(st[0] == {0, 1, 2} and st[1] == {3, 4, 5, 6} for st in S); ok &= deal
    print('Example 6.4: the deal {0,1,2}, {3,4,5,6}, {7} is among the states of the first line:', deal)
    P = Protocol(3, 4, 1, 'bits', 'printed'); S = P.follow(E, run); G = P.finish(S); two = all(P.stopped(st) for st in S) and all(len(v) == 2 for v in G.values()); ok &= two
    print('The same run if the exchange stops after l = 1 bit: owners', *owners(S), '; after steps 3 and 4 both owners remain in every case:', two)
    for answer in ('yes', 'no'):
        S = P.follow(E, [('Alice', (2, 3), answer)]); o = owners(S); good = o == ['Bob'] and all({0, 1} <= st[1] for st in S); ok &= good
        print(f'  the same type and stop, Alice asks first for 2 3, answer {answer}: owners', *o, '; Bob holds both good cards:', good)
if sys.argv[1] == 'repair':
    step1 = 'printed' if sys.argv[2:] == ['printed'] else 'changed'
    for a, b, e in ((4, 5, 1), (3, 6, 1)):
        for stop in ('cards', 'bits'):
            P = Protocol(a, b, e, stop, step1); d = a + b + e; total = 0; found = None
            for k in range(e + 1):  # Eve's hand up to permutations of the bad cards
                for g in combinations(range(e + 1), k):
                    r, seen = P.search(frozenset(g) | frozenset(range(d - (e - k), d))); total += seen; found = found or r
            ok &= found is None
            print(f'  type ({a},{b},{e}), step 1 {step1}, exchange ends by {stop}: {total} runs,', 'no run reveals the owner' if found is None else f'the owner is revealed by {found}', flush=True)
print('PASS' if ok else 'FAIL'); sys.exit(0 if ok else 1)
