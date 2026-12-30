# Table 2 of the paper, and Theorem B as a consequence of Lemmas 3.2 to 3.4.
# S(a,b,eps,kap,True): the state <a,b,eps;kap> is solved by Lemmas 3.2 (end), 3.3 (question), 3.4 (mask) and Theorem A; with False without Theorem A.
# usage: python least_hand.py            PASS if the computed table is the one below and all types of Theorem B with e <= 20 are reached
#        python least_hand.py control    the same with one entry of the table changed, and with one card less in Theorem B; ends with FAIL
import sys
from functools import lru_cache
sys.setrecursionlimit(100000)
control = sys.argv[1:] == ['control']
TABLE2 = {2: [5, 3], 3: [8, 6, 4], 4: [12, 8, 7, 5], 5: [17, 10, 8, 8, 6], 6: [23, 12, 10, 9, 9, 7], 7: [30, 14, 11, 10, 10, 10, 8], 8: [38, 16, 13, 12, 11, 11, 11, 9]}
if control: TABLE2[5][2] = 9

@lru_cache(None)
def S(a, b, eps, kap, base):
    if a < b: a, b = b, a
    if b < 1: return False
    if eps == 0 or kap >= eps + 1: return True
    if base and b >= eps + 1: return True
    if kap >= 2 and S(a, b, eps - kap + 1, 1, base): return True
    for x, y in {(a, b), (b, a)}:
        if y < 2: continue
        for m in range(2, min(x - eps, -(-(eps + 1) // kap)) + 1):  # larger sets than needed for eps + 1 values are never better
            if S(x - m + 1, y, eps - 1, kap, base) and S(x - m + 1, y - 1, eps, min(kap * m, eps + 1), base): return True
    return False

def least(b, e):
    a = 1
    while not S(a, b, e, 1, True): a += 1
    return a

ok = True
for e, printed in TABLE2.items():
    row = [least(b, e) for b in range(2, e + 2)]; ok &= row == printed
    print(f'e = {e}, b = 2 to {e + 1}: least a', *row, '' if row == printed else f'NOT EQUAL to the table: {printed}')
less = 1 if control else 0; missed = []; count = 0
for e in range(1, 21):
    types = [(e * (e + 1) // 2 + 2 - less, 2)]
    for mu in range(2, e + 3):
        t = 1
        while mu ** t < e + 1: t += 1
        types += [((mu - 1) * (e + s - 1) + 2 - less, s + 1) for s in (t, t + 1)]
    count += len(types); missed += [(a, b, e) for a, b in types if not S(a, b, e, 1, False)]
print('Theorem B, e <= 20, without Theorem A:', count, 'types, not reached by the rules:', len(missed))
ok &= not missed
print('PASS' if ok else 'FAIL'); sys.exit(0 if ok else 1)
