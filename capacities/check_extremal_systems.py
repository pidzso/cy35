# Checks the systems in data/extremal_systems.txt from their points alone (Remark 6.3): sizes, intersections, unequal
# unions, number of pairs, number of points. That the list is complete and without repetition is checked by the
# programs in set_pairs_a and set_pairs_b.
# usage: python check_extremal_systems.py [control]      control: one point of the first pair of each system is changed
import sys
from math import comb

control = sys.argv[1:] == ['control']
ok = True
count = {}
for line in open('data/extremal_systems.txt'):
    if line[0] == '#':
        continue
    head, tail = line.split(':')
    a, b = map(int, head.split())
    pairs = [tuple(frozenset(map(int, S.split(','))) for S in p.split('|')) for p in tail.split()]
    if control:
        A, B = pairs[0]
        pairs[0] = (A - {min(A)} | {99}, B)
    sizes = all(len(A) == a and len(B) == b for A, B in pairs)
    system = all((not pairs[i][0] & pairs[l][1]) == (i == l) for i in range(len(pairs)) for l in range(len(pairs)))
    points = len(frozenset().union(*[A | B for A, B in pairs]))
    unions = len({A | B for A, B in pairs})
    bound = comb(a + b, a) - min(a, b) + ((a, b) == (2, 2))    # the pentagon is the exception in Theorem B
    good = sizes and system and unions > 1 and len(pairs) == bound and points == a + b + 1
    print(f'type ({a},{b}): {len(pairs)} pairs on {points} points, {unions} different unions; set-pair system: '
          f'{sizes and system}; largest number of pairs {bound}: {len(pairs) == bound}')
    ok = ok and good
    count[a, b] = count.get((a, b), 0) + 1
print('number of systems in the file:', ', '.join(f'type {t}: {n}' for t, n in count.items()))
ok = ok and count == {(2, 2): 1, (3, 2): 2, (4, 2): 1}    # the numbers of Remark 6.3
print('PASS' if ok else 'FAIL')
sys.exit(0 if ok else 1)
