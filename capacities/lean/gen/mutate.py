# Mutation test: writes copies of the Lean files with one change each. Every copy must fail to
# compile. The Lean files themselves are not touched.
# usage: python mutate.py FOLDER_OF_THE_LEAN_FILES OUTPUT_FOLDER PREFIX
import sys

LE, NE, NOT, SUB, SIGMA = '\u2264', '\u2260', '\u00ac', '\u2286', '\u03c3'
NAT, ALL, IN, CAP, CUP, EX, TO = '\u2115', '\u2200', '\u2208', '\u2229', '\u222a', '\u2203', '\u2192'
PHI, KAPPA, IOTA = '\u03a6', '\u03ba', '\u03b9'
MUTANTS = [
    ('three_values', 'Capacity.lean', 'three values instead of two for hands of 2 and 1 cards of 5',
     'theorem weak_bit_2_1_5 : FullBoxInClosure 2 1 5 2', 'theorem weak_bit_2_1_5 : FullBoxInClosure 2 1 5 3'),
    ('end_value', 'Capacity.lean', 'one value more at the end of the protocol',
     f'(hN : N {LE} (a + b).choose a - b) {{K', f'(hN : N {LE} (a + b).choose a - b + 1) {{K'),
    ('pentagon', 'Capacity.lean', 'one point of the pentagon system moved',
     f'p ({SIGMA} i + 4)', f'p ({SIGMA} i + 3)'),
    ('family', 'SetPairs.lean', 'the sets that contain P instead of the others',
     f'(S.powersetCard a).filter fun T => {NOT} P {SUB} T\n  have hFam',
     f'(S.powersetCard a).filter fun T => P {SUB} T\n  have hFam'),
    ('skew', 'SetPairs.lean', 'the skew system claimed to be a system',
     f'cross : {chr(0x2200)} i k, i < k', f'cross : {chr(0x2200)} i k, i {NE} k'),
    # a statement is changed so that it becomes false
    ('lower_bound', 'Capacity.lean', 'one value more in the lower bound of Theorem A',
     f'(hN : N {LE} (a + b).choose a - min a b) : FullBoxInClosure a b d N',
     f'(hN : N {LE} (a + b).choose a - min a b + 1) : FullBoxInClosure a b d N'),
    ('no_card_left', 'Capacity.lean', 'the upper bound also for a deck without a card left over',
     f'theorem wcap_upper_of_secondPartner {{a b d M N : {NAT}}} (hb : 1 {LE} b) (hd : a + b + 1 {LE} d)',
     f'theorem wcap_upper_of_secondPartner {{a b d M N : {NAT}}} (hb : 1 {LE} b) (hd : a + b {LE} d)'),
    ('equality_case', 'Capacity.lean', 'equal unions for a system with one pair less',
     f'(hN : N = (a + b).choose a) (i k : Fin N) : A i {CUP} B i = A k {CUP} B k',
     f'(hN : N + 1 = (a + b).choose a) (i k : Fin N) : A i {CUP} B i = A k {CUP} B k'),
    ('leaf_bound', 'Capacity.lean', 'every leaf with M values a matching, not only with more than M',
     '(h : SecondPartnerLE a b M) (hN : M < N) (X : Finset (Hand d a))',
     f'(h : SecondPartnerLE a b M) (hN : M {LE} N) (X : Finset (Hand d a))'),
    ('attained_more', 'SetPairs.lean', 'a system with unequal unions and one pair more than the bound',
     f'{EX} (A B : Fin ((a + b).choose a - min a b) {TO} Finset (Fin (a + b + 1))), IsSystem a b A B',
     f'{EX} (A B : Fin ((a + b).choose a - min a b + 1) {TO} Finset (Fin (a + b + 1))), IsSystem a b A B'),
    ('two_cards', 'OneCard.lean', 'hands of one card: a deck of two cards allowed',
     f'(hd : 3 {LE} Fintype.card {KAPPA}) :', f'(hd : 2 {LE} Fintype.card {KAPPA}) :'),
    ('one_player', 'OneCard.lean', 'the structure of a 2-leaf claimed for one player',
     f'(hk : 2 {LE} Fintype.card {IOTA}) {{X : {IOTA} {TO} Finset {KAPPA}}} (hL : IsLeaf 2 X) :',
     f'(hk : 1 {LE} Fintype.card {IOTA}) {{X : {IOTA} {TO} Finset {KAPPA}}} (hL : IsLeaf 2 X) :'),
    ('half', 'Perfect.lean', 'a deck of more than ab cards instead of more than 2ab',
     f'theorem choose_lt_two_mul {{a b d : {NAT}}} (ha : 1 {LE} a) (hb : 1 {LE} b) (hd : 2 * a * b < d)',
     f'theorem choose_lt_two_mul {{a b d : {NAT}}} (ha : 1 {LE} a) (hb : 1 {LE} b) (hd : a * b < d)'),
    ('packing', 'Perfect.lean', 'two blocks may have b common points',
     f"F {NE} F' {TO} (F {CAP} F').card < b) :\n    {PHI}.card * p.choose b {LE} (Fintype.card {KAPPA}).choose b := by",
     f"F {NE} F' {TO} (F {CAP} F').card < b + 1) :\n    {PHI}.card * p.choose b {LE} (Fintype.card {KAPPA}).choose b := by"),
]

src, out, prefix = sys.argv[1:4]
for name, file, what, old, new in MUTANTS:
    s = open(f'{src}/{file}', encoding='utf-8').read()
    assert s.count(old) == 1, (name, s.count(old))
    open(f'{out}/{prefix}{name}.lean', 'w', encoding='utf-8', newline='\n').write(s.replace(old, new))
    print(f'{prefix}{name}.lean: {file}, {what}')
