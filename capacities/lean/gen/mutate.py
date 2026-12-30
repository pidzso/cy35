# Mutation test: writes copies of the Lean files with one change each. Every copy must fail to
# compile. The Lean files themselves are not touched.
# usage: python mutate.py FOLDER_OF_THE_LEAN_FILES OUTPUT_FOLDER PREFIX
import sys

LE, NE, NOT, SUB, SIGMA = '\u2264', '\u2260', '\u00ac', '\u2286', '\u03c3'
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
]

src, out, prefix = sys.argv[1:4]
for name, file, what, old, new in MUTANTS:
    s = open(f'{src}/{file}', encoding='utf-8').read()
    assert s.count(old) == 1, (name, s.count(old))
    open(f'{out}/{prefix}{name}.lean', 'w', encoding='utf-8', newline='\n').write(s.replace(old, new))
    print(f'{prefix}{name}.lean: {file}, {what}')
