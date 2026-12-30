# Writes copies of the Lean files with one change each; every copy must fail to compile.
# usage: python mutate.py FOLDER_OF_LEAN_FILES OUTPUT_FOLDER PREFIX
import os, sys
src, out, prefix = sys.argv[1:4]
E = '\u03b5'
LE = '\u2264'
CHANGES = [
    ('BestCard.lean', 'one card of one hand in an end of the five-card protocol',
     '(F1 := {{0, 3}, {0, 4}, {1, 3}, {2, 3}}) (F2 := {{0, 3}, {1, 4}, {2, 4}})',
     '(F1 := {{0, 3}, {0, 4}, {1, 3}, {2, 4}}) (F2 := {{0, 3}, {1, 4}, {2, 4}})'),
    ('BestCard.lean', 'one card of one hand in the second branch of the five-card protocol',
     '(H1 := {{0, 2}, {0, 3}, {2, 3}})', '(H1 := {{0, 2}, {0, 3}, {2, 4}})'),
    ('BestCard.lean', 'a hand of Alice of only e cards in the main theorem',
     'theorem solvable_of_large_hands {a b e : \u2115} (ha : e + 1 ' + LE + ' a)',
     'theorem solvable_of_large_hands {a b e : \u2115} (ha : e ' + LE + ' a)'),
    ('BestCard.lean', 'no card for Eve in the theorem on a hand of one card',
     'theorem one_card_bob {a e : \u2115} (he : 1 ' + LE + ' e)',
     'theorem one_card_bob {a e : \u2115} (he : 0 ' + LE + ' e)'),
    ('Players.lean', 'only two players',
     '(hm : 3 ' + LE + ' m)', '(hm : 2 ' + LE + ' m)'),
    ('Players.lean', 'two cards for the second player',
     '(hpq : p \u2260 q) (hp : h p = 1) (hq : h q = 1) : \u00ac SilentSolvable',
     '(hpq : p \u2260 q) (hp : h p = 1) (hq : h q = 2) : \u00ac SilentSolvable'),
]
for i, (name, what, old, new) in enumerate(CHANGES, 1):
    with open(os.path.join(src, name), encoding='utf-8') as f:
        text = f.read()
    assert text.count(old) == 1, (name, old, text.count(old))
    path = os.path.join(out, '%sM%d.lean' % (prefix, i))
    with open(path, 'w', encoding='utf-8', newline='\n') as f:
        f.write(text.replace(old, new))
    print('M%d: %s: %s' % (i, name, what))
