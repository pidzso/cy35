# Supplementary programs for "Solvable and unsolvable deals in the best-card Russian cards problem"

This folder holds the programs and Lean files of the paper `cy35-best-card.tex`, `cy35-best-card.pdf`. Alice, Bob and an eavesdropper, Eve, hold a, b and e cards of a ranked deck; the type (a,b,e) is solvable if Alice and Bob can learn by public announcements the best card that Eve does not hold and its owner, while Eve can never exclude either owner. With l = ceil(log2(e+1)): Theorem A: (a,b,e) is solvable if a, b >= e+1, in particular (3,2,1) and (4,3,2), with at most 2e+1 announcements if one hand has at least e+2 cards and at most 2e+5 if a = b = e+1. Theorem B: it is also solvable if b >= 2 and a >= e(e+1)/2 + 2, and if mu^t >= e+1, b >= t+1 and a >= (mu-1)(e+t-1) + 2, for example if a >= e+l+1 and b >= l+1. Theorem C: (a,1,e) and (1,b,e) are unsolvable for e >= 1, (2,2,e), (3,2,e) and (2,3,e) are unsolvable for e >= 2, and for given b, e >= 1 some (a,b,e) is solvable if and only if b >= 2. Theorem D: for m players and K = ceil(log2(m(e+1))) one hand of e+K(m-1)+1 cards and other hands of K+1 cards suffice, for e >= 1 and fixed other hands a long first hand suffices if and only if all of them have at least 2 cards, and three hands of e+K+ceil(K/2)+1 cards suffice for m = 3. Proposition 6.4: the least number of announcements is 3 for (3,2,1) and 4 for (2,2,1). Proposition 8.1 is a remark on a published protocol. Three statements rest on the computer: Proposition 6.3 (the types (2,2,2) and (3,2,2)), which Theorem C (ii) uses, the lower bounds and the four announcements for (2,2,1) in Proposition 6.4, and the values in Table 2 with the cells of Figure 1 taken from it. The other statements are proved by hand; for them the programs check the finite tables and run the protocols on small types.

**Requirements.** Python 3.10 or later and Go 1.27 or later; the programs were run with Python 3.14.11 and Go 1.27.5 on a Windows laptop. `two_announcements.py` needs the package python-sat (version 1.9.dev25 in these runs), which provides the solver CaDiCaL 1.5.3; everything else uses the standard libraries only. Run every command from this folder; `go run -C folder .` compiles and runs the program in that folder. Every program is single-threaded (the runs had `GOMAXPROCS=1`) and needs at most 0.6 GB of memory, except the two full runs for (3,2,2), which need up to 3.5 GB and some hours each. These two write a checkpoint file and can be stopped at any time; the same command goes on from the file. A file of another type or of the other program is refused. A damaged file is refused by `closure_sets_a`; `closure_sets_b` cuts it before the first damaged record and computes the rest again, and refuses it if the first line is damaged or if something follows the last record of a finished run. The output goes to the screen. The last line of a program is `PASS` (exit code 0) or `FAIL` (exit code 1; `go run` adds the line `exit status 1`); `lean/gen/check_table.py` ends with the line given in its row. `closure_sets_a` and `closure_sets_b` also end with `NOT FINISHED, run the same command again`, and with a message without `PASS` or `FAIL` if the memory table is full or if the arguments or the checkpoint file are refused. A run passes when its output has the expected text; the exit code alone is not the test. The rows marked "Control" get a false statement, a spoiled protocol or a changed table and must end with `FAIL`.

**Programs for the same statement.** `closure_full` and `closure_orbits` share no code. Both mark the good leaves and then enlarge the marked family pass by pass, as Section 9 of the paper describes. `closure_full` keeps one bit for each of the 2^30 boxes of (2,2,2) and uses no symmetry; `closure_orbits` keeps Bob's sets only up to permutations of the bad cards, tests security and informed hands through other tables, and skips the parts of the family that did not change. `closure_sets_a` and `closure_sets_b` share no code. Both follow Lemma 9.1: for each set Y of hands of Bob, by increasing size, they compute the family S(Y) as binary decision diagrams and keep the part N(Y) (`new(Y)` in the output) that does not come from smaller sets. They differ in the diagrams, in the bounds that remove hands of Alice (single hands; pairs of hands), and in the way S(Y) is put together. Both print for each size the number of hands of Alice that occur, summed over the sets Y (`live hands`), and a digest of these hands for every Y, so equal lines mean equal hands for every Y and the same number of sets Y with N(Y) not empty. `two_announcements.py` uses another method, a SAT solver on the formulation of Section 9. The recursion behind Table 2 is evaluated by three programs that share no code: `check_tables.py`, `least_hand.py` and `run_protocols.py table2`.

## Theorem A

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Table 1 and Section 4.3 (the state <2,2,1>_N); Table 2; Table 3; Figure 1 | the tables and the figure are read from `cy35-best-card.tex`. Tables 1 and 3: all deals of every row are listed, every hand of a player and of Eve is tested, the printed deals are complete, and the sets offered at each step contain all hands that can occur. Table 2: the 35 entries by the recursion of Section 5.2. Figure 1: all 324 cells | `python check_tables.py` | `Table 1 correct`, `Table 3 correct`, `Table 2 correct`, `Figure 1 correct`; `PASS` | 1 s |
| the same | **Control, must fail.** five copies of the source with one changed entry each: two in Table 1, one each in Table 3, Table 2, Figure 1 | `python check_tables.py control` | `changed copies accepted: 0 of 5`; `FAIL` | 1 s |
| Theorem A, protocol and number of announcements; Example 1.1 is the type (3,2,1) | the protocol of Section 4 is run from the definitions for nine types: every hand can speak, both players are informed at every end, both owners remain for every hand of Eve; consecutive statements of one player count as one announcement. All answers are followed, and all questions or, for the two largest types, the first three of each step (the others differ by a permutation of cards) | `python run_protocols.py theorem-a` | nine lines with `correct`; at most 5, 3, 3, 3, 9, 5, 5, 11, 7 announcements for (2,2,1), (3,2,1), (2,3,1), (3,3,1), (3,3,2), (4,3,2), (3,4,2), (4,4,3), (5,4,3), none above the bound; `PASS` | 2 s |
| Theorems A and B | **Control, must fail.** five spoiled protocols: no set N, no mask, a changed set in Section 4.3, no key, too few cards | `python run_protocols.py control` | five lines with `NOT CORRECT`; `spoiled protocols that pass: 0 of 5`; `FAIL` | 1 s |

## Theorem B, Table 2 and Figure 1

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Theorem B (i), (ii); one type of Table 2 | the protocols of Section 5.1 for seven types and the one for (7,4,4), run as for Theorem A | `python run_protocols.py theorem-b` | eight lines with `correct`, none above the bound; `PASS` | 6 s |
| Table 2; Theorem B | second program: the least a for e = 2 to 8, b = 2 to e+1; the 480 smallest types of Theorem B for e <= 20 are reached by Lemmas 3.2 to 3.4 without Theorem A | `python least_hand.py` | for e = 5: `least a 17 10 8 8 6`; `480 types, not reached by the rules: 0`; `PASS` | 1 s |
| the same | **Control, must fail.** 9 instead of 8 in the table for e = 5, b = 4, and one card less in Theorem B | `python least_hand.py control` | `NOT EQUAL to the table`; `not reached by the rules: 28`; `FAIL` | 1 s |
| Table 2 | third program | `python run_protocols.py table2` | seven lines, for e = 5: `least a 17 10 8 8 6`; `PASS` | 1 s |

The first program for Table 2 is `check_tables.py`, above. It also compares Figure 1 with Theorems A, B, C and Table 2 and prints `(9,4,5) by Theorem B: True` and `(8,4,5) by Theorems A, B: False, by the rules: True`.

## Theorem C and Proposition 6.4

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Proposition 6.3, the type (2,2,2), used in Theorem C (ii) | the families F and F' (public and silent stops) for (2,2,2), all 2^30 boxes: the box of all hands is not marked | `go run -C closure_full . 2 unsolvable` | twice `good leaves 194285, marked boxes 198413` and `the box of all hands is not marked: unsolvable`; `PASS` | 292 s |
| the same | second program | `go run -C closure_orbits . 2 2 2 unsolvable` | twice `marked boxes 198413` and `the box of all hands is not marked: unsolvable`; `PASS` | 16 s |
| the same | **Control, must fail.** the same false statement for the solvable type (2,2,1), first program | `go run -C closure_full . 1 unsolvable` | `first marked in pass 4`; `FAIL` | 1 s |
| the same | **Control, must fail.** the same, second program | `go run -C closure_orbits . 2 2 1 unsolvable` | `first marked in pass 4`; `FAIL` | 1 s |
| Proposition 6.3, the type (3,2,2), used in Theorem C (ii) | the family F' (silent stops), which contains F, by induction on the set Y of hands of Bob, one Y for each of the 105535 classes under permutations of the bad cards: the box of all hands is not in F' | `go run -C closure_sets_a . 3 2 2 unsolvable FILE 25` with the full path of a new file for FILE, repeated until the last line is no longer `NOT FINISHED, run the same command again` | 21 lines `size k: ...`; `sizes 1 to 21: orbits 105535, new(Y) not empty 11589`; `the box of all hands is not in F': unsolvable`; `PASS` | 3.3 h, 3.1 GB |
| the same | second program; the lines from `size 1` to `PASS` are equal to those of the first program, digests included | `go run -C closure_sets_b . 3 2 2 unsolvable FILE 25` with another new file, repeated in the same way | the same lines | 10.8 h, 2.9 GB |
| Proposition 6.3, the type (2,2,2), F' | the two programs for (3,2,2) on the smaller type, with the number of marked boxes that `closure_full` and `closure_orbits` find in another way | `go run -C closure_sets_a . 2 2 2 count` and `go run -C closure_sets_b . 2 2 2 count` | 15 lines `size k: ...`; `marked boxes 198413` | 1 s each |
| the programs for (3,2,2) | the solvable type (3,2,1) is found solvable | `go run -C closure_sets_a . 3 2 1 solvable` and `go run -C closure_sets_b . 3 2 1 solvable` | `the box of all hands is in F': solvable`; `PASS` | 1 s each |
| the same | **Control, must fail.** the false statement that (2,2,1) is unsolvable | `go run -C closure_sets_a . 2 2 1 unsolvable` and `go run -C closure_sets_b . 2 2 1 unsolvable` | `the box of all hands is in F': solvable`; `FAIL` | 1 s each |
| Proposition 6.4, (2,2,1) | the box of all hands is marked in the fourth pass and not earlier, for F and for F': four announcements are enough and three are not | `go run -C closure_full . 1 solvable 4` | twice `first marked in pass 4: solvable, least number of announcements 4`; `PASS` | 1 s |
| the same | second program | `go run -C closure_orbits . 2 2 1 solvable 4` | twice `first marked in pass 4`; `PASS` | 1 s |
| Proposition 6.4, (3,2,1) | no solution with two announcements, for both orders of the speakers and both kinds of stops, by a SAT solver; one problem for each class of hands of the first speaker | `python two_announcements.py 3 2 1 impossible` | four lines that end with `two announcements impossible`; `PASS` | 1 s |
| the same | **Control, must fail.** the same statement for (3,3,1), which can be solved with two announcements | `python two_announcements.py 3 3 1 impossible` | four lines that end with `two announcements possible`; `FAIL` | 1 s |
| Proposition 6.4, (3,2,1) | second program: the box of all hands is marked in the third pass and not in the second, where Bob would speak first; F and F' | `go run -C closure_orbits . 3 2 1 solvable 3` | twice `first marked in pass 3`; `PASS` | 217 s |
| the same | the same with the hands exchanged: not marked in the second pass, where the player with three cards would speak first | `go run -C closure_orbits . 2 3 1 solvable 3` | twice `first marked in pass 3`; `PASS` | 207 s |

The three announcements for (3,2,1) are those of Example 1.1, which `run_protocols.py theorem-a` runs. Theorem C (i) and (iii) and Lemmas 6.1 and 6.2 are proved by hand and formalized in Lean. Other small types with at most 20 hands for each player can be tried with `go run -C closure_orbits . a b e unsolvable`.

## Theorem D and Section 7

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Theorem 7.7, from which Theorem D (i), (ii) follow; Lemmas 7.5, 7.6; the protocol of Theorem D (iii) for e = 0 | random plays with a fixed seed on the list of all deals of the types (4,3;1), (7,2;1), (5,2,2;0), (5,3,3;0), (16,2,2;1), (4,4,4;0): every hand can speak, the state is secure after every announcement, Lemma 7.5 holds, and every end is a good leaf | `python many_players.py plays` | six lines with `failures none`; `PASS` | 22 s |
| Theorem D (iii) and the text after Theorem D | the numbers of cards in the proof, over all orders of answers and all choices of the rule, for e = 0 to 8: every question can be asked and every player keeps a card; the least hands 7 and 9 for e = 1, 2 against 9 and 11 in Corollary 7.3 of van Ditmarsch et al.; the types of that corollary satisfy Theorem D (i) (Section 8), for e <= 2000 | `python many_players.py counters` | nine lines with `every move possible: True`; `least hands for e = 1, 2: Theorem D (iii) 7 9 ; Corollary 7.3 9 11`; `PASS` | 1 s |
| the same | **Control, must fail.** one card less in each case | `python many_players.py control` | `failures {'a hand cannot ask': ...}`; nine lines with `every move possible: False`; `controls that pass: 0 of 10`; `FAIL` | 1 s |
| Proposition 7.3 | Table 3, in the row of `check_tables.py` above | `python check_tables.py` | `12 rows, good leaves with complete lists of deals: True`; `Table 3 correct` | 1 s |

## Section 8: the public code protocol

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Proposition 8.1; Example 6.4 of van Ditmarsch et al.; the sentences on the type (3,4,1) | all deals and private choices that fit the runs named in the paper, for (3,4,1), (4,4,1), (4,5,1), (5,6,2), (6,6,2) | `python source_protocol.py runs` | five lines with `owners Alice -> Eve knows the owner`; `after steps 3 and 4 both owners remain in every case: True`; two lines with `owners Bob`; `PASS` | 1 s |
| the changed step 1 | every run for (4,5,1) and (3,6,1), the smallest types to which the change applies, with both endings of the exchange | `python source_protocol.py repair` | four lines with `no run reveals the owner`; `PASS` | 5 s |
| the same | **Control, must fail.** step 1 as printed | `python source_protocol.py repair printed` | `the owner is revealed by`; `FAIL` | 1 s |

## Folders and files

- `cy35-best-card.tex`, `cy35-best-card.pdf`: the paper; `check_tables.py` reads the source.
- `check_tables.py`: Tables 1, 2, 3 and Figure 1.
- `run_protocols.py`: the protocols of Theorems A and B, and Table 2.
- `least_hand.py`: Table 2.
- `closure_full/`, `closure_orbits/`: Propositions 6.3 and 6.4 (Go; `main.go` and `go.mod` in each folder).
- `closure_sets_a/`, `closure_sets_b/`: Proposition 6.3 for (3,2,2) (Go; several files in each folder).
- `two_announcements.py`: Proposition 6.4 for (3,2,1).
- `many_players.py`: the protocols of Section 7.
- `source_protocol.py`: Section 8.
- `lean/`: the Lean files, with their own `README.md`.

## Lean formalization

`lean/BestCard.lean` and `lean/Players.lean` (Lean 4 with Mathlib) define a solvable type by the families F and F' and contain, without any hypothesis that stands for a missing step: Lemmas 3.2, 3.3 and 3.4; Theorems A and B without the numbers of announcements, with Proposition 4.1, Lemma 4.2 and Table 1; Theorem C (i) and (iii); Lemma 6.2; and Proposition 7.2. Not formalized are Proposition 2.2 (the equivalence of protocols and the recursion), the numbers of announcements, Table 2, Theorem C (ii) with Propositions 6.3 and 6.4, Lemma 9.1, Propositions 7.1 and 7.3, Theorem D and Section 8. `lean/README.md` lists the statements, the versions and the commands. `lean/gen/mutate.py` writes copies of the Lean files with one change each, which must fail to compile.

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Table 1 and Section 4.3, as used in `lean/BestCard.lean` | the protocol for the state <2,2,1>_N with the images of the rows of Table 1, without Lean; the program also tests three boxes that are not good leaves (its controls) | `python lean/gen/check_table.py` | `protocol correct: 15 ends, at most 5 announcements`; `three boxes that are no good leaves are rejected` | 1 s |

## Exact arithmetic

All programs use integers and finite sets only; no floating point number occurs in a test. The SAT solver CaDiCaL decides formulas in propositional logic; its answers for (3,2,1) are confirmed by `closure_orbits`, which uses no solver. The random plays in `many_players.py` choose hands and cards at random and test every reached state exactly.
