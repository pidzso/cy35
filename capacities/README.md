# Supplementary programs for "Weak and perfect capacities of a deal of cards, and a stability theorem for set pairs"

This folder holds the programs, data and Lean files of the paper `cy35-capacities.tex`, `cy35-capacities.pdf`. Two players hold disjoint random hands of a and b cards of a deck of d cards and create a secret key in public; the weak capacity wcap(a,b;d) is the largest number of values of a key of which an eavesdropper can never rule out a value, and for the perfect capacity pcap(a,b;d) all values stay equally likely. Theorem A: wcap(a,b;a+b) = C(a+b,a) and wcap(a,b;d) = C(a+b,a) - min(a,b) for every d >= a+b+1. Theorem B: a set-pair system of type (a,b) whose unions are not all equal has at most C(a+b,a) - min(a,b) pairs, except for the pentagon system with a = b = 2 and 5 pairs, and the bound is attained for (a,b) != (1,1). Theorem C: pcap(a,b;d) = 1 < wcap(a,b;d) for d > 2ab and max(a,b) >= 2, and the smallest deck for which the two capacities of a signature differ has 5 cards. Theorem D: pi(d,d-a,b) and pi(d,d-b,a) are lower bounds and floor(C(d,b)/C(d-a,b)) is an upper bound for pcap(a,b;d), where pi(d,p,b) is the largest number of p-subsets of a d-set no two of which have b common elements. Theorem 8.1: hands of one card each have weak capacity 1, except (1,1;2). These statements are proved by hand; the programs confirm small cases of Theorem A, the protocols and the values in Lemma 5.3. Three statements rest on the computer: Proposition 8.2 (the nine weak capacities in Table 2), the numbers of extremal systems of types (3,2) and (4,2) in Remark 6.3, and the bound wcap(2,1,1;4) <= 2 (the first entry of Table 2), which the proof of the last part of Theorem C uses.

**Requirements.** Python 3.10 or later and Go 1.27 or later, standard libraries only; the programs were run with Python 3.14.11 and Go 1.27.5 on a Windows laptop. Run every command from this folder; `go run -C folder .` compiles and runs the program in that folder. Every program is single-threaded (the Go runs had `GOMAXPROCS=1` and `GOMEMLIMIT=1260MiB`). With this setting `weak_capacity_a` used at most 1.3 GB of memory and `weak_capacity_b` 0.8 GB; the other programs used less than 0.5 GB. The output goes to the screen. The last line of a program is `PASS` (exit code 0) or `FAIL` (exit code 1; `go run` adds the line `exit status 1`). A run passes when its output has the expected text; the exit code alone is not the test. The rows marked "Control" get a false statement, a spoiled protocol or a changed system and must end with `FAIL`.

**Two programs for one statement.** `weak_capacity_a` and `weak_capacity_b` share no code, nor do `set_pairs_a` and `set_pairs_b`. The two programs of a pair use the same method, described in Section 9 of the paper, with different data structures. `weak_capacity_a` keeps the sets of hands of all players except the first only up to permutations of the deck, `weak_capacity_b` those of the first player; they also represent the permutations and count the components in different ways. `set_pairs_a` stores a system by its points and adds a pair by choosing numbers of points in classes of equal points, `set_pairs_b` stores the pairs and lists the subsets of the points; their canonical forms refine the pairs in different ways.

## Proposition 8.2 and Table 2: weak capacities for three and four players

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Proposition 8.2, Table 2; the first entry is the bound used in Theorem C | for each entry w the full box is in F_w (if w >= 2) and not in F_(w+1) | `go run -C weak_capacity_a . table` | `wcap(2,1,1;4) = 2: true`, `wcap(2,1,1;5) = 1: true`, `wcap(2,1,1;6) = 1: true`, `wcap(3,1,1;5) = 3: true`, `wcap(3,1,1;6) = 2: true`, `wcap(2,1,1,1;5) = 2: true`, `wcap(2,1,1,1;6) = 1: true`, `wcap(2,2,1;5) = 3: true`, `wcap(2,2,1;6) = 3: true`; `F_3: 166985728 boxes, 5746853 of them in F_3` and `F_4: 166985728 boxes, 5710258 of them in F_4` for (2,2,1;6); `PASS` | 49 s |
| the same | second program | `go run -C weak_capacity_b . table` | after the lines `hands [2 1 1], deck 4`, `[2 1 1], deck 5`, `[2 1 1], deck 6`, `[3 1 1], deck 5`, `[3 1 1], deck 6`, `[2 1 1 1], deck 5`, `[2 1 1 1], deck 6`, `[2 2 1], deck 5`, `[2 2 1], deck 6`: `yes, the weak capacity is` 2, 1, 1, 3, 2, 2, 1, 3, 3; `156 classes of Y, 2097152 masks Z` for (2,2,1;6), together 327155712 boxes; `PASS` | 108 s |
| the same | **Control, must fail.** the false statement wcap(2,2,1;5) = 4 | `go run -C weak_capacity_a . 4 5 2 2 1` | `wcap(2,2,1;5) = 4: false`; `FAIL` | 1 s |
| the same | **Control, must fail.** second program, the same false statement | `go run -C weak_capacity_b . 4 5 2 2 1` | `NO, the weak capacity is not 4`; `FAIL` | 1 s |

Other small signatures can be tried with `go run -C weak_capacity_a . w d s1 ... sk`, which tests whether wcap(s1,...,sk;d) = w. The program takes at most 20 hands of the first player and at most 21 hands of the others together.

## Theorem A: weak capacity for two players

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Theorem A | the values for (2,2;5), (2,2;6), (3,1;6), (3,2;6), from the family F_N and without the proof | `go run -C weak_capacity_a . theorem-a` | `wcap(2,2;5) = 4: true`, `wcap(2,2;6) = 4: true`, `wcap(3,1;6) = 3: true`, `wcap(3,2;6) = 8: true`; `PASS` | 24 s |
| Theorem A | second program | `go run -C weak_capacity_b . theorem-a` | `yes, the weak capacity is` 4, 4, 3, 8; `PASS` | 27 s |
| Section 3.2, lower bound; Example 1.1; Figure 1 | the protocol for eleven signatures with d <= 7, all conversations and all choices: both players know the key, all C(a+b,a) - min(a,b) values are possible, 2(d-a-b) messages; for (2,1;5) the deals of Figure 1 and the probability in Example 1.1 | `python weak_protocol.py` | eleven lines that end with `OK`; `before the last message: 13 deals`; `after the last message: 7 deals`; `probability of the answer no: 30/31`; `PASS` | 1 s |
| the same | **Control, must fail.** three protocols in which Alice breaks one rule for her choices | `python weak_protocol.py control` | three lines that end with `FAILS`; `spoiled protocols that pass: 0`; `FAIL` | 1 s |

## Theorem B and Remark 6.3: set-pair systems

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Theorem B for the types (2,1), (3,1), (4,1), (5,1), (2,2), (3,2), (4,2); Remark 6.3 | all systems with unequal unions, on any ground set, up to isomorphism; the largest ones are printed and, for a, b >= 2, compared with `data/extremal_systems.txt` | `go run -C set_pairs_a . all` | `largest number of pairs: 2, attained by 1 systems`, then 3 and 2, 4 and 4, 5 and 6, 5 and 1, 8 and 2, 13 and 1; three times `the same systems as in data/extremal_systems.txt: true`; `PASS` | 112 s |
| the same | second program; the largest systems are also checked against the definition | `go run -C set_pairs_b . all` | `at most 2 pairs, 1 systems with 2 pairs, all valid: true`, then 3 and 2, 4 and 4, 5 and 6, 5 and 1, 8 and 2, 13 and 1; three times `data/extremal_systems.txt has exactly these systems: true`; `PASS` | 53 s |
| the same | **Control, must fail.** type (3,2) with equal unions allowed: the full system with 10 pairs appears | `go run -C set_pairs_a . 3 2 8 2 equal` | `largest number of pairs: 10, attained by 1 systems`; `expected 8 pairs and 2 systems: false`; `FAIL` | 1 s |
| the same | **Control, must fail.** second program, the same | `go run -C set_pairs_b . 3 2 8 2 equal` | `at most 10 pairs, 1 systems with 10 pairs`; `as expected (8, 2): false`; `FAIL` | 1 s |
| Remark 6.3 | the extremal systems themselves, from their points alone: set-pair systems with unequal unions, 5 pairs on 5 points for (2,2), 8 pairs on 6 points twice for (3,2), 13 pairs on 7 points for (4,2); 1, 2 and 1 systems in the file | `python check_extremal_systems.py` | `type (2,2): 5 pairs on 5 points`, two lines `type (3,2): 8 pairs on 6 points`, `type (4,2): 13 pairs on 7 points`, each with `set-pair system: True`; `PASS` | 1 s |
| Remark 6.3 | **Control, must fail.** the same systems with one point of the first pair changed | `python check_extremal_systems.py control` | four lines with `set-pair system: False`; `FAIL` | 1 s |
| Lemma 5.3 | D(t) = t - f_a(t) - f_b(t) for all a >= b >= 1 with a + b <= 15 and all t; f_c is computed from the list of sets and from Lemma 5.1 | `python lemma_5_3.py` | `a = 3, b = 3: ... = (4, 2) (10, 2) (16, 2)` and such lines for a = b = 2, 4, 5, 6, 7 with the exceptions of the lemma; `the two computations of f_c agree: True`; `values D(t) checked: 35161, against the statement: 0`; `PASS` | 1 s |
| Lemma 5.3 | **Control, must fail.** the statement without its exceptions | `python lemma_5_3.py control` | `against the statement without its exceptions: 12`; `FAIL` | 1 s |

Both programs print the number of systems for every number of pairs. For the seven types these numbers are 1; 2, 2; 3, 7, 4; 4, 15, 22, 6; 4, 15, 8, 1; 8, 101, 553, 836, 333, 57, 2; and 12, 380, 11833, 158547, 625048, 762369, 335246, 60089, 7365, 505, 17, 1. They must agree between the two programs. They are the test of the canonical forms and of the step that adds a pair: a program with a wrong canonical form or with a missing way of adding a pair can still print the lines of the column "Expected output".

For b = 1 the numbers 1, 2, 4, 6 are the numbers of partitions of a = 2, 3, 4, 5 into at least two parts, as Remark 6.3 says.

## Theorem C

The programs of Table 2 give wcap(2,1,1;4) <= 2 (first section). The rest of the proof is by hand; the row of `perfect_protocol.py` below shows 1 as upper bound for pcap(2,1;5) and 2 as value of wcap(2,1;5).

## Theorem D and Table 1: perfect capacity for two players

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Table 1, Theorem D | the first row by the formula of Theorem A; the bounds in the second row with exhaustively computed numbers pi, among them pi(5,3,2) = 2, pi(6,3,2) = 4, pi(6,4,2) = 1 | `python perfect_protocol.py` | seven lines with `as printed: True`, for example `(3,2;6): wcap 8; pi(6,3,2) = 4, pi(6,4,3) = 3; 4 <= pcap <= 5; as printed: True`; `PASS` | 3 s |
| Proof of Theorem D (lower bound) | the same command: the protocol for (3,1;5), (2,2;5), (3,2;6), (4,2;7), (4,3;8) with 2, 2, 4, 7, 14 blocks, over all permutations of the deck: Bob knows the key, and the key is uniform given the announcement | `python perfect_protocol.py` | five lines `Bob knows the key: True; key uniform given the announcement: True` | 3 s |
| the same | **Control, must fail.** (2,2;5) with two blocks that have two common cards (this spoils only "Bob knows the key") | `python perfect_protocol.py control` | `Bob knows the key: False`; `FAIL` | 1 s |

For (2,2;6) the program gives 1 <= pcap <= 2. The value 2 in Table 1 uses the perfect bit of Fischer, Paterson and Rackoff, which the paper cites.

## Folders and files

- `cy35-capacities.tex`, `cy35-capacities.pdf`: the paper.
- `weak_capacity_a/`, `weak_capacity_b/`: Table 2 and Theorem A (Go; `main.go` and `go.mod` in each folder).
- `set_pairs_a/`, `set_pairs_b/`: the enumeration of set-pair systems (Go; `main.go` and `go.mod` in each folder).
- `weak_protocol.py`, `perfect_protocol.py`: the protocols of Sections 3 and 7; Example 1.1, Figure 1 and Table 1.
- `lemma_5_3.py`: the values in Lemma 5.3.
- `check_extremal_systems.py`: check of the systems in the data file.
- `data/extremal_systems.txt`: the extremal systems of Remark 6.3 for the types (2,2), (3,2), (4,2), one system per line.
- `lean/`: the Lean files, with their own `README.md`.

## Lean formalization

`lean/Capacity.lean` and `lean/SetPairs.lean` (Lean 4 with Mathlib) contain, in terms of the family F_N: Lemma 3.1; the lower bound in Theorem A for all a, b, d; the value for d = a+b; the upper bound for min(a,b) = 1; the upper bound for all a, b with the first part of Theorem B as a hypothesis; the system of Section 5.1; Proposition 6.1 with Bollobas' inequality; the example of Remark 6.2; and the list of the systems with b = 1 of Remark 6.3. `lean/OneCard.lean` contains Theorem 8.1 in terms of F_2 (k >= 2 players with one card each, d >= k and d >= 3 cards: the full box is not in F_2). `lean/Perfect.lean` contains the counting of Theorems C and D: floor(C(d,b)/C(d-a,b)) = 1 for d > 2ab, pi(d,p,b) <= C(d,b)/C(p,b), pi(d,p,1) = floor(d/p), and the number of blocks of a Steiner system. The first part of Theorem B for min(a,b) >= 2, Proposition 2.2, the inequality for skew systems in Remark 6.2, and the protocols and the upper bound for perfect keys are not formalized. `lean/README.md` lists the statements, the versions and the commands. The explicit objects of the Lean files are checked without Lean by `python lean/gen/check_small.py`, which prints a line for the systems, one for the pentagon and seven lines `protocol (a,b;d): ... leaves, each with at least ... components` (2 s). The number of components in these lines is C(a+b,a) - b, so the line for (1,2;5) tests the derivation for a < b with one component only.

## Exact arithmetic

All programs use integers and finite sets only, and fractions in Example 1.1. No floating point number occurs. The canonical forms in `set_pairs_a` and `set_pairs_b` use 64-bit hash values to order the pairs before branching; a collision of hash values never leads to a wrong canonical form, because the set of orders that are reached depends only on the isomorphism class and every order that is reached is compared in full. In `set_pairs_b` a collision can only lead to more branching. In `set_pairs_a` it can also keep the search from ending, if the new colour of a pair collides with the colour of its class; this did not happen, as the runs ended.
