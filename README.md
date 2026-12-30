# Secrets from a deal of cards

This repository holds two papers by Balazs Pejo with their programs and Lean files. In both, cards of a known deck are dealt to players who talk in public, and an eavesdropper must not learn a secret with certainty. The papers cite each other, and each one can be read on its own.

| Folder | Paper | Subject |
|---|---|---|
| `best-card` | `best-card/cy35-best-card.pdf`, "Solvable and unsolvable deals in the best-card Russian cards problem" | the players want to learn who holds the best card that the eavesdropper does not hold; for which hand sizes this is possible |
| `capacities` | `capacities/cy35-capacities.pdf`, "Weak and perfect capacities of a deal of cards, and a stability theorem for set pairs" | the players want to agree on any secret value; how many values are possible, with an extremal theorem on pairs of sets |

Each folder has its own `README.md`, which lists the command, the expected output and the run time for every computed statement of its paper, and a folder `lean` with the Lean 4 formalization of part of the results. Run the commands of a paper from its folder. No program of one folder uses a file of the other.

## License

The programs and the Lean files are under the MIT license (`LICENSE`). The papers are not covered by it.
