# An infinite family of solvable counterexamples to Moreto's global picky conjectures

We construct infinitely many pairwise non-isomorphic finite solvable groups $G_m = (E_m \rtimes Q_8)^3 \rtimes C_3$ (for every odd $m \ge 1$) of order $3(8 \cdot 3^{2m+1})^3$, each with a non-normal Sylow 2-subgroup $P_m$ of order $512$ and three distinct picky 2-elements $x_0, x_1, x_2 \in P_m$. The number of complex irreducible characters nonzero on at least one of the three elements is $1{,}100$ in $G_m$ and $1{,}148$ in $N_{G_m}(P_m)$, while the counts agree identically on every proper subset ($0$, $932$, and $1{,}040$ for sizes $0$, $1$, and $2$). This disproves Conjectures 2.4 and 2.5 in Alexander Moreto's *Alperin's Main Problem of Block Theory* (`arXiv:2605.11988v3`) already within the class of finite solvable groups.

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.24988132](https://doi.org/10.5281/zenodo.24988132) · [Original Lean 4.33.1 development](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/moreto-picky-elements-mckay/verify/lean4) · [MIT license](LICENSE)

## Statements

For a finite group $G$, prime $p$, Sylow $p$-subgroup $P$, and subset $X \subseteq P$ of picky $p$-elements (elements whose unique containing Sylow $p$-subgroup is $P$), let $\operatorname{Irr}_X(G) = \{\chi \in \operatorname{Irr}(G) : \exists x \in X,\; \chi(x) \ne 0\}$.

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `moreto_not_conjecture24_solvable` | Disproof of Moreto's Conjecture 2.4 for finite solvable groups (`¬ MoretoConjecture24_solvable`). |
| `moreto_not_conjecture24` | Disproof of Moreto's Conjecture 2.4 for general finite groups (`¬ MoretoConjecture24`). |
| `moreto_not_conjecture25` | Disproof of Moreto's Conjecture 2.5 (`¬ MoretoConjecture25`). |
| `moreto_infinite_solvable_counterexamples` | Existence of infinitely many pairwise non-isomorphic finite solvable groups $G_k$ ($m = 2k+1$) of order $3(8\cdot 3^{2m+1})^3$, non-normal Sylow 2-subgroup $P$ of order $512$, normalizer order $41{,}472$, and three distinct picky 2-elements with exact counts `0, 932, 1040, 1100` in $G_k$ versus `0, 932, 1040, 1148` in $N_{G_k}(P)$. |
| `moreto_smallest_solvable_counterexample` | Concrete smallest counterexample ($m = 1$) of order $30{,}233{,}088$, $|P| = 512$, $|N_G(P)| = 41{,}472$, with $|\operatorname{Irr}_X(G)| = 1{,}100$ versus $|\operatorname{Irr}_X(N_G(P))| = 1{,}148$. |

All irreducible characters are constructed constructively as orthonormal complex matrix representations in [FactorChars.lean](MoretoPicky/FactorChars.lean) and [WreathChars.lean](MoretoPicky/WreathChars.lean), certified complete via exact sum-of-squares exhaustion $\sum d^2 = |G|$ in [Defs.lean](MoretoPicky/Defs.lean), and assembled in [MainTheorem.lean](MoretoPicky/MainTheorem.lean).

## Local verification

The project pins Lean 4.37.0-rc1 and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With dependencies available, run:

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=2 lake build Challenge Solution
lake comparator --config=comparator-moreto-picky-elements-mckay.json --inadvisably-no-sandbox
```

[Challenge.lean](Challenge.lean) imports only Mathlib and exposes only the standard character-theoretic definitions and the five theorem statements. [Solution.lean](Solution.lean) imports [MoretoPicky](MoretoPicky.lean) and verifies that all five proofs depend strictly on `[propext, Classical.choice, Quot.sound]`.
