# The exact two-body Pauli sector-length region of three-qubit states

Every three-qubit density matrix $\rho$ of arbitrary rank has two-body Pauli correlation matrices $T_{AB}, T_{BC}, T_{CA} \in \mathbb{R}^{3\times 3}$ whose Frobenius norms $(a, b, c) = (\|T_{AB}\|_F, \|T_{BC}\|_F, \|T_{CA}\|_F)$ satisfy $a, b, c \ge 0$, $a^2 + b^2 + c^2 \le 3$, and the three sharp inequalities $a + b - c \le \sqrt{3}$, $a + c - b \le \sqrt{3}$, and $b + c - a \le \sqrt{3}$. Conversely, every triple $(a, b, c) \in \mathbb{R}^3$ satisfying these inequalities is attained by an explicit three-qubit density matrix.

This formalization settles Conjecture 1 (Conjecture 3 in arXiv v1) of Shravan, Morelli, Gühne, and Imai (*Phys. Rev. A* 110, 062419, 2024; `arXiv:2309.09549v1`) for general three-qubit states of every rank.

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.25009613](https://doi.org/10.5281/zenodo.25009613) · [Original Lean 4.33.1 development](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/three-qubit-two-body-sector-lengths/verify/lean4) · [MIT license](LICENSE)

## Statements

Definitions of three-qubit density matrices (`IsDensityMatrix`), Pauli strings (`pauli3`), two-body correlation matrices (`corrAB`, `corrBC`, `corrCA`), Frobenius norms (`frobNorm`), and the sector-length triple (`sectorLengths`) are given in [Challenge.lean](Challenge.lean).

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `three_qubit_sector_length_necessity` | Every three-qubit density matrix $\rho$ satisfies $a, b, c \ge 0$, $a^2 + b^2 + c^2 \le 3$, and $a + b - c \le \sqrt{3}$, $a + c - b \le \sqrt{3}$, $b + c - a \le \sqrt{3}$. |
| `three_qubit_sector_length_sufficiency` | Every real triple $(a, b, c)$ satisfying those inequalities is attained by a three-qubit density matrix $\rho$ with `sectorLengths ρ = (a, b, c)`. |
| `three_qubit_sector_length_region_iff` | Exact if-and-only-if characterization of the attainable two-body Pauli sector-length region for arbitrary three-qubit density matrices. |

The self-contained proof library lives in [ShravanMorelli](ShravanMorelli.lean): [BlochCore.lean](ShravanMorelli/BlochCore.lean) develops Pauli Parseval identities, partial traces, cyclic permutations, and antiunitary spin reversal; [PureStates.lean](ShravanMorelli/PureStates.lean) proves the pure-state purity identities, the Higuchi-Sudbery-Szulc marginal polygon inequality, and the pure-state signed bounds; [MixedStates.lean](ShravanMorelli/MixedStates.lean) constructs the Kramers-paired spectral decomposition and proves necessity for all mixed states; [Attainment.lean](ShravanMorelli/Attainment.lean) constructs explicit witnessing states across the spherical boundary, planar facets, and interior; [MainTheorem.lean](ShravanMorelli/MainTheorem.lean) assembles Theorem 1.

## Local verification

The project pins Lean 4.37.0-rc1 and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With dependencies available, run:

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=2 lake build Challenge Solution
lake comparator --config=comparator-three-qubit-two-body-sector-lengths.json --inadvisably-no-sandbox
```

[Challenge.lean](Challenge.lean) imports only Mathlib and leaves the three theorem proofs open for comparison. [Solution.lean](Solution.lean) imports [ShravanMorelli](ShravanMorelli.lean) and prints the axiom dependencies of each proved theorem. The [Comparator configuration](comparator-three-qubit-two-body-sector-lengths.json) permits only `propext`, `Classical.choice`, and `Quot.sound`.
