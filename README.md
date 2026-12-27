# Canonical Chamberlin-Courant tilings of rectangular single-crossing grids are laminar

Every canonical (best-in-committee) Chamberlin-Courant assignment on a finite rectangular single-crossing grid with strict candidate preferences admits a recursive laminar guillotine dissection that never splits any candidate's voter fiber. Consequently, any feasible optimal assignment under any transitive cost monotone under pointwise rank improvement can be replaced by a feasible laminar optimal assignment at the same committee budget $k$, resolving Conjecture 1 / Conjecture 22 of Constantinescu and Elkind.

The formalization is written in pure Lean 4 `Init` (no Mathlib imports in `SCG.lean`); under Lean 4.37.0-rc1, `#print axioms` reports only `[Classical.choice]`. Finite existence of an initial optimum, equivalence between shortest-path single-crossing on rectangular grid graphs and coordinate-box closure, and the polynomial-time dynamic program analysis are established in the accompanying manuscript.

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.25025676](https://doi.org/10.5281/zenodo.25025676) · [Original Lean 4.33.1 development](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/constantinescu-elkind-scg-laminar-tilings/verify/lean4) · [MIT license](LICENSE)

## Statements

A rectangular subgrid is encoded by `Box` with cell predicate `Box.Has`. A voter preference profile `p : Profile m` is `SingleCrossing` and `Strict` on `B`, an assignment `w : Assignment m` is `Canonical` if every voter receives their best active candidate, `Feasible B k w` bounds the committee size by `k`, and `Laminar w B` is the inductive predicate of recursive full row/column guillotine cuts (`RowCut`/`ColCut`) preserving fibers, as defined in [Challenge.lean](Challenge.lean).

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `scg_canonical_laminar` | Every canonical assignment `w` on a nonempty rectangular single-crossing strict grid `B` satisfies `Laminar w B`. |
| `scg_laminar_optimum` | Given any feasible optimal assignment `w` at budget `k` under a transitive pointwise rank-monotone cost, there exists a feasible, laminar, optimal assignment `z` at the same budget `k`. |

## Local verification

The project pins Lean 4.37.0-rc1 and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8) (the `SCG` library itself uses only pure Lean `Init`). With the dependencies available, run

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=1 nice -n 12 lake build
```

[Challenge.lean](Challenge.lean) leaves the two proofs open for comparison without importing `SCG`. [Solution.lean](Solution.lean) imports the complete [SCG](SCG.lean) library and prints the axiom dependencies of each proof (reporting only `[Classical.choice]`). The [Comparator configuration](comparator-constantinescu-elkind-laminar-tilings.json) permits only `propext`, `Classical.choice`, and `Quot.sound`.
