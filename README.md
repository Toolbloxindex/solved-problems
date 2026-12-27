# Quasisymmetric power-sum expansions and composition symmetry for interval and Dyck graphs

This formalization proves Conjectures 11.1, 11.3, and 11.4 of Michele D'Adderio, Roberto Riccardi, and Viola Siconolfi (*Chromatic functions, interval orders and increasing forests*, *Combinatorial Theory* 5 (2025), no. 1). It generalizes Conjectures 11.4 and 11.1 to all naturally labelled co-comparability graphs, gives two independent first-principles proofs of Conjecture 11.3 on all Dyck graphs (via Shareshian-Wachs symmetry and via the Abreu-Nigro modular law), recovers Athanasiadis's power-sum formula, and certifies sharpness on minimal counterexamples.

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.25075825](https://doi.org/10.5281/zenodo.25075825) · [Original Lean 4.33.1 development](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/dadderio-riccardi-siconolfi-dyck/verify/lean4) · [MIT license](LICENSE)

## Statements

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `dadderio_conj_11_4_cocomp` | Theorem 1 (Conjecture 11.4): type-1 quasisymmetric power-sum (`Psi_alpha`) expansion of `omega R_{G, S}[X]` for every naturally labelled co-comparability graph `G` (`n >= 1`) and edge subset `S`. |
| `dadderio_conj_11_1_cocomp` | Corollary 2 (Conjecture 11.1): `Psi_alpha` expansion of the chromatic quasisymmetric function `omega chi_G[X; q]` for every naturally labelled co-comparability graph `G` (`n >= 1`). |
| `dadderio_conj_11_3_dyck` | Theorems 3-4 (Conjecture 11.3): composition symmetry `N_{G, alpha}(q) = N_{G, lambda(alpha)}(q)` for every Dyck graph `G` and composition `alpha`. |
| `dadderio_athanasiadis_power_sum_formula` | Athanasiadis's power-sum expansion of `omega chi_G[X; q]` in the symmetric power-sum basis `p_lambda` for every Dyck graph `G` (`n >= 1`). |
| `dadderio_sharpness` | Examples 5.1-5.2: existence of a 4-vertex interval non-Dyck graph failing Conjecture 11.3 and a 3-vertex non-co-comparability graph failing both Conjectures 11.1 and 11.4. |

## Local verification

The project pins Lean 4.37.0-rc1 and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With the dependencies available, run:

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=1 nice -n 12 lake build
```

[Challenge.lean](Challenge.lean) imports only Mathlib and leaves the five main proofs open for comparison. [Solution.lean](Solution.lean) imports the complete [DAdderioDyck](DAdderioDyck.lean) library and prints the axiom dependencies of each proof. The [Comparator configuration](comparator-dadderio-riccardi-siconolfi-dyck.json) permits only `propext`, `Classical.choice` and `Quot.sound`.
