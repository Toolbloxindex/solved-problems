# Lean 4 Verification Report: Dairyko et al. (2017) Von Neumann and Renyi Graph Entropies

## 1. Executive Summary

This standalone Lean 4.33.1 formalization (`DairykoEntropy`) provides a complete, machine-checked, zero-`sorry`, zero-warning proof from first principles of the audited theorems resolving **Conjectures 1.2, 1.3, and 3.3** of:

> M. Dairyko, L. Hogben, J. C.-H. Lin, J. Lockhart, D. Roberson, S. Severini, and M. Young,
> *"Note on von Neumann and Renyi entropies of a graph"*,
> *Linear Algebra and its Applications* **521** (2017), 240-253,
> `doi:10.1016/j.laa.2017.01.037`, `arXiv:1609.00420`.

(Bibliographic note verified against Crossref and arXiv: `arXiv:1610.09334` is an unrelated computer-vision paper by Baek et al.; the Dairyko et al. preprint is `arXiv:1609.00420`.)

Every underlying spectral, variational, and combinatorial theorem is proved completely from scratch inside Lean 4 without axiomatizing any literature result:

1. **Core Entropy & Spectral Definitions (`DairykoEntropy/Basic.lean`):** Defines `vonNeumannEntropy`, `renyiEntropy`, `minEntropy`, `binaryEntropy`, sorted Laplacian eigenvalues `lapEig`, positive eigenvalues `lapEigPos`, normalized spectrum `rhoEig`, `graphVNEntropy`, `graphRenyiEntropy`, `graphMinEntropy`, Anderson-Morley (`lapEig_le_card`), exact spectra of `starGraph n` and `pineappleGraph k r`, and **Conjecture 3.3 at `alpha = inf`** (`graphMinEntropy_ge_star`, with equality iff `G ≃g starGraph n`).
2. **Stieltjes Master Theorem (`DairykoEntropy/StieltjesMaster.lean`):** Proves `euler_beta_Ioi` via `Complex.Gamma_mul_Gamma_eq_betaIntegral` + Euler reflection, exact Stieltjes identities across `(0, 1)`, `= 1`, and `(1, 2)`, Newton's identity `two_mul_lapCoeff_two`, and **Theorem 1** (`theorem1_laplacian_coeff_stieltjes` on `(0, 2]`).
3. **Conjecture 3.3 on `[2, inf)` (`DairykoEntropy/SimplexBall.lean`):** Proves Dairyko Theorem 3.8 from scratch (`tr2_le_star_and_eq_iff` via spanning-tree edge induction), strict simplex-ball `l_alpha` maximization (`simplexBall_max_rpow` via explicit 3D circle perturbations), and **Theorem 3** (`theorem3_conjecture3_3_ge_two` for all connected graphs on `[2, inf)` with equality iff `G ≃g starGraph n`).
4. **Kirchhoff Matrix-Tree & Sparse Bounds (`DairykoEntropy/MatrixTree.lean`):** Proves Cauchy-Binet (`cauchy_binet_gram`), Kirchhoff's Matrix-Tree Theorem (`kirchhoff_matrix_tree`: `prod lapEigPos = n * spanningTreeCount`), and sharp lower bounds `spanningTreeCount_tree` (`= 1`), `spanningTreeCount_unicyclic` (`>= 3`), and `spanningTreeCount_bicyclic` (`>= 8`).
5. **Kirchhoff Variational Criterion (`DairykoEntropy/KirchhoffVariational.lean`):** Proves **Theorem 4** (`theorem4_kirchhoff_variational`: any connected graph satisfying `tau(G) >= (m / (n - 1))^(n - 1)` satisfies `H_alpha(G) >= H_alpha(K_{1, n-1})` for EVERY `alpha > 0`, with equality iff `G ≃g starGraph n`), plus unconditional corollaries for all trees (`cor_trees_star_min`), unicyclic graphs (`cor_unicyclic_star_min`), and bicyclic graphs (`cor_bicyclic_star_min`, `n >= 4`).
6. **Sharp `(0, 1)` Phase-Transition Disproof (`DairykoEntropy/PineappleDisproof.lean`):** Proves the `alpha -> 0+` derivative criterion (`small_alpha_beats_star_of_kirchhoff_lt`), Cayley tree count `spanningTreeCount_pineapple` (`k^(k-2)`), concrete `n = 13` counterexamples (`pineapple_n13_counterexamples`: `Pin(6, 7)`, `Pin(5, 8)`, `Pin(7, 6)`), and the full open-interval disproof `pineapple_refutes_open_unit_interval` for EVERY `alpha in (0, 1)`.
7. **Rank-One Stieltjes Formulas & Proposition 4.1 (`DairykoEntropy/RankOneUpdate.lean`):** Proves the Matrix Determinant Lemma (`matrix_determinant_lemma_addEdge`), **Theorem 5** exact rank-one Stieltjes update formulas for `alpha in (0, 1)` (`theorem5_rankOne_lt_one`), `alpha = 1` exact Holevo deficit (`theorem5_rankOne_holevo_one`), and `alpha in (1, 2)` (`theorem5_rankOne_gt_one`), plus Dairyko et al. Proposition 4.1 (`proposition4_1_K23_addEdge`: `S(K_{2, 3} + e) < S(K_{2, 3})`).
8. **Forest Matching Polynomials & Subdivision Identity (`DairykoEntropy/ForestMatching.lean`):** Proves leaf-peeling `charpoly_adjMatrix_forest` (`charpoly(A(F)) = matchingPoly F`), acyclicity of `subdivGraph`, bipartite sign similarity `Q(T) ~ L(T)`, and Schur-complement identity `lapCoeff_tree_eq_matchingCount_subdiv` (`lapCoeff T k = matchingCount (subdivGraph T) k`).
9. **Generalized Tree Shift & Csikvari Matching Injection (`DairykoEntropy/PathGluedGTS.lean`):** Formalizes `PathGluedPair`, proves Csikvari's matching monotonicity via a direct combinatorial injection (`matchingCount_le_and_two_lt`), proves `gtsGraph_isTree`, realizes `(subdivGraph T, subdivGraph (gtsGraph T))` as a `PathGluedPair` of even length `2r`, and proves `lapCoeff_gts_le_and_two_lt`.
10. **Conjecture 1.3 on Trees (`DairykoEntropy/TreeExtremal.lean`):** Proves forward GTS induction to `starGraph n`, reverse minimum-length bare-path GTS induction to `pathGraph n`, **Conjecture 1.3 on `(0, 2]`** (`conjecture1_3_trees_le_two`, including von Neumann `conjecture1_3_trees_vn`), and **Conjecture 1.3 at `alpha = inf`** (`conjecture1_3_trees_inf` via `lapEig_pathGraph_lt_four` and `grone_merris_deg_add_one`).
11. **Theorem 2: Subdivision Walk-Trace Expansion (`DairykoEntropy/SubdivisionWalks.lean`):** Proves `trace_subdiv_adj_pow_two_mul`, AM-GM path reflection `path_pow_xy_le_xx`, and basepoint-safe cyclic-trace word expansion (`trace_pathGlued_pow_lt`, rotating words via `Matrix.trace_mul_comm` so all basepoints are handled rigorously), yielding `theorem2_spectral_moments_trees` and `theorem2_integer_renyi_trees` for every integer `k >= 2`.
12. **Master Assembly & Non-Vacuity Controls (`MainTheorem.lean`, `NonVacuity.lean`):** Bundles all main theorems and verifies five concrete controls (`K_{1, 3} < P_4`, majorization-incomparability of `S_{2, 2}` vs `P_6`, unicyclic `C_4`, `Pin(6, 7)` phase transition across `(0, 1)` vs `[2, inf]`, and `K_{2, 3} + e`).

### Scope Boundaries Enforced

- **General connected graphs and threshold graphs on `[1, 2)`:** Proved here under the Kirchhoff threshold `tau(G) >= (m/(n-1))^(n-1)` (unconditionally covering trees, unicyclic, and bicyclic graphs). General connected graphs and arbitrary-`n` threshold graphs on `[1, 2)` are explicitly NOT claimed.
- **Trees on non-integer `alpha in (2, inf)`:** Proved here for all real `alpha in (0, 2]`, all integer `k >= 2`, and `alpha = inf`. Non-integer `alpha in (2, inf)` is explicitly NOT claimed.
- **No confusion of spectral moments vs log-moments:** `theorem2_spectral_moments_trees` exclusively addresses integer Laplacian power sums `S_k(T) = sum mu_i(T)^k` (`k >= 2`) and integer-order Renyi entropies `H_k(T)`.

| Verification Criterion | Result |
|---|---|
| Lean 4 Toolchain | `leanprover/lean4:v4.33.1` |
| Mathlib4 Revision | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Compiler Strictness | `-DwarningAsError=true` across library and `scripts/audit_axioms.lean` |
| Total Library LOC (14 `.lean` files) | `16,105` LOC (`16,139` LOC including `scripts/audit_axioms.lean`) |
| Clean Rebuild Time (`rm -rf .lake/build`, 2 threads) | `265.55s` (`8,720` Lake jobs, exit code `0`, `0` warnings) |
| Audit Script Time (`scripts/audit_axioms.lean`) | `5.24s` (exit code `0`, `0` warnings) |
| Total Clean Verification Time | `270.79s` |
| Kernel Axioms (`#print axioms`, 32 exported theorems) | Strictly `[propext, Classical.choice, Quot.sound]` |
| Forbidden Token Scan (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `@[extern`, `partial def`, `set_option`) | `0` hits across all library `.lean` files |
| Em-Dash (`U+2014`) & Internal-Path Scan | `0` hits across all `.lean` and `.md` files |

---

## 2. Reproducing the Verification

From the project root directory (with `lake-manifest.json` pinned to Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` and Lean `v4.33.1`):

```bash
rm -rf .lake/build
LEAN_NUM_THREADS=2 nice -n 10 lake build DairykoEntropy
LEAN_NUM_THREADS=2 nice -n 10 lake env lean -DwarningAsError=true scripts/audit_axioms.lean
```

Note: `lakefile.toml` sets `moreLeanArgs = ["-DwarningAsError=true"]` on the `DairykoEntropy` library target. Run `lake exe cache get` before `lake build DairykoEntropy` on a fresh checkout.

---

## 3. Module Inventory, LOC & Clean Build Timings

| File | LOC | Clean Build Time | Mathematical Role |
|---|---:|---:|---|
| `DairykoEntropy/Basic.lean` | 1,885 | 39s | Entropy definitions, `lapEig`, `rhoEig`, Anderson-Morley, spectra of `starGraph` and `pineappleGraph`, Conjecture 3.3 at `alpha = inf`. |
| `DairykoEntropy/StieltjesMaster.lean` | 1,155 | 27s | Exact Euler beta integral, Stieltjes identities on `(0, 1)`, `= 1`, `(1, 2)`, Newton identity, Theorem 1 (`theorem1_laplacian_coeff_stieltjes`). |
| `DairykoEntropy/SimplexBall.lean` | 1,593 | 55s | Self-contained Dairyko Thm 3.8 (`tr2_le_star_and_eq_iff`), simplex-ball maximization, Theorem 3 (`theorem3_conjecture3_3_ge_two` on `[2, inf)`). |
| `DairykoEntropy/MatrixTree.lean` | 1,478 | 30s | Cauchy-Binet, Kirchhoff Matrix-Tree Theorem, exact tree (`1`) and sharp unicyclic (`>= 3`) & bicyclic (`>= 8`) spanning-tree bounds. |
| `DairykoEntropy/KirchhoffVariational.lean` | 1,489 | 38s | Simultaneous strict convexity of `wAlpha`, 1D-IVT multiplicative perturbations, Theorem 4 (`theorem4_kirchhoff_variational`) + sparse corollaries. |
| `DairykoEntropy/PineappleDisproof.lean` | 506 | 26s | `alpha -> 0+` derivative criterion, `tau(Pin(k, r)) = k^(k-2)`, concrete `n = 13` witnesses, full `(0, 1)` phase-transition disproof. |
| `DairykoEntropy/RankOneUpdate.lean` | 1,306 | 45s | Matrix Determinant Lemma, Theorem 5 exact rank-one Stieltjes update formulas (`(0, 1)`, `= 1` Holevo deficit, `(1, 2)`), Prop 4.1 (`K_{2, 3} + e`). |
| `DairykoEntropy/ForestMatching.lean` | 1,486 | 24s | Leaf-peeling `charpoly(A(F)) = matchingPoly F`, acyclic `subdivGraph`, bipartite `Q(T) ~ L(T)`, Schur complement `lapCoeff = matchingCount`. |
| `DairykoEntropy/PathGluedGTS.lean` | 1,663 | 23s | `PathGluedPair`, Csikvari direct matching injection, `BarePath`, `gtsGraph_isTree`, even-length subdivision realization, `lapCoeff_gts_le_and_two_lt`. |
| `DairykoEntropy/TreeExtremal.lean` | 1,367 | 19s | Forward & reverse GTS induction, Conjecture 1.3 on `(0, 2]` (`conjecture1_3_trees_le_two`, `conjecture1_3_trees_vn`) and `alpha = inf`. |
| `DairykoEntropy/SubdivisionWalks.lean` | 1,651 | 33s | Theorem 2 (`Tr(L^k) = (1/2) Tr(A(S)^(2k))`, AM-GM path reflection, basepoint-safe cyclic-trace word expansion) for all integer `k >= 2`. |
| `DairykoEntropy/MainTheorem.lean` | 176 | 6.7s | Unified summary theorems `main_conjecture1_3_trees`, `main_conjecture3_3_ge_two_and_inf`, `main_conjecture3_3_kirchhoff_and_sparse`, `main_conjecture3_3_disproof_open_unit_interval`, `main_rank_one_stieltjes_and_prop4_1`. |
| `DairykoEntropy/NonVacuity.lean` | 337 | 31s | Five concrete controls: `K_{1, 3} < P_4`, majorization-incomparability of `S_{2, 2}` vs `P_6`, `C_4`, `Pin(6, 7)` phase transition, `K_{2, 3} + e`. |
| `DairykoEntropy.lean` | 13 | 4.2s | Root library aggregator importing all 13 submodules. |
| `scripts/audit_axioms.lean` | 34 | 5.24s | Standalone `#print axioms` audit on 32 exported theorems. |
| **Total** | **16,139** | **270.79s** | (`16,105` library LOC + `34` audit script LOC; `265.55s` clean 2-thread `lake build` + `5.24s` audit) |

---

## 4. Exact Kernel Axiom Audit (`scripts/audit_axioms.lean`)

Running `LEAN_NUM_THREADS=2 nice -n 10 lake env lean -DwarningAsError=true scripts/audit_axioms.lean` exited with code `0`, `0` warnings, in `5.24s`, printing:

```text
'DairykoEntropy.graphMinEntropy_ge_star' depends on axioms: [propext, Classical.choice, Quot.sound]
'DairykoEntropy.theorem1_laplacian_coeff_stieltjes' depends on axioms: [propext, Classical.choice, Quot.sound]
'DairykoEntropy.theorem2_spectral_moments_trees' depends on axioms: [propext, Classical.choice, Quot.sound]
'DairykoEntropy.theorem2_integer_renyi_trees' depends on axioms: [propext, Classical.choice, Quot.sound]
'DairykoEntropy.theorem3_conjecture3_3_ge_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'DairykoEntropy.kirchhoff_matrix_tree' depends on axioms: [propext, Classical.choice, Quot.sound]
'DairykoEntropy.theorem4_kirchhoff_variational' depends on axioms: [propext, Classical.choice, Quot.sound]
'DairykoEntropy.cor_trees_star_min' depends on axioms: [propext, Classical.choice, Quot.sound]
'DairykoEntropy.cor_unicyclic_star_min' depends on axioms: [propext, Classical.choice, Quot.sound]
'DairykoEntropy.cor_bicyclic_star_min' depends on axioms: [propext, Classical.choice, Quot.sound]
'DairykoEntropy.pineapple_n13_counterexamples' depends on axioms: [propext, Classical.choice, Quot.sound]
'DairykoEntropy.pineapple_refutes_open_unit_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
'DairykoEntropy.theorem5_rankOne_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'DairykoEntropy.theorem5_rankOne_holevo_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'DairykoEntropy.theorem5_rankOne_gt_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'DairykoEntropy.proposition4_1_K23_addEdge' depends on axioms: [propext, Classical.choice, Quot.sound]
'DairykoEntropy.charpoly_adjMatrix_forest' depends on axioms: [propext, Classical.choice, Quot.sound]
'DairykoEntropy.lapCoeff_tree_eq_matchingCount_subdiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'DairykoEntropy.lapCoeff_tree_extremal' depends on axioms: [propext, Classical.choice, Quot.sound]
'DairykoEntropy.conjecture1_3_trees_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'DairykoEntropy.conjecture1_3_trees_vn' depends on axioms: [propext, Classical.choice, Quot.sound]
'DairykoEntropy.conjecture1_3_trees_inf' depends on axioms: [propext, Classical.choice, Quot.sound]
'DairykoEntropy.main_conjecture1_3_trees' depends on axioms: [propext, Classical.choice, Quot.sound]
'DairykoEntropy.main_conjecture3_3_ge_two_and_inf' depends on axioms: [propext, Classical.choice, Quot.sound]
'DairykoEntropy.main_conjecture3_3_kirchhoff_and_sparse' depends on axioms: [propext, Classical.choice, Quot.sound]
'DairykoEntropy.main_conjecture3_3_disproof_open_unit_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
'DairykoEntropy.main_rank_one_stieltjes_and_prop4_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'DairykoEntropy.nonvac_K13_vs_P4' depends on axioms: [propext, Classical.choice, Quot.sound]
'DairykoEntropy.nonvac_doubleStar_majorization_incomparable' depends on axioms: [propext, Classical.choice, Quot.sound]
'DairykoEntropy.nonvac_C4_unicyclic' depends on axioms: [propext, Classical.choice, Quot.sound]
'DairykoEntropy.nonvac_Pin67_phase_transition' depends on axioms: [propext, Classical.choice, Quot.sound]
'DairykoEntropy.nonvac_K23_addEdge_decrease' depends on axioms: [propext, Classical.choice, Quot.sound]
```
