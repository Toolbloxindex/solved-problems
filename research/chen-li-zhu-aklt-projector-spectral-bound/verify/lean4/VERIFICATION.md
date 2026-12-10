# Lean 4 Verification Report: Exact Rational Spectrum of Adjacent Maximal-Spin AKLT Projectors and Resolution of Chen-Li-Zhu Conjecture 1

## 1. Executive Summary

This standalone Lean 4 formalization provides a complete, machine-checked, unconditional proof of **Theorem 1** (the full exact rational spectrum, multiplicities, rank, kernel dimension, and trace of `P12 P23 P12`), **Conjecture 1** of Tianyi Chen, Yunting Li, and Huangjun Zhu (*Phys. Rev. A* 107, 022616, 2023, Eq. (80); `arXiv:2206.15307v1`, Sec. V.B, p. 10) together with the full-octant `1/4`-threshold characterization, and the exact **Halmos two-bond AKLT spectrum and spectral gap** of `P12 + P23`, for all positive integers `a = 2S_1, b = 2S_2, c = 2S_3 >= 1`.

From first principles over complex finite-dimensional inner product spaces, the formalization proves:

1. **Literal Maximal-Spin Projector Bridge (`AKLT/MaximalProjector.lean`):** Defining `maxSpinProj a b` verbatim by the Casimir Lagrange-interpolation product of Eq. (1) from the `su(2)` spin generators `spinSx, spinSy, spinSz` (verified to satisfy `[S_x, S_y] = i S_z`, Hermiticity, and `S^2 = S(S+1) I`), the theorem `maxSpinProj_eq_dickeProj` proves exact equality with the orthogonal symmetric Dicke projector `dickeEmbed a b ∘ₗ (dickeEmbed a b)†`, establishing symmetry, idempotence, and `range (maxSpinProj a b) = (twoSpinCasimir a b).eigenspace ((a+b)/2 * ((a+b)/2 + 1))`.
2. **Theorem 1 (Full Exact Rational Spectrum of `P12 P23 P12`, `AKLT/SpectrumTheorem.lean`):** For all `a, b, c >= 1` and `m = min a c`, the distinct nonzero eigenvalues of `P12 a b c * P23 a b c * P12 a b c` are
   $$\lambda_k(a, b, c) = \frac{\binom{a}{k}\binom{c}{k}}{\binom{a+b}{k}\binom{b+c}{k}} = \prod_{j=0}^{k-1} \frac{(a - j)(c - j)}{(a + b - j)(b + c - j)} \in \mathbb{Q} \cap (0, 1] \qquad (0 \le k \le m),$$
   each with exact multiplicity `a + b + c - 2k + 1`, exact rank `min ((a + b + 1)(c + 1)) ((a + 1)(b + c + 1))`, exact 0-eigenspace dimension `(a + 1)(b + 1)(c + 1) - rank`, and exact trace `Tr(P12 P23) = (a + b + 1)(b + c + 1) / (b + 1)`, proved via the elementary Dicke-state highest-weight Chu-Vandermonde derivation.
3. **Conjecture 1 and Full-Octant Threshold (`AKLT/SpectrumTheorem.lean`):** Strict monotonicity `1 = λ_0 > λ_1 > ... > λ_m > 0` proves `IsGreatest (realEigenvalues (P12 P23 P12) ∩ Set.Iio 1) (λ_1 : ℝ)` with `λ_1 = S_1 S_3 / ((S_1 + S_2)(S_2 + S_3)) ∈ ℚ`. Across the positive octant, `s^2 <= 1/4 <-> 3 S_1 S_3 <= S_2(S_1 + S_2 + S_3) <-> (3 S_1 - S_2)(3 S_3 - S_2) <= 4 S_2^2` and `s^2 = 1/4 <-> (3 S_1 - S_2)(3 S_3 - S_2) = 4 S_2^2`. Whenever `S_1, S_3 <= S_2`, `s^2 <= 1/4` with equality if and only if `S_1 = S_2 = S_3`.
4. **Halmos Two-Bond AKLT Gap and Concrete Controls (`AKLT/HalmosGap.lean`, `AKLT/NonVacuity.lean`):** Constructing an explicit complete orthonormal Halmos eigenbasis for `H = P12 + P23` proves `finrank (ker H) = a c (b - 1)`, `H.HasEigenvalue 0 <-> 2 <= b`, eigenvalue `2` multiplicity `a + b + c + 1`, eigenvalue `1` multiplicity `b * (max a c - min a c)`, paired eigenvalues `1 ± √λ_k` with multiplicity `a + b + c - 2k + 1`, and exact spectral gap `IsLeast (realEigenvalues H ∩ Set.Ioi 0) (1 - √λ_1)`. Concrete controls certify `(1,1,1)`, `(1,2,1)` (`P_3`), `(1,2,2)` (`P_4`), `(2,2,2)`, `(4,4,4)` (including `λ_2 = 9/196`, `λ_3 = 1/196`, `λ_4 = 1/4900`), off-diagonal `1/4` solutions `(1,2,6)` and `(2,3,5)`, and octant witnesses `(1,2,5)`, `(2,1,2)`, and `(3,2,3)` (`K_4 - e`).

| Verification Criterion | Result |
|---|---|
| Lean 4 Toolchain | `leanprover/lean4:v4.33.1` |
| Mathlib4 Revision | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Compiler Strictness | `-DwarningAsError=true` across library and `scripts/audit_axioms.lean` |
| Total Library LOC (10 `.lean` files) | `7,170` LOC (`7,411` LOC including `scripts/audit_axioms.lean`) |
| Clean Rebuild Time (`rm -rf .lake/build`, 2 threads) | `127.36s` (`3,099` Lake jobs, exit code `0`, `0` warnings) |
| Audit Script Time (`scripts/audit_axioms.lean`) | `4.49s` (exit code `0`, `0` warnings) |
| Total Clean Verification Time | `131.85s` |
| Kernel Axioms (`#print axioms`, 40 declarations) | Strictly `[propext, Classical.choice, Quot.sound]` |
| Forbidden Token Scan (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial`, `set_option`) | `0` hits in library sources (`0` non-`#print axioms` hits in audit script) |
| Em-Dash Scan (`U+2014`) | `0` hits across all `.lean` and `.md` files |

---

## 2. Reproducing the Verification

From the project root directory (with `lake-manifest.json` pinned to Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` and Lean `v4.33.1`):

```bash
rm -rf .lake/build
LEAN_NUM_THREADS=2 lake build AKLT --offline
LEAN_NUM_THREADS=2 lake env lean -DwarningAsError=true scripts/audit_axioms.lean
```

Note: `lakefile.toml` sets `moreLeanArgs = ["-DwarningAsError=true"]` on the `AKLT` library target. If reproducing against a freshly fetched Mathlib cache instead of a local package directory, remove the `packagesDir` line in `lakefile.toml` and drop `--offline`.

---

## 3. Module Inventory & LOC

| File | LOC | Mathematical Role |
|---|---:|---|
| `AKLT/Combinatorics.lean` | 588 | `IsHalfIntPos`, `lambda`, Pascal-rule proofs of `dual_chu_vandermonde`, `signed_chu_vandermonde`, `signed_triple_chu_vandermonde`, `norm_sum_eq`, `partial_trace_sum_fin`, `sum_sector_dims`, `sum_shared_dims`, product form and strict monotonicity of `lambda`, full-octant Conjecture 1 algebra, and `graph_degree_bound`. |
| `AKLT/SpinSpace.lean` | 766 | `SpinSpace`, `TwoSpinSpace`, `ThreeSpinSpace`, `realEigenvalues`, Hilbert-space symmetry/eigenbasis spectral multiplicity, rank, and trace lemmas, abstract `Su2Rep` universal ladder algebra, and concrete single-site `spinSz, spinSp, spinSm, spinSx, spinSy, spinCasimir` operators with Casimir eigenvalue `S(S+1)`. |
| `AKLT/TwoSpin.lean` | 853 | `liftLeft`, `liftRight`, coupled `twoSpinSu2Rep` and `twoSpinCasimir`, explicit highest-weight vectors `hwVec m n k` with `twoSpinSp (hwVec) = 0` and exact Chu-Vandermonde squared norm `norm_sq_hwVec`, and complete Clebsch-Gordan `OrthonormalBasis` `cgBasis m n`. |
| `AKLT/MaximalProjector.lean` | 880 | Verbatim Eq. (1) Lagrange-Casimir projector `maxSpinProj a b`, symmetric Dicke isometry `dickeEmbed a b` with full `su(2)` intertwining, `cgVec_zero_eq_dickeEmbed`, exact bridge `maxSpinProj_eq_dickeProj`, projector properties, Casimir eigenspace equality, and explicit matrix elements `maxSpinProj_inner_single`. |
| `AKLT/ThreeSpin.lean` | 1,599 | Three-site lifts `lift12`, `lift23`, Eq. (2) projectors `P12`, `P23`, symmetry, idempotence, exact basis trace `trace_P12_mul_P23`, three-spin `tot3Su2Rep`, isometric embeddings `embed12`, `embed23` with full `su(2)` intertwining, and coupled orthonormal bases `u12`, `u23` of `im P12`, `im P23`. |
| `AKLT/RecouplingOverlap.lean` | 652 | Explicit three-site highest-weight coordinates, square-root cancellation and signed triple Chu-Vandermonde overlap `inner_embed12_embed23_hwVec`, full coupled overlap `inner_u12_u23`, exact actions `P23_apply_u12`, `P12_apply_u23`, `P12_P23_P12_apply_u12`, and `u12_zero_eq_u23_zero`. |
| `AKLT/SpectrumTheorem.lean` | 395 | Complete orthonormal eigenbasis `specBasis a b c` for `P12 * P23 * P12`, headline theorems `theorem1_part_i_spectrum`, `theorem1_part_ii_strict_mono_and_s2`, `chen_li_zhu_conjecture_1`, and `combinatorial_trace_identity`. |
| `AKLT/HalmosGap.lean` | 1,167 | `twoBondHamiltonian`, explicit Halmos `2 x 2` invariant eigenvectors `ePlus`, `eMinus`, complete orthonormal eigenbasis `halmosBasis` of `ThreeSpinSpace a b c`, `finrank_eigenspace_one_twoBondHamiltonian`, and headline theorem `halmos_two_bond_aklt_gap`. |
| `AKLT/NonVacuity.lean` | 261 | Concrete spin-triple controls `control_1_1_1`, `control_1_2_1`, `control_1_2_2`, `control_2_2_2`, `control_4_4_4`, and `control_octant_and_off_diagonal`. |
| `AKLT.lean` | 9 | Root library aggregator importing all 9 modules. |
| `scripts/audit_axioms.lean` | 241 | Independent `#print axioms` audit on 40 exported theorems plus explicit headline signature and non-vacuity control `example` checks. |
| **Total** | **7,411** | (`7,170` library LOC + `241` audit script LOC) |

---

## 4. Exact Kernel Axiom Audit (`scripts/audit_axioms.lean`)

Running `LEAN_NUM_THREADS=2 lake env lean -DwarningAsError=true scripts/audit_axioms.lean` exited with code `0`, `0` warnings, in `4.49s`, printing:

```text
'AKLT.maxSpinProj_eq_dickeProj' depends on axioms: [propext, Classical.choice, Quot.sound]
'AKLT.maxSpinProj_isSymmetric' depends on axioms: [propext, Classical.choice, Quot.sound]
'AKLT.maxSpinProj_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound]
'AKLT.maxSpinProj_range_eq_casimir_eigenspace' depends on axioms: [propext, Classical.choice, Quot.sound]
'AKLT.theorem1_part_i_spectrum' depends on axioms: [propext, Classical.choice, Quot.sound]
'AKLT.theorem1_part_ii_strict_mono_and_s2' depends on axioms: [propext, Classical.choice, Quot.sound]
'AKLT.chen_li_zhu_conjecture_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'AKLT.combinatorial_trace_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'AKLT.halmos_two_bond_aklt_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'AKLT.finrank_eigenspace_one_twoBondHamiltonian' depends on axioms: [propext, Classical.choice, Quot.sound]
'AKLT.control_1_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'AKLT.control_1_2_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'AKLT.control_1_2_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'AKLT.control_2_2_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'AKLT.control_4_4_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'AKLT.control_octant_and_off_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
'AKLT.dual_chu_vandermonde' depends on axioms: [propext, Classical.choice, Quot.sound]
'AKLT.dual_chu_vandermonde_antidiagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
'AKLT.signed_chu_vandermonde' depends on axioms: [propext, Classical.choice, Quot.sound]
'AKLT.signed_triple_chu_vandermonde' depends on axioms: [propext, Classical.choice, Quot.sound]
'AKLT.norm_sum_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'AKLT.partial_trace_sum_fin' depends on axioms: [propext, Classical.choice, Quot.sound]
'AKLT.sum_sector_dims' depends on axioms: [propext, Classical.choice, Quot.sound]
'AKLT.sum_shared_dims' depends on axioms: [propext, Classical.choice, Quot.sound]
'AKLT.lambda_eq_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
'AKLT.lambda_strictAnti' depends on axioms: [propext, Classical.choice, Quot.sound]
'AKLT.conjecture1_rational_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'AKLT.graph_degree_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'AKLT.spinCasimir_eq_scalar' depends on axioms: [propext, Classical.choice, Quot.sound]
'AKLT.norm_sq_hwVec' depends on axioms: [propext, Classical.choice, Quot.sound]
'AKLT.cgVec_zero_eq_dickeEmbed' depends on axioms: [propext, Classical.choice, Quot.sound]
'AKLT.P12_isSymmetric' depends on axioms: [propext, Classical.choice, Quot.sound]
'AKLT.P23_isSymmetric' depends on axioms: [propext, Classical.choice, Quot.sound]
'AKLT.P12_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound]
'AKLT.P23_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound]
'AKLT.trace_P12_mul_P23' depends on axioms: [propext, Classical.choice, Quot.sound]
'AKLT.inner_embed12_embed23_hwVec' depends on axioms: [propext, Classical.choice, Quot.sound]
'AKLT.inner_u12_u23' depends on axioms: [propext, Classical.choice, Quot.sound]
'AKLT.P12_P23_P12_apply_u12' depends on axioms: [propext, Classical.choice, Quot.sound]
'AKLT.u12_zero_eq_u23_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
```
