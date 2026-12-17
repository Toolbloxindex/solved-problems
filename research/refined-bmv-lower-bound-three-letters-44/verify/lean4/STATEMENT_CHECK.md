# Statement Fidelity Check: `paper.tex` vs. Lean 4 Formalization

This document audits every core definition, equation, lemma, proposition, corollary, and theorem in `../../paper.tex` against its Lean 4 formalization in ``, confirming exact mathematical fidelity with zero weakened hypotheses and zero unfaithful definitions.

## 1. Core Definitions

1. **Noncommutative word sum `S_{n+m, m}(A, B)` and normalized word average `A_{n, m}(A, B)`** (`paper.tex`, Section 1):
   - Lean: `wordProd`, `wordSum`, `wordAvg` in `RefinedBMV/Basic.lean:38-48`.
   - `wordProd n m A B S` computes the ordered product `(List.finRange (n + m)).map (fun i => if i in S then B else A)` for `S : Finset (Fin (n + m))`.
   - `wordSum n m A B` sums `wordProd n m A B S` over `Finset.powersetCard m Finset.univ` (all `choose (n + m) m` words with exactly `m` copies of `B` and `n` copies of `A`).
   - `wordAvg n m A B := ((Nat.choose (n + m) m : C)⁻¹) * (wordSum n m A B).trace`.
   - Exact match to the paper's `binom(n + m, m)^{-1} Tr S_{n+m, m}(A, B)`.

2. **Matrix fractional power `A^r` and alternating trace `Tr((A^{n/m} B)^m)`** (`paper.tex`, Equation `(E)`):
   - Lean: `matRpow` (`RefinedBMV/Basic.lean:349`) via Mathlib's continuous functional calculus `cfc (fun x : R => x ^ r) A`, and `altTrace n m A B := ((matRpow A ((n : R) / (m : R)) * B) ^ m).trace` (`RefinedBMV/Basic.lean:353`).
   - Verified by `matRpow_spectral_eq` (`Basic.lean:360`), `matRpow_one` (`Basic.lean:458`), `matRpow_natCast` (`Basic.lean:482`), and `matRpow_add` (`Basic.lean:493`) to match the spectral power `U diag(lambda_i^r) U*` on all Hermitian / PSD matrices.

3. **Matrix exponential `e^alpha`** (`paper.tex`, Equation `(L)`):
   - Lean: `matExp A := cfc Real.exp A` (`RefinedBMV/ALT.lean:1237`).
   - Proven identically equal to Mathlib's power-series matrix exponential `NormedSpace.exp A` (under `Matrix.Norms.L2Operator`) for every Hermitian matrix `A` in `matExp_eq_normedSpace_exp` (`ALT.lean:1270`).
   - Top-level theorem `refined_bmv_theorem1_part2_normedSpace_exp` (`Main.lean:113`) states Theorem 1(ii) directly in terms of `NormedSpace.exp` with zero custom definitions in the exponential term.

4. **Composition count `N_{n, m}`, homogeneous symmetric polynomial `h_n`, and defect kernel `D_{n, m}`** (`paper.tex`, Section 2):
   - Lean: `compCount n m := Nat.choose (n + m - 1) (m - 1)` (`Basic.lean:790`), `homSym n m x` (`Basic.lean:798`), `defectD n m x` (`Basic.lean:802`).
   - Exact match to Section 2 of `paper.tex`.

5. **Positive semidefinite kernel on `S`** (`paper.tex`, Section 2):
   - Lean: `IsPSDKernel S K` (`Basic.lean:1932`): `K` is symmetric on `S` and for every finite `r : N` and every tuple `x : Fin r -> R` with `x i in S` (allowing repetitions), `(Matrix.of fun i j => K (x i) (x j)).PosSemidef`.
   - Exact match to Section 2 of `paper.tex`.

## 2. Theorem-by-Theorem Mapping

| Paper Reference | Lean Declaration & Location | Fidelity Notes |
| -- | -- | -- |
| **Theorem 1(i)** (`(E)` + equality iff `A B = B A` for `m >= 2`, identity for `m = 1`) | `RefinedBMV.refined_bmv_theorem1_part1` (`Main.lean:73`), backed by `bmv_E_main` (`ALT.lean:1178`), `bmv_E_eq_iff` (`Equality.lean:1080`), `bmv_m1_altTrace` (`Basic.lean:1788`) | Quantified over ALL finite dimensions `d : N`, ALL `n, m >= 1` with `min n m <= 3` or `(n, m) = (4, 4)`, and ALL `A, B : Matrix (Fin d) (Fin d) C` with `A.PosSemidef` and `B.PosSemidef`. Also proves both traces have `.im = 0`. |
| **Theorem 1(ii)** (`(L)` + equality iff `alpha beta = beta alpha`) | `RefinedBMV.refined_bmv_theorem1_part2` (`Main.lean:93`) and `RefinedBMV.refined_bmv_theorem1_part2_normedSpace_exp` (`Main.lean:113`), backed by `bmv_L_main` (`ALT.lean:1787`) and `bmv_L_eq_iff` (`Equality.lean:1255`) | Quantified over ALL finite dimensions `d : N`, ALL `n, m >= 1` with `min n m <= 3` or `(n, m) = (4, 4)`, and ALL Hermitian `alpha, beta : Matrix (Fin d) (Fin d) C`. Stated both with `matExp` and directly with `NormedSpace.exp`. |
| **Theorem 1 total-degree `<= 8` consequence** | `RefinedBMV.refined_bmv_total_degree_le_eight` (`Main.lean:132`) | Covers all `n, m >= 1` with `n + m <= 8` in every dimension `d` for both `(E)` and `(L)` with exact equality characterizations. |
| **Corollary 1.1** (Arbitrary Hermitian `B` at `(4, 4)` + equality iff `A B = B A`) | `RefinedBMV.refined_bmv_44_hermitian` (`Main.lean:56`), backed by `bmv_44_hermitian` (`Case44.lean:379`) and `bmv_44_hermitian_eq_iff` (`Case44.lean:687`) | Quantified over ALL `d : N`, ALL `A.PosSemidef`, and ALL `B.IsHermitian` (no positivity assumption on `B`). |
| **Equation (2.1)** (Spectral composition expansion) | `RefinedBMV.spectral_expansion` (`Basic.lean:1529`) | Exact algebraic identity for diagonal `A = diag(a)` (`a i >= 0`) and arbitrary matrix `B` for all `n >= 0, m >= 1`. |
| **Section 2 (`m = 1, 2`)** | `bmv_m1_eq` (`Basic.lean:1772`), `bmv_m1_altTrace` (`Basic.lean:1788`), `bmv_m2` (`Basic.lean:1795`), `bmv_m2_eq_iff` (`Basic.lean:1844`) | `bmv_m2` holds for all `A >= 0` and all Hermitian `B`; equality holds iff `A B = B A` for `n >= 1`. |
| **Lemma 2.1** (Three-letter anchor-kernel criterion) | `RefinedBMV.three_letter_anchor_kernel_criterion` (`Basic.lean:2364`) and `three_letter_anchor_kernel_diag` (`Basic.lean:2295`) | Proves individual nonnegativity of each fixed-anchor inner sum for `A > 0, B >= 0` and continuity extension to all `A, B >= 0`. |
| **Proposition 3.1** (Bidegree `(3, 3)`) | `RefinedBMV.bmv_33` (`Case33.lean:87`), `RefinedBMV.refined_bmv_33` (`Main.lean:45`), `K33_isPSDKernel` (`Case33.lean:61`), `K33_cyclic_split` (`Case33.lean:75`) | Uses exact three-line Cauchy kernel (3.1). |
| **Proposition 3.2 & Table 1** (Bidegree `(4, 4)`) | `M44_posDef` (`Case44.lean:49`), `eq_44_split` (`Case44.lean:158`), `bmv_44_hermitian` (`Case44.lean:379`) | Exact 5x5 matrix `M44` with LDL^T pivots `[6, 23/6, 204/23, 91/51, 66/91]` (leading minors `[6, 23, 204, 364, 264]`) and exact 84-monomial polynomial identity (3.2). |
| **Lemma 4.1** (Kernel integration rule (i) and (ii)) | `RefinedBMV.isPSDKernel_of_left_int_rule` (`KernelRule.lean:751`), `RefinedBMV.isPSDKernel_of_right_int_rule` (`KernelRule.lean:883`) | Proves both integral representations (4.1)-(4.2) and PSD preservation via 2D Riemann sums and Gram integrals. |
| **Proposition 5.1 & Remark 5.2** (Ordered splitting and block separation) | `RefinedBMV.ordered_three_letter_splitting` (`SplitM3.lean:547`), `K_m3_isPSDKernel` (`SplitM3.lean:610`), `K_m3_cyclic_split` (`SplitM3.lean:702`) | Proves (5.3) for all `n >= 1`, `0 < x < y < z`, and handles all coincident/repeated eigenvalues on `(0, infinity)^3`. |
| **Proposition 6.1** (PSDness of upper-anchor kernel `Z`) | `RefinedBMV.Z_ker_isPSDKernel` (`UpperAnchorZ.lean:1479`), `A12_nonneg` (`UpperAnchorZ.lean:46`), `varphi_nonneg` (`UpperAnchorZ.lean:163`) | Proves `Z_ker n` is PSD on `(0, 1]^2` for every integer `n >= 4`, including exact degree-12 Taylor polynomial charts with minima `0`, `3253916228700`, `136963123500`. |
| **Proposition 7.1 & Table 2** (PSDness of lower-anchor kernel `X`, and `(E)` for `m = 3, n >= 4`) | `RefinedBMV.X_ker_isPSDKernel` (`LowerAnchorX.lean:1068`), `U0_eq_table2` (`LowerAnchorX.lean:591`), `U1_eq_table2` (`LowerAnchorX.lean:614`), `Dstar_pos` (`LowerAnchorX.lean:584`), `U2_eq_factor` (`LowerAnchorX.lean:633`), `RefinedBMV.bmv_n3` (`LowerAnchorX.lean:1088`) | Proves `X_ker n` is PSD on `[1, infinity)^2` for every integer `n >= 4` (both `4 <= n <= 12` and `n >= 13`) and concludes `(E)` for all `n >= 4, m = 3`. |
| **Lemma 8.1** (Araki-Lieb-Thirring monotonicity & Lie-Trotter limit) | `RefinedBMV.alt_trace_mono` (`ALT.lean:1012`), `RefinedBMV.tendsto_lie_trotter_trace` (`ALT.lean:1475`) | Self-contained finite-dimensional proof via `k`-th compound matrices, Cauchy-Binet multiplicativity, operator monotonicity of `X^theta`, and Weyl weak log-majorization, plus operator-norm Lie-Trotter trace limit as `r -> 0+`. |
| **Lemma 9.1** (Strict positive definiteness on distinct lower nodes) | `RefinedBMV.K33_lower_posDef` (`Case33.lean:166`), `RefinedBMV.K_m3_lower_posDef` (`Equality.lean:376`), `tendsto_K_m3_to_ext` (`Equality.lean:303`) | Covers both `n = 3` (Cauchy exponential independence + rank-1 zero-node separation) and all `n >= 4` (strict `jM > 0`, truncated Gram lower bound, and left-to-right peeling). |

## 3. Dimension Quantifier Check

In `paper.tex`, Theorem 1 and Corollary 1.1 are stated for *"every finite complex dimension `d >= 1`"*. In Lean 4, `Matrix (Fin d) (Fin d) C` is quantified over ALL `d : N` (including `d = 0`, where both traces are `0` and both sides commute trivially, and every `d >= 1`). Many core modules (`Basic`, `Case33`, `Case44`, `LowerAnchorX`, `ALT`, `Equality`) are even stated more generally over arbitrary `[Fintype iota] [DecidableEq iota]`, and `Main.lean` specializes them cleanly to `Fin d`.

## 4. Verdict

Every single definition, lemma, proposition, corollary, equality characterization, and theorem of `paper.tex` is formalized verbatim with no weakened assumptions, no missing boundary cases, no `sorry`, no custom axioms, and no `native_decide`.
