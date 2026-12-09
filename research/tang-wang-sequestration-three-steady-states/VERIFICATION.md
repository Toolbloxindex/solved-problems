# Verification Report: `tang_wang_sequestration` (Tang-Wang Conjecture 1, All Odd Orders)

- **Target Manuscript:** `/srv/lts-research/campaigns/tang-wang-sequestration-three-steady-states/ALL-ODD-ORDERS.md` (Theorem 1, Lemma 2, and Corollary 3, settling Conjecture 1 of Xiaoxian Tang and Jie Wang, *Discrete Contin. Dyn. Syst. Ser. B* **26**(3), 2021, 1337-1357, for all odd `n >= 3` and all integers `m >= 2`; Zenodo DOI `10.5281/zenodo.25004673`).
- **Project Root:** `/root/.gemini/antigravity-cli/brain/102c1cc0-7986-4f3a-9ab9-a33d79aefd87/scratch/lean-proto-tang-wang/`
- **Date:** 2026-12-09
- **Status:** **PASS** (100% machine-checked, 0 `sorry`, 0 `admit`, 0 custom `axiom`, 0 `native_decide`, 0 `unsafe`, 0 `set_option`, 0 warnings under `-DwarningAsError=true`).
- **End-to-End Wall-Clock Time:** **30m 03s** (`2026-12-09T12:00:57Z` to `2026-12-09T12:31:00Z`, including full spectral stability and constructive all-odd-order attainment).

## 1. Build Environment and Reproducibility

- **Lean Toolchain (`lean-toolchain`):** `leanprover/lean4:v4.33.1`
- **Mathlib Revision (`lakefile.toml` / `lake-manifest.json`):** `0df444a360eaa60ab8c11dca51a86af692955474`
- **Offline Package Cache:** `packagesDir = "/srv/lts-research/lean/.lake/packages"` (built strictly with `--offline`, zero network access)
- **Strict Compiler Flags:** `moreLeanArgs = ["-DwarningAsError=true"]`
- **Resource Discipline:** `LEAN_NUM_THREADS=2 nice -n 10`

### Exact Verification Commands

1. **Clean Full Library Build:**
   ```bash
   export PATH="$HOME/.elan/bin:$PATH"
   cd /root/.gemini/antigravity-cli/brain/102c1cc0-7986-4f3a-9ab9-a33d79aefd87/scratch/lean-proto-tang-wang
   rm -rf .lake/build
   /usr/bin/time -p bash -c 'LEAN_NUM_THREADS=2 nice -n 10 lake build TangWang --offline'
   ```
   - **Result:** Exit code `0`, `Build completed successfully (2406 jobs).`, **51.66s real** (`109.25s user`, `6.42s sys`), 0 errors, 0 warnings.

2. **Non-Vacuity and Axiom Audit (`scripts/Audit.lean`):**
   ```bash
   export PATH="$HOME/.elan/bin:$PATH"
   cd /root/.gemini/antigravity-cli/brain/102c1cc0-7986-4f3a-9ab9-a33d79aefd87/scratch/lean-proto-tang-wang
   LEAN_NUM_THREADS=2 nice -n 10 lake env lean -DwarningAsError=true scripts/Audit.lean
   ```
   - **Result:** Exit code `0`, 0 errors, 0 warnings; all 23 audited declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.

3. **Zero-Cheat Grep Check:**
   ```bash
   grep -rnE '\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial|set_option)\b' \
     TangWang.lean TangWang/ scripts/
   ```
   - **Result:** 0 code matches (only 4 English doc-comment occurrences of the phrase "partial derivative(s)" in `TangWang/SteadyStates.lean` and `scripts/Audit.lean`).

4. **`CrntCore.lean` Verbatim Diff Check:**
   ```bash
   diff -u \
     /root/.gemini/antigravity-cli/brain/102c1cc0-7986-4f3a-9ab9-a33d79aefd87/scratch/lean-proto-feliu-helmer/FeliuHelmer/CrntCore.lean \
     /root/.gemini/antigravity-cli/brain/102c1cc0-7986-4f3a-9ab9-a33d79aefd87/scratch/lean-proto-tang-wang/TangWang/CrntCore.lean
   ```
   - **Result:** Only 2 lines changed (`namespace FeliuHelmer` -> `namespace TangWang` and `end FeliuHelmer` -> `end TangWang`), **0 lines added**, **0 lines deleted**, **0 proofs modified**.

## 2. File-by-File Module and LOC Summary

| File | LOC | Role |
|---|---:|---|
| `TangWang.lean` | 5 | Root library importer |
| `TangWang/CrntCore.lean` | 747 | Verbatim reusable core copied from `FeliuHelmer/CrntCore.lean` (0 new lines added) |
| `TangWang/PositiveChain.lean` | 1,282 | Physical `SequestrationNetwork`, reduced `ChainParams`, literal mass-action `vectorField`, monotone chain `chainX`/`chainY`, `domChain` openness/convexity/smoothness, exact bijection `chainVec_bijOn`, endpoint limits `G -> 0` and `G -> +infinity` |
| `TangWang/InflectionInduction.lean` | 1,046 | Lemma 2: pure algebraic cone invariant `ConeInv` + step theorem `coneInv_step`, 3rd-order Taylor jet recurrence via `hasDeriv3On_mul`, chain-rule bridge to `G', G'', G'''`, `terminalLoss_third_deriv_pos_of_second_deriv_zero` |
| `TangWang/SteadyStates.lean` | 1,839 | Part A upper bound `<= 3`, Part B literal partial-derivative Jacobian + exact determinant formula + automatic nondegeneracy, Part C `-`, `+`, `-` derivative signs + Hurwitz spectral stability (`lambda.re < 0`) + positive real eigenvalue (`lambda > 0`), Part D Corollary 3 sublevel convexity, Part E explicit constructive attainment `witnessNetwork` for all odd `n >= 3, m >= 2` |
| `TangWang/MainTheorem.lean` | 239 | Clean headline theorem exports for all 5 parts plus unified `tang_wang_theorem_1` |
| `scripts/Audit.lean` | 118 | 5 concrete non-vacuity checks (`n = 3, m = 2`; `n = 5, m = 6`; `n = 7, m = 3`; Corollary 3; literal Jacobian partial derivative) plus 23 `#print axioms` checks |
| **Total Library** | **5,158** | **747 LOC verbatim `CrntCore.lean` (14.5%) + 4,406 LOC problem-specific (85.4%) + 5 LOC root** |
| **Total Project** | **5,276** | **Including audit script** |

## 3. Exact Exported Headline Signatures

```lean
structure TangWang.SequestrationNetwork (n m : ℕ) where
  a : Fin (n - 1) → ℝ
  k : ℝ
  b : Fin n → ℝ
  e : Fin n → ℝ
  ha : ∀ i, 0 < a i
  hk : 0 < k
  hb : ∀ i, 0 < b i
  he : ∀ i, 0 < e i

def TangWang.IsHurwitz {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ (μ : ℂ) (u : Fin n → ℂ), u ≠ 0 → M.map Complex.ofReal *ᵥ u = μ • u → μ.re < 0

def TangWang.HasPosRealEigenvalue {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (μ : ℝ) (u : Fin n → ℝ), 0 < μ ∧ u ≠ 0 ∧ M *ᵥ u = μ • u

-- Part A: Exact three-steady-state upper bound
theorem TangWang.tang_wang_at_most_three_steady_states
    {n m : ℕ} (hn_odd : Odd n) (hn3 : 3 ≤ n) (hm2 : 2 ≤ m)
    (N : SequestrationNetwork n m) :
    let S := N.posSteadyStates (by omega)
    S.Finite ∧ S.ncard ≤ 3

theorem TangWang.no_four_distinct_steady_states
    {n m : ℕ} (hn_odd : Odd n) (hn3 : 3 ≤ n) (hm2 : 2 ≤ m)
    (N : SequestrationNetwork n m)
    {x₁ x₂ x₃ x₄ : Fin n → ℝ}
    (h1 : x₁ ∈ N.posSteadyStates (by omega))
    (h2 : x₂ ∈ N.posSteadyStates (by omega))
    (h3 : x₃ ∈ N.posSteadyStates (by omega))
    (h4 : x₄ ∈ N.posSteadyStates (by omega))
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄)
    (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h34 : x₃ ≠ x₄) : False

-- Part B: Automatic nondegeneracy at maximum
theorem TangWang.tang_wang_three_implies_all_nondegenerate
    {n m : ℕ} (hn_odd : Odd n) (hn3 : 3 ≤ n) (hm2 : 2 ≤ m)
    (N : SequestrationNetwork n m)
    (hcard : (N.posSteadyStates (by omega)).ncard = 3) :
    ∀ x ∈ N.posSteadyStates (by omega), (N.jacobian (by omega) x).det ≠ 0

-- Part C: Endpoint derivative signs (-, +, -) and full spectral stability
theorem TangWang.tang_wang_three_stability_signs
    {n m : ℕ} (hn_odd : Odd n) (hn3 : 3 ≤ n) (hm2 : 2 ≤ m)
    (N : SequestrationNetwork n m)
    (hcard : (N.posSteadyStates (by omega)).ncard = 3) :
    let P := N.toChainParams (by omega)
    ∃ t₁ t₂ t₃ : ℝ,
      t₁ ∈ P.domChain ∧ t₂ ∈ P.domChain ∧ t₃ ∈ P.domChain ∧
      t₁ < t₂ ∧ t₂ < t₃ ∧
      N.posSteadyStates (by omega) = {P.chainVec t₁, P.chainVec t₂, P.chainVec t₃} ∧
      P.c - deriv P.terminalLoss t₁ < 0 ∧
      0 < P.c - deriv P.terminalLoss t₂ ∧
      P.c - deriv P.terminalLoss t₃ < 0

theorem TangWang.tang_wang_three_spectral_stability
    {n m : ℕ} (hn_odd : Odd n) (hn3 : 3 ≤ n) (hm2 : 2 ≤ m)
    (N : SequestrationNetwork n m)
    (hcard : (N.posSteadyStates (by omega)).ncard = 3) :
    ∃ x₁ x₂ x₃ : Fin n → ℝ,
      x₁ ⟨0, by omega⟩ < x₂ ⟨0, by omega⟩ ∧
      x₂ ⟨0, by omega⟩ < x₃ ⟨0, by omega⟩ ∧
      N.posSteadyStates (by omega) = {x₁, x₂, x₃} ∧
      (N.jacobian (by omega) x₁).det ≠ 0 ∧
      (N.jacobian (by omega) x₂).det ≠ 0 ∧
      (N.jacobian (by omega) x₃).det ≠ 0 ∧
      IsHurwitz (N.jacobian (by omega) x₁) ∧
      HasPosRealEigenvalue (N.jacobian (by omega) x₂) ∧
      IsHurwitz (N.jacobian (by omega) x₃)

-- Part D: Corollary 3 (convex anchored secant lower sublevel sets)
theorem TangWang.tang_wang_sublevel_convex
    {n : ℕ} (hn_odd : Odd n) (hn3 : 3 ≤ n) (P : ChainParams n)
    {t₀ : ℝ} (ht₀ : t₀ ∈ P.domChain) (γ : ℝ) :
    Convex ℝ {t ∈ P.domChain | P.anchoredSecant t₀ t < γ}

-- Part E: Constructive attainment for all odd n >= 3, m >= 2 (and concrete n = 3, m = 2)
theorem TangWang.tang_wang_three_attained_all_odd
    {n m : ℕ} (hn_odd : Odd n) (hn3 : 3 ≤ n) (hm2 : 2 ≤ m) :
    ∃ (N : SequestrationNetwork n m) (x₁ x₂ x₃ : Fin n → ℝ),
      (N.posSteadyStates (by omega)).Finite ∧
      (N.posSteadyStates (by omega)).ncard = 3 ∧
      x₁ ⟨0, by omega⟩ < x₂ ⟨0, by omega⟩ ∧
      x₂ ⟨0, by omega⟩ < x₃ ⟨0, by omega⟩ ∧
      N.posSteadyStates (by omega) = {x₁, x₂, x₃} ∧
      (N.jacobian (by omega) x₁).det ≠ 0 ∧
      (N.jacobian (by omega) x₂).det ≠ 0 ∧
      (N.jacobian (by omega) x₃).det ≠ 0 ∧
      IsHurwitz (N.jacobian (by omega) x₁) ∧
      HasPosRealEigenvalue (N.jacobian (by omega) x₂) ∧
      IsHurwitz (N.jacobian (by omega) x₃)

theorem TangWang.tang_wang_three_attained_n3 : ...
theorem TangWang.tang_wang_theorem_1 {n m : ℕ} (hn_odd : Odd n) (hn3 : 3 ≤ n) (hm2 : 2 ≤ m) : ...
```

## 4. Verbatim `#print axioms` Output

```text
'TangWang.tang_wang_at_most_three_steady_states' depends on axioms: [propext, Classical.choice, Quot.sound]
'TangWang.tang_wang_at_most_three_steady_states_general' depends on axioms: [propext, Classical.choice, Quot.sound]
'TangWang.no_four_distinct_steady_states' depends on axioms: [propext, Classical.choice, Quot.sound]
'TangWang.tang_wang_three_implies_all_nondegenerate' depends on axioms: [propext, Classical.choice, Quot.sound]
'TangWang.tang_wang_three_stability_signs' depends on axioms: [propext, Classical.choice, Quot.sound]
'TangWang.tang_wang_three_spectral_stability' depends on axioms: [propext, Classical.choice, Quot.sound]
'TangWang.tang_wang_sublevel_convex' depends on axioms: [propext, Classical.choice, Quot.sound]
'TangWang.tang_wang_three_attained_all_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
'TangWang.tang_wang_three_attained_n3' depends on axioms: [propext, Classical.choice, Quot.sound]
'TangWang.tang_wang_theorem_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'TangWang.ChainParams.terminalLoss_third_deriv_pos_of_second_deriv_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'TangWang.ChainParams.det_jacobian_chainVec' depends on axioms: [propext, Classical.choice, Quot.sound]
'TangWang.ChainParams.hasDerivAt_vectorField_update' depends on axioms: [propext, Classical.choice, Quot.sound]
'TangWang.ChainParams.jacobian_hurwitz_of_residual_deriv_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
'TangWang.ChainParams.jacobian_exists_pos_eigenvalue_of_residual_deriv_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'TangWang.ChainParams.tendsto_residual_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'TangWang.ChainParams.tendsto_residual_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'TangWang.ChainParams.chainVec_bijOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'TangWangAudit.nonvacuity_n3_m2_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
'TangWangAudit.nonvacuity_n5_m6_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
'TangWangAudit.nonvacuity_n7_m3_signs' depends on axioms: [propext, Classical.choice, Quot.sound]
'TangWangAudit.nonvacuity_corollary3_n5' depends on axioms: [propext, Classical.choice, Quot.sound]
'TangWangAudit.nonvacuity_jacobian_is_literal_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 5. Lab 2.1 Controlled Experiment #1: Empirical `CrntCore.lean` Reuse Audit

### Quantitative Measurement

- **Verbatim copy integrity:** `TangWang/CrntCore.lean` is **100% unmodified** from `FeliuHelmer/CrntCore.lean` (747 LOC, 0 lines added, only `namespace FeliuHelmer` -> `namespace TangWang`).
- **Declarations in `CrntCore.lean`:** 39 total (`def`, `structure`, `lemma`, `theorem`).
- **Directly called unmodified declarations:** **8 / 39 (20.5%)**
  1. `zeros_ncard_le_one_of_deriv_pos_at_zeros` (107 LOC): used directly in `second_deriv_zeros_ncard_le_one` (`SteadyStates.lean`)
  2. `rolle_ncard_le` (15 LOC): used directly twice in `residual_deriv_zeros_ncard_le_two` and `residual_zeros_ncard_le_three` (`SteadyStates.lean`)
  3. `finite_and_ncard_le_iff_no_strictMono` (26 LOC): used directly 3 times in `residual_deriv_ne_zero_of_three_roots`, `three_roots_residual_deriv_signs`, and `anchoredSecant_sublevel_convex` (`SteadyStates.lean`)
  4. `finite_and_ncard_le_of_bijOn` (10 LOC): used directly in `seqSteadyStates_finite_and_ncard_le_three` (`SteadyStates.lean`)
  5. `no_four_distinct_of_ncard_le_three` (25 LOC): used directly in `no_four_distinct_seqSteadyStates` (`SteadyStates.lean`)
  6. `HasDeriv3On` (7 LOC): used directly in `PositiveChain.lean` (`hasDeriv3On_of_contDiffOn_top`, `hasDeriv3On_terminalLoss`) and `InflectionInduction.lean` (`jet_add_const_mul`, `jet_of_one_add_mul`, `hasDeriv3On_rescaledZ`, `hasDeriv3On_rescaledK`)
  7. `hasDeriv3On_mul` (22 LOC): used directly in `jet_of_one_add_mul` (`InflectionInduction.lean`) to extract the 3rd-order product recurrence
  8. `hasDerivAt_affine` (6 LOC): used directly in `hasDerivAt_residual` (`PositiveChain.lean`)
- **Transitively invoked declarations:** **2 / 39** (`no_injective_into_of_ncard_le` [12 LOC], `no_strictMono_zeros_of_deriv` [35 LOC]), giving **10 / 39 active declarations (25.6%)**.
- **Active reused LOC inside `CrntCore.lean`:** **265 / 747 LOC (35.5%)** of theorem/proof code (281 / 747 LOC including shared imports, 37.6%).
- **Reused core vs. new problem-specific proof code:**
  - Verbatim `CrntCore.lean`: 747 LOC (265 LOC actively invoked)
  - New problem-specific library code (`PositiveChain`, `InflectionInduction`, `SteadyStates`, `MainTheorem`, root): 4,411 LOC (plus 118 LOC audit script)

### Section-by-Section Reuse Breakdown

| `CrntCore.lean` Section | Total LOC | Actively Reused LOC | Reuse Rate | Assessment |
|---|---:|---:|---:|---|
| Section 1: Mass-action & cardinality helpers | 106 | 47 | 44.3% | Cardinality transfer helpers 100% reused; single-reversible-reaction definitions (`monomial`, `IsPosSteadyState`, `posSteadyStates`, `posSteadyStates_swap`) Feliu-Helmer specific |
| Section 2: General Rolle & inflection-sign root counting | 217 | 183 | 84.3% | **Core win**: entire Part A upper bound in `SteadyStates.lean` reduced to 38 lines |
| Section 3: Product log-deriv & `HasDeriv3On`/`NonnegDeriv3On` | 281 | 35 | 12.5% | `HasDeriv3On`, `hasDeriv3On_mul`, `hasDerivAt_affine` cleanly reused; `NonnegDeriv3On` affine-power machinery Feliu-Helmer specific |
| Section 4: Log-barrier & affine-ratio curvature | 106 | 0 | 0.0% | 100% Feliu-Helmer specific |

### Candid Verdict and Architectural Lessons

- **Did `CrntCore.lean` genuinely save time and prevent rework?**
  **Yes, clearly.** Section 2 (`zeros_ncard_le_one_of_deriv_pos_at_zeros`, `rolle_ncard_le`, `no_strictMono_zeros_of_deriv`, `finite_and_ncard_le_iff_no_strictMono`) plus the cardinality transfer lemmas and `HasDeriv3On`/`hasDeriv3On_mul` saved ~265 LOC of delicate real-analysis proof engineering (notably the 107-LOC `sInf`-preimage + left-slope proof of `zeros_ncard_le_one_of_deriv_pos_at_zeros`, which is notoriously finicky with Mathlib `nhdsWithin` filters). Part A of `SteadyStates.lean` compiled on the very first build in 38 lines, and the entire 5,276-LOC 5-part formalization (including Hurwitz spectral stability and constructive all-odd-order attainment) finished in **30m 03s** wall-clock time.
- **Did any abstraction add friction?**
  **Yes, one minor coupling issue:** `CrntCore.lean` mixes genuinely universal real-root/cardinality primitives (~320 LOC) with Feliu-Helmer-specific single-reversible-reaction definitions and log-barrier/power-law lemmas (~427 LOC). Having `IsPosSteadyState` and `posSteadyStates` defined at top level in `CrntCore.lean` created a mild namespace collision risk that required naming our sequestration predicate `IsSeqSteadyState` and scoping `SequestrationNetwork.posSteadyStates`. Compiling the unused 482 LOC of `CrntCore.lean` also adds ~4-5s to a clean build.
- **Recommendation for `CrntCore v2`:**
  Split `CrntCore.lean` into a lean, domain-agnostic `RealRootCore.lean` (cardinality transfer, Rolle/inflection root counting, `HasDeriv3On` + `hasDeriv3On_mul`, plus newly battle-tested Tang-Wang helpers like `eq_Ioo_sInf_sSup_of_isOpen_convex`, `hasDeriv3On_of_contDiffOn_top`, `monotoneOn_of_deriv_nonneg_punctured`, `convex_sublevel_of_unimodal`, and `deriv_nonpos_of_pos_on_left`) and separate optional plugins (`SingleReversibleCrnt.lean` and `MetzlerStability.lean`).

## 6. Notable Proof-Engineering Simplifications Achieved

1. **Zero-Perron-Frobenius Elementary Spectral Stability:**
   - For `c - G'(t) < 0` (outer steady states `x₁, x₃`): instead of importing or formalizing irreducible Perron-Frobenius theory, we conjugated `J = Df(x(t))` by the strictly positive diagonal scaling `v_i = sigma_i x'_i(t)` (`B_{ij} = (sigma_i / v_i) J_{ij} (sigma_j v_j)`). Since `B` is Metzler with row sums `0` on rows `0 .. n-2`, strictly positive superdiagonal `B_{i, i+1} > 0`, and strictly negative last row sum `(c - G'(t)) / v_{n-1} < 0`, a maximum-modulus induction propagating `|w_i| = R` to `i = n - 1` proves `mu.re < 0` for every complex eigenvalue `mu` in ~140 elementary lines.
   - For `c - G'(t) > 0` (middle steady state `x₂`): our exact determinant identity `det(J) = (c - G'(t)) * prod_{r < n-1} (a_r x_r(t))` gives `det(-J) = -det(J) < 0` (since `n` is odd), so `J.charpoly` is monic of positive degree `n` with `charpoly(0) < 0` and `charpoly(x) -> +infinity`; IVT directly produces a strictly positive real eigenvalue `mu > 0` and nonzero real eigenvector `u`.
2. **Elementary All-Odd-Order Attainment Without IFT:**
   - Rather than formalizing Tang and Wang's multi-page implicit-function-theorem perturbation argument (`Theorem 4.4`), we constructed the explicit physical mass-action network `witnessNetwork n m` (`a_i = 4 n m`, `k = 1`, `e_0 = 1/4`, `e_i = 1/(4n)` for `i >= 1`, inflows anchored at `x* = (1, ..., 1)`). A 40-line induction on the linear Taylor jets bounds `G'(1) < 7/4 < 2 <= m = c`, giving `R(1) = 0` and `R'(1) > 0`. Combined with the left/right endpoint limits `R -> +` and `R -> -infinity`, IVT yields three distinct roots `t₁ < 1 < t₃` unconditionally for EVERY odd `n >= 3` and EVERY `m >= 2`.
