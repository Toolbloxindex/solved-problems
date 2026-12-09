# Verification Report: `conradi_erk` (Conradi-Obatake-Shiu-Tang ERK Multistationarity and Stability)

- **Target Manuscript:** `/srv/lts-research/campaigns/conradi-obatake-shiu-tang-erk-three-steady-states/RESULT.md` (Theorem 1 and Theorem 2; Zenodo DOI `10.5281/zenodo.25002165`), settling Conjecture 6.2 of Carsten Conradi, Nida Obatake, Anne Shiu, and Xiaoxian Tang (*J. Math. Biol.* **82**, 2021, `arXiv:1910.14452`), sharpening the full ERK bound from `7` to `5`, and proving the sharp `k_on = 0` 3-steady-state and at-most-2 exponentially stable steady-states theorems (Conjecture 5.10 of Nida Obatake, Anne Shiu, Xiaoxian Tang, and Angélica Torres, *J. Math. Biol.* **79**, 2019, `arXiv:1903.02617`).
- **Project Root:** `/root/.gemini/antigravity-cli/brain/102c1cc0-7986-4f3a-9ab9-a33d79aefd87/scratch/lean-proto-conradi-erk/`
- **Date:** 2026-12-09
- **Status:** **PASS** (100% machine-checked, 0 `sorry`, 0 `admit`, 0 custom `axiom`, 0 `native_decide`, 0 `unsafe`, 0 `set_option`, 0 warnings under `-DwarningAsError=true`).
- **End-to-End Wall-Clock Time:** **65m 35s** (`2026-12-09T12:33:27Z` to `2026-12-09T13:39:02Z`, including the full unconditional 12x12 literal-Jacobian exponential-stability proof without Brouwer degree theory).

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
   cd /root/.gemini/antigravity-cli/brain/102c1cc0-7986-4f3a-9ab9-a33d79aefd87/scratch/lean-proto-conradi-erk
   rm -rf .lake/build
   /usr/bin/time -p bash -c 'LEAN_NUM_THREADS=2 nice -n 10 lake build ConradiErk --offline'
   ```
   - **Result:** Exit code `0`, `Build completed successfully (2891 jobs).`, **77.34s real** (`290.37s user`, `11.33s sys`), 0 errors, 0 warnings.

2. **Non-Vacuity and Axiom Audit (`scripts/Audit.lean`):**
   ```bash
   export PATH="$HOME/.elan/bin:$PATH"
   cd /root/.gemini/antigravity-cli/brain/102c1cc0-7986-4f3a-9ab9-a33d79aefd87/scratch/lean-proto-conradi-erk
   LEAN_NUM_THREADS=2 nice -n 10 lake env lean -DwarningAsError=true scripts/Audit.lean
   ```
   - **Result:** Exit code `0`, 0 errors, 0 warnings; all 36 audited declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.

3. **Zero-Cheat Grep Check:**
   ```bash
   grep -rnE '\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial|set_option)\b' \
     ConradiErk.lean ConradiErk/ scripts/
   ```
   - **Result:** `0` matches.

## 2. File-by-File Module and LOC Summary

| File | LOC | Role |
|---|---:|---|
| `ConradiErk.lean` | 4 | Root library importer |
| `ConradiErk/PolyRootCore.lean` | 735 | Domain-agnostic reusable core: cardinality transfer, monotonicity uniqueness, forced-inadmissible-root subtraction, real polynomial root parity (`even_card_pos_roots`), odd-degree positive-root bound (`posRoots_ncard_le_of_odd_deg`), max-root factorization (`odd_deg_max_pos_roots_factor`), nearest-root IVT lemmas (`exists_inadmissible_interval_right`/`left`), multiplicity-2 factor subtraction (`quotient_of_sq_dvd`), and monic real Hurwitz constant-term sign (`eval_zero_pos_of_monic_roots_re_neg`) |
| `ConradiErk/RatioReduction.lean` | 993 | Literal 12-species 18-rate mass-action ODEs (`erkVectorField`), 3 conservation laws, regimes (`IsCorePos`, `IsMinimal`, `IsFull`, `IsFullNoLon`, `IsFullNoKon`), kinase-phosphatase involution (`swapRates`, `swapSpecies`, `erkPosSteadyStates_swap_bijOn`), unconditional proof of OSTT Proposition 3.1 (`erkVectorField_zero_iff_effective`), ratio polynomials `ratioD`/`ratioA`/`ratioB`/`ratioC` for `m = 1` (`a6 = 0`) and `m = 2` (`a6 > 0`), and exact bijection `erk_ratio_bijOn` |
| `ConradiErk/MainTheorem.lean` | 866 | Polynomial eliminants `elimQ`, `elimH`, `elimP`; Master `2*m + 1` theorem `erk_ratio_system_upper_bound` (both regular `r != E/F` IVT subtraction and exceptional `r = E/F` multiplicity-2 + fiber monotonicity); Theorem 1 (`conradi_erk_conj_6_2_upper_bound`, `conradi_erk_no_four_steady_states`, `conradi_erk_conj_6_2_attained`); Theorem 2 (`full_erk_at_most_five`, `full_erk_no_lon_at_most_three`, `full_erk_no_kon_at_most_three`, `full_erk_no_kon_attained`) |
| `ConradiErk/Stability.lean` | 1,989 | Explicit 12x12 Jacobian (`erkJacobian`) verified as literal Fréchet derivative (`hasFDerivAt_erkVectorField`); coordinate-free exponential stability on 9D `ker W` (`IsExpStable`, `isExpStable_swap`); Hurwitz reduced-determinant sign (`det_erkReducedJacobian_neg_of_isExpStable`); exact 9x9 block-triangular determinant (`det_erkJacR_eq`, `det_erkJacR_neg`); exact Schur complement (`det_erkReducedJacobian_mul_z_eq`); universal regular identity `det(M_3) * Q(r) * D(r) + P'(r) = 0` (`det_ratioJacM3_regular_identity`); exceptional-fiber exact factorization (`det_ratioJacM3_and_Ptilde_exceptional`); and `minimal_erk_at_most_two_stable`, `full_erk_no_lon_at_most_two_stable`, `full_erk_no_kon_at_most_two_stable` |
| `scripts/Audit.lean` | 184 | 7 concrete non-vacuity checks across all regimes (`m = 0`, `m = 1` exceptional fiber `Q(e) = 0`, Theorem 1 attainment + stability, full 18-rate ERK, Theorem 2 `k_on = 0` 17-rate attainment + stability, `S = 0` boundary, literal Fréchet derivative) plus 36 `#print axioms` checks |
| **Total Library** | **4,587** | **735 LOC domain-agnostic `PolyRootCore.lean` (16.0%) + 3,848 LOC ERK problem-specific + 4 LOC root** |
| **Total Project** | **4,771** | **Including audit script** |

## 3. Exact Exported Headline Signatures

```lean
-- Literal 12-species 18-rate mass-action ODE system and steady-state sets
def ConradiErk.erkVectorField (R : ErkRates) (x : Fin 12 → ℝ) : Fin 12 → ℝ
def ConradiErk.IsErkPosSteadyState (R : ErkRates) (S E F : ℝ) (x : Fin 12 → ℝ) : Prop :=
  (∀ i, 0 < x i) ∧ (∀ i, erkVectorField R x i = 0) ∧
  substrateTotal x = S ∧ kinaseTotal x = E ∧ phosphataseTotal x = F
def ConradiErk.erkPosSteadyStates (R : ErkRates) (S E F : ℝ) : Set (Fin 12 → ℝ)
def ConradiErk.IsExpStable (R : ErkRates) (x : Fin 12 → ℝ) : Prop :=
  ∀ (μ : ℂ) (v : Fin 12 → ℂ),
    v ≠ 0 → InStoichSubspace v →
    (erkJacobian R x).map Complex.ofReal *ᵥ v = μ • v → μ.re < 0
def ConradiErk.erkExpStableSteadyStates (R : ErkRates) (S E F : ℝ) : Set (Fin 12 → ℝ) :=
  {x ∈ erkPosSteadyStates R S E F | IsExpStable R x}

-- Master Polynomial-Ratio Counting Theorem (all degrees m >= 0)
theorem ConradiErk.erk_ratio_system_upper_bound
    (m : ℕ) (D A B C_p : Polynomial ℝ) (S E F : ℝ)
    (hS : 0 < S) (hE : 0 < E) (hF : 0 < F)
    (hD_pos : ∀ r ≥ 0, 0 < D.eval r)
    (hA_pos : ∀ r ≥ 0, 0 < A.eval r)
    (hB_pos : ∀ r ≥ 0, 0 < B.eval r)
    (hC_pos : ∀ r ≥ 0, 0 < C_p.eval r)
    (hA_deg : A.natDegree ≤ m)
    (hB_deg : B.natDegree = m)
    (hC_deg : C_p.natDegree = m + 1)
    (hB_lead : 0 < B.leadingCoeff)
    (hC_lead : 0 < C_p.leadingCoeff) :
    let T := RatioSystem D A B C_p S E F
    T.Finite ∧ T.ncard ≤ 2 * m + 1

-- Theorem 1: Minimally Bistable ERK Subnetwork (Conjecture 6.2 of COST 2021)
theorem ConradiErk.conradi_erk_conj_6_2_upper_bound {R : ErkRates} (h : R.IsMinimal) (S E F : ℝ) :
    let X := erkPosSteadyStates R S E F
    X.Finite ∧ X.ncard ≤ 3

theorem ConradiErk.conradi_erk_no_four_steady_states {R : ErkRates} (h : R.IsMinimal) (S E F : ℝ)
    {x₁ x₂ x₃ x₄ : Fin 12 → ℝ}
    (h1 : IsErkPosSteadyState R S E F x₁) (h2 : IsErkPosSteadyState R S E F x₂)
    (h3 : IsErkPosSteadyState R S E F x₃) (h4 : IsErkPosSteadyState R S E F x₄)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄)
    (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h34 : x₃ ≠ x₄) : False

theorem ConradiErk.conradi_erk_conj_6_2_attained :
    let X := erkPosSteadyStates minimalWitnessRates 46 13 13
    (∃ x₁ x₂ x₃ : Fin 12 → ℝ, x₁ ∈ X ∧ x₂ ∈ X ∧ x₃ ∈ X ∧
      x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃) ∧
    X.Finite ∧ X.ncard = 3

-- Theorem 2: Full ERK Network (7 -> 5) and k_on = 0 / l_on = 0 Sharp Bounds
theorem ConradiErk.full_erk_at_most_five {R : ErkRates} (h : R.IsFull) (S E F : ℝ) :
    let X := erkPosSteadyStates R S E F
    X.Finite ∧ X.ncard ≤ 5

theorem ConradiErk.full_erk_no_lon_at_most_three {R : ErkRates} (h : R.IsFullNoLon) (S E F : ℝ) :
    let X := erkPosSteadyStates R S E F
    X.Finite ∧ X.ncard ≤ 3

theorem ConradiErk.full_erk_no_kon_at_most_three {R : ErkRates} (h : R.IsFullNoKon) (S E F : ℝ) :
    let X := erkPosSteadyStates R S E F
    X.Finite ∧ X.ncard ≤ 3

theorem ConradiErk.full_erk_no_kon_attained :
    let X := erkPosSteadyStates fullNoKonWitnessRates 46 13 13
    (∃ x₁ x₂ x₃ : Fin 12 → ℝ, x₁ ∈ X ∧ x₂ ∈ X ∧ x₃ ∈ X ∧
      x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃) ∧
    X.Finite ∧ X.ncard = 3

-- Unconditional Literal-Jacobian Exponential Stability Bounds (<= 2 Stable)
theorem ConradiErk.hasFDerivAt_erkVectorField (R : ErkRates) (x : Fin 12 → ℝ) :
    HasFDerivAt (erkVectorField R)
      (Matrix.toLin' (erkJacobian R x)).toContinuousLinearMap x

theorem ConradiErk.minimal_erk_at_most_two_stable {R : ErkRates} (h : R.IsMinimal) (S E F : ℝ) :
    let X_stab := erkExpStableSteadyStates R S E F
    X_stab.Finite ∧ X_stab.ncard ≤ 2

theorem ConradiErk.full_erk_no_lon_at_most_two_stable {R : ErkRates} (h : R.IsFullNoLon) (S E F : ℝ) :
    let X_stab := erkExpStableSteadyStates R S E F
    X_stab.Finite ∧ X_stab.ncard ≤ 2

theorem ConradiErk.full_erk_no_kon_at_most_two_stable {R : ErkRates} (h : R.IsFullNoKon) (S E F : ℝ) :
    let X_stab := erkExpStableSteadyStates R S E F
    X_stab.Finite ∧ X_stab.ncard ≤ 2
```

## 4. Verbatim `#print axioms` Output

```text
'ConradiErk.erk_ratio_system_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConradiErk.erk_core_no_lon_at_most_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConradiErk.conradi_erk_conj_6_2_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConradiErk.conradi_erk_no_four_steady_states' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConradiErk.conradi_erk_conj_6_2_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConradiErk.full_erk_at_most_five' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConradiErk.full_erk_no_lon_at_most_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConradiErk.full_erk_no_kon_at_most_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConradiErk.full_erk_no_kon_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConradiErk.ratioSystem_m1_at_most_two_pos_detM3' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConradiErk.erk_core_no_lon_at_most_two_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConradiErk.minimal_erk_at_most_two_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConradiErk.full_erk_no_lon_at_most_two_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConradiErk.full_erk_no_kon_at_most_two_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConradiErk.even_card_pos_roots' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConradiErk.card_pos_roots_le_of_odd_deg' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConradiErk.posRoots_ncard_le_of_odd_deg' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConradiErk.odd_deg_max_pos_roots_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConradiErk.exists_inadmissible_interval_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConradiErk.exists_inadmissible_interval_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConradiErk.quotient_of_sq_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConradiErk.eval_zero_pos_of_monic_roots_re_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConradiErk.erkVectorField_zero_iff_effective' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConradiErk.erk_ratio_bijOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConradiErk.hasFDerivAt_erkVectorField' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConradiErk.det_erkReducedJacobian_neg_of_isExpStable' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConradiErk.det_erkJacR_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConradiErk.det_erkReducedJacobian_mul_z_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConradiErk.det_ratioJacM3_regular_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConradiErkAudit.nonvacuity_m_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConradiErkAudit.nonvacuity_exceptional_fiber' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConradiErkAudit.nonvacuity_minimal_erk_attainment_and_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ConradiErkAudit.nonvacuity_full_erk_five' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConradiErkAudit.nonvacuity_full_no_kon_attainment_and_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ConradiErkAudit.nonvacuity_boundary_nonpos_total' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConradiErkAudit.nonvacuity_frechet_jacobian' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 5. Lab 2.1 Experiment #1 (Refinement Phase): Honest Assessment of `PolyRootCore.lean`

### Quantitative Measurement

Following the candid audit of `NEON-STRIKE-45` (where copying the unsplit 747-LOC `FeliuHelmer/CrntCore.lean` yielded only 20.5% direct declaration reuse and 35.5% active LOC), this project implemented the refinement phase: extract **only** the clean domain-agnostic cardinality/monotonicity core from `FeliuHelmer/CrntCore.lean` (~55 LOC, 0 single-paper network definitions) and build a dedicated, 100% domain-agnostic `PolyRootCore.lean` (735 LOC).

- **Total declarations in `PolyRootCore.lean`:** `20`
- **Directly called outside `PolyRootCore.lean`:** **14 / 20 (70.0%)** (`MainTheorem.lean` and/or `Stability.lean`)
- **Transitively called inside `PolyRootCore.lean`:** **5 / 20 (25.0%)** (`no_injective_into_of_ncard_le`, `exists_eval_pos_of_leadingCoeff_pos`, `even_card_pos_roots`, `card_pos_roots_le_of_odd_deg`, `prod_X_sub_C_dvd_of_isRoot`)
- **Active declarations / LOC:** **19 / 20 (95.0%)** declarations and **726 / 735 LOC (98.8%)** active (only one 9-LOC convenience wrapper `finite_and_ncard_le_of_bijOn` went unused because callers standardized on `finite_and_ncard_le_of_injOn` and `finite_and_ncard_eq_of_bijOn`).
- **Domain coupling:** **0%** ERK-specific types, rate structures, or mass-action equations inside `PolyRootCore.lean`.

### Section-by-Section Assessment

| `PolyRootCore.lean` Section | LOC | Direct + Transitive Use | Cross-Paper Reusability |
|---|---:|---:|---|
| 1. Cardinality transfer, monotonicity uniqueness, root subtraction | 127 | 9/10 decls | High: directly reusable in any CRNT steady-state counting proof (4 of the 10 carried cleanly from `FeliuHelmer/CrntCore.lean`) |
| 2. Real polynomial root parity & odd-degree positive-root bound | 135 | 4/4 decls | High: universal real-algebraic tool (`P(0) > 0, lead > 0, odd deg` => `<= deg - 1` positive roots) |
| 3. Max-root factorization & derivative evaluation | 102 | 3/3 decls | High: general tool for alternating derivative signs at simple roots of any real polynomial attaining maximal root count |
| 4. Nearest-root IVT forced-inadmissible-root lemmas | 145 | 2/2 decls | Medium-High: reusable whenever a rational/polynomial eliminant requires sign agreement of a side polynomial `H` on `(0, e)` or `(e, +inf)` |
| 5. Multiplicity-2 factor subtraction (`(X - C e)^2 ∣ P`) | 57 | 1/1 decl | High: universal algebraic multiplicity drop for exceptional ratios/bifurcation fibers |
| 6. Monic real Hurwitz polynomial constant-term sign | 133 | 1/1 decl | Very High: turns complex-eigenvalue Hurwitz stability into `(-1)^n det(J) > 0` for any `n x n` real Jacobian |

### Candid Verdict

- **Did the refinement fix the `CrntCore.lean` bloat problem?** **Yes, decisively.** Active code jumped from **35.5%** (`NEON-STRIKE-45`) to **98.8%** (`NEON-STRIKE-46`), with zero namespace collisions and zero dead single-paper boilerplate.
- **Honest scope caveat:** Although `PolyRootCore.lean` grew to 735 LOC (larger than the 150-250 LOC target if only upper bounds had been formalized), ~380 LOC of that growth (`odd_deg_max_pos_roots_factor`, `derivative_eval_prod_X_sub_C_mul`, `exists_inadmissible_interval_right`/`left`, and `eval_zero_pos_of_monic_roots_re_neg`) directly powered BOTH `MainTheorem.lean` and the unconditional zero-Brouwer-degree stability proof in `Stability.lean`. Every single lemma in `PolyRootCore.lean` is genuinely domain-agnostic and immediately reusable across future polynomial-elimination CRNT formalizations.

## 6. Key Proof-Engineering Breakthroughs

1. **Unconditional Zero-Brouwer-Degree Exponential Stability (`Stability.lean`):**
   - `RESULT.md` Section 4 derives the at-most-2 stable steady states bound for `k_on = 0` via 9D Brouwer degree theory (Conradi-Feliu-Mincheva-Wiuf / OSTT Proposition 2.1, unavailable in Mathlib).
   - We eliminated the Brouwer-degree dependency completely via an exact algebraic reduction from the literal 12x12 Fréchet Jacobian (`hasFDerivAt_erkVectorField`):
     1. `IsExpStable R x` on 9D `ker W` forces `(erkReducedJacobian R x).det < 0` (`det_erkReducedJacobian_neg_of_isExpStable` via `eval_zero_pos_of_monic_roots_re_neg`).
     2. Three even permutations and a unit lower-triangular factor reduce `erkJacR R x` to diagonal blocks of sizes `1, 3, 1, 2, 2`, giving an exact closed-form negative determinant `det_erkJacR_eq` / `det_erkJacR_neg`.
     3. Exact block Schur complement `det_erkReducedJacobian_mul_z_eq` yields `(erkReducedJacobian R x).det * z = (ratioJacM3 ...).det * (erkJacR R x).det`, reducing exponential stability strictly to `0 < det(ratioJacM3)`.
     4. Universal regular identity `det_ratioJacM3_regular_identity` proves `det(ratioJacM3) * Q(r) * D(r) + P'(r) = 0`, giving `0 < det(ratioJacM3) <-> (E - r*F) * P'(r) < 0` on regular fibers.
     5. Exact exceptional-fiber factorization `det_ratioJacM3_and_Ptilde_exceptional` proves `det(ratioJacM3) = Xfac * Mfac` and `Ptilde(e) = Xfac * Yfac` with `Mfac > 0` and `Yfac > 0` (when `m = 1` and a regular state exists), giving `0 < det(ratioJacM3) <-> 0 < Ptilde(e)`.
     6. At `ncard = 3` (`m = 1`), alternating derivative signs of `P` (regular case) or `Ptilde` (exceptional case) force at least one of the 3 states to have `det(ratioJacM3) < 0`, proving `minimal_erk_at_most_two_stable`, `full_erk_no_lon_at_most_two_stable`, and (via `isExpStable_swap`) `full_erk_no_kon_at_most_two_stable` unconditionally.
2. **Exact 17-Positive-Rate `k_on = 0` Attainment Witness (`full_erk_no_kon_attained`):**
   - Doubling `(k1, l1, m2, n1)` and setting `(k2, l2, m1, n2) = (k3, l3, m3, n3)` preserves all 13 effective parameters identically while making all 17 non-`l_on` rates strictly positive; applying `swapRates` yields an explicit rational 17-positive-rate `k_on = 0` witness attaining exact cardinality `3` at `(S, E, F) = (46, 13, 13)`.
