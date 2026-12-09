# Verification Report: `feliu_helmer_crnt` (Feliu-Helmer Conjecture 4.1)

- **Target Manuscript:** `/srv/lts-research/campaigns/feliu-helmer-fewnomial-crnt-three/RESULT.md` (Theorem 1, resolving Elisenda Feliu and Martin Helmer, *Bulletin of Mathematical Biology* **81**, 2019, 1089-1121, Conjecture 4.1; arXiv:1807.02991v2; Zenodo DOI `10.5281/zenodo.24996497`).
- **Project Root:** `/root/.gemini/antigravity-cli/brain/102c1cc0-7986-4f3a-9ab9-a33d79aefd87/scratch/lean-proto-feliu-helmer/`
- **Date:** 2026-12-09
- **Status:** **PASS** (100% machine-checked, 0 `sorry`, 0 `admit`, 0 custom `axiom`, 0 `native_decide`, 0 `unsafe`, 0 warnings under `-DwarningAsError=true`).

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
   cd /root/.gemini/antigravity-cli/brain/102c1cc0-7986-4f3a-9ab9-a33d79aefd87/scratch/lean-proto-feliu-helmer
   rm -rf .lake/build
   LEAN_NUM_THREADS=2 nice -n 10 lake build FeliuHelmer --offline
   ```
   - **Result:** Exit code `0`, `Build completed successfully (2157 jobs).`, **15.586s real** (`24.243s user`, `3.899s sys`), 0 errors, 0 warnings.

2. **Non-Vacuity and Axiom Audit (`scripts/Audit.lean`):**
   ```bash
   export PATH="$HOME/.elan/bin:$PATH"
   cd /root/.gemini/antigravity-cli/brain/102c1cc0-7986-4f3a-9ab9-a33d79aefd87/scratch/lean-proto-feliu-helmer
   LEAN_NUM_THREADS=2 nice -n 10 lake env lean -DwarningAsError=true scripts/Audit.lean
   ```
   - **Result:** Exit code `0`, 0 errors, 0 warnings; all 22 audited declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.

3. **Zero-Cheat Grep Check:**
   ```bash
   grep -rnE '\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial)\b' \
     FeliuHelmer.lean FeliuHelmer/ scripts/
   ```
   - **Result:** `0` matches.

## 2. File-by-File Module and LOC Summary

| File | LOC | Role |
|---|---:|---|
| `FeliuHelmer.lean` | 3 | Root library importer |
| `FeliuHelmer/CrntCore.lean` | 747 | Reusable CRNT primitives, Rolle root-counting on convex intervals, `HasDeriv3On` / `NonnegDeriv3On` product and affine-power calculus, log-barrier and affine-ratio curvature lemmas |
| `FeliuHelmer/FluxReduction.lean` | 411 | Bundled `OpenReactionData`, `d = 0` singleton case, exact flux bijection `flux_bijOn`, strict monotonicity `strictMonoOn_w`, `w(0) = 1` uniqueness, orientation swap for `w(0) > 1`, convex localization interval `J` |
| `FeliuHelmer/MainTheorem.lean` | 349 | Logarithmic flux function `logFlux`, `G'' < 0` strict concavity assembly, Part A universal upper bound, four-point corollary, Part B `n = 1` sharpness and exact attainment |
| `scripts/Audit.lean` | 132 | 6 concrete non-vacuity checks across all regimes plus 22 `#print axioms` checks |
| **Total Library** | **1,510** | **747 LOC reusable `CrntCore.lean` (49.5%) + 760 LOC problem-specific + 3 LOC root** |
| **Total Project** | **1,642** | **Including audit script** |

## 3. Exact Exported Headline Signatures

```lean
def FeliuHelmer.monomial {n : ℕ} (x : Fin n → ℝ) (a : Fin n → ℕ) : ℝ :=
  ∏ i, (x i) ^ (a i)

def FeliuHelmer.IsPosSteadyState {n : ℕ} (a b : Fin n → ℕ) (k_pos k_neg : ℝ)
    (p q : Fin n → ℝ) (x : Fin n → ℝ) : Prop :=
  (∀ i, 0 < x i) ∧
  ∀ i, ((b i : ℝ) - (a i : ℝ)) * (k_pos * monomial x a - k_neg * monomial x b) +
    p i - q i * x i = 0

def FeliuHelmer.posSteadyStates {n : ℕ} (a b : Fin n → ℕ) (k_pos k_neg : ℝ)
    (p q : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x | IsPosSteadyState a b k_pos k_neg p q x}

theorem FeliuHelmer.feliu_helmer_conjecture_4_1_upper_bound
    {n : ℕ} (a b : Fin n → ℕ) (k_pos k_neg : ℝ)
    (hk_pos : 0 < k_pos) (hk_neg : 0 < k_neg)
    (p q : Fin n → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    let S := posSteadyStates a b k_pos k_neg p q
    S.Finite ∧ S.ncard ≤ 3

theorem FeliuHelmer.no_four_distinct_positive_steady_states
    {n : ℕ} (a b : Fin n → ℕ) (k_pos k_neg : ℝ)
    (hk_pos : 0 < k_pos) (hk_neg : 0 < k_neg)
    (p q : Fin n → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (x₁ x₂ x₃ x₄ : Fin n → ℝ)
    (h1 : IsPosSteadyState a b k_pos k_neg p q x₁)
    (h2 : IsPosSteadyState a b k_pos k_neg p q x₂)
    (h3 : IsPosSteadyState a b k_pos k_neg p q x₃)
    (h4 : IsPosSteadyState a b k_pos k_neg p q x₄)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄)
    (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h34 : x₃ ≠ x₄) : False

theorem FeliuHelmer.feliu_helmer_bound_attained (a b : Fin 1 → ℕ) (p q : Fin 1 → ℝ)
    (ha : a 0 = 2) (hb : b 0 = 3) (hp : p 0 = 6) (hq : q 0 = 11) :
    let S := posSteadyStates a b 6 1 p q
    (∃ x₁ x₂ x₃ : Fin 1 → ℝ, x₁ ∈ S ∧ x₂ ∈ S ∧ x₃ ∈ S ∧
      x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃) ∧
    S.Finite ∧ S.ncard = 3

theorem FeliuHelmer.feliu_helmer_bound_attained_concrete :
    let a : Fin 1 → ℕ := fun _ => 2
    let b : Fin 1 → ℕ := fun _ => 3
    let p : Fin 1 → ℝ := fun _ => 6
    let q : Fin 1 → ℝ := fun _ => 11
    let S := posSteadyStates a b 6 1 p q
    (∃ x₁ x₂ x₃ : Fin 1 → ℝ, x₁ ∈ S ∧ x₂ ∈ S ∧ x₃ ∈ S ∧
      x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃) ∧
    S.Finite ∧ S.ncard = 3
```

## 4. Verbatim `#print axioms` Output

```text
'FeliuHelmer.feliu_helmer_conjecture_4_1_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FeliuHelmer.no_four_distinct_positive_steady_states' depends on axioms: [propext, Classical.choice, Quot.sound]
'FeliuHelmer.feliu_helmer_bound_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
'FeliuHelmer.feliu_helmer_bound_attained_concrete' depends on axioms: [propext, Classical.choice, Quot.sound]
'FeliuHelmer.finite_and_ncard_le_iff_no_strictMono' depends on axioms: [propext, Classical.choice, Quot.sound]
'FeliuHelmer.rolle_ncard_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'FeliuHelmer.zeros_ncard_le_two_of_second_deriv_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
'FeliuHelmer.zeros_ncard_le_one_of_deriv_pos_at_zeros' depends on axioms: [propext, Classical.choice, Quot.sound]
'FeliuHelmer.nonnegDeriv3On_finset_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
'FeliuHelmer.posDeriv3On_affine_neg_zpow' depends on axioms: [propext, Classical.choice, Quot.sound]
'FeliuHelmer.nonnegDeriv3On_affine_zpow' depends on axioms: [propext, Classical.choice, Quot.sound]
'FeliuHelmer.logBarrier_derivs' depends on axioms: [propext, Classical.choice, Quot.sound]
'FeliuHelmer.OpenReactionData.flux_bijOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'FeliuHelmer.OpenReactionData.strictMonoOn_w' depends on axioms: [propext, Classical.choice, Quot.sound]
'FeliuHelmer.OpenReactionData.fluxRoots_eq_J_roots_of_w_zero_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'FeliuHelmer.OpenReactionData.convex_J' depends on axioms: [propext, Classical.choice, Quot.sound]
'FeliuHelmerAudit.nonvacuity_n_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'FeliuHelmerAudit.nonvacuity_stoich_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'FeliuHelmerAudit.nonvacuity_w_zero_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'FeliuHelmerAudit.nonvacuity_swapped_attainment' depends on axioms: [propext, Classical.choice, Quot.sound]
'FeliuHelmerAudit.nonvacuity_mixed_sign_two_species' depends on axioms: [propext, Classical.choice, Quot.sound]
'FeliuHelmerAudit.nonvacuity_attainment_vec' depends on axioms: [propext, Classical.choice, Quot.sound]
```
