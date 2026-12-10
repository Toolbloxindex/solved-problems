# Statement Check: tang-wang-sequestration-three-steady-states

## 1. Original Conjecture & Formalization Scope
- **Reference:** Conjecture 1 of Xiaoxian Tang and Jie Wang, *Discrete Contin. Dyn. Syst. Ser. B* **26**(3), 2021, 1337-1357 (Theorem 1, Lemma 2, and Corollary 3; Zenodo DOI `10.5281/zenodo.25004673`).
- **Exact Hypotheses:** All odd orders `n : ℕ` (`Odd n`, `3 ≤ n`), all integers `m : ℕ` (`2 ≤ m`), and all `N : TangWang.SequestrationNetwork n m` with positive rate constants `a : Fin (n - 1) → ℝ`, `k : ℝ`, `b : Fin n → ℝ`, `e : Fin n → ℝ` (`ha`, `hk`, `hb`, `he`).
- **ODE & Jacobian Fidelity:** `TangWang.ChainParams.hasDerivAt_vectorField_update` proves `N.jacobian` equals the literal partial derivative `HasDerivAt (fun s => N.vectorField (by omega) (Function.update x j s) i) (N.jacobian (by omega) x i j) (x j)`. Note `N.posSteadyStates (by omega)` is the set of strictly positive equilibria of `N.vectorField`.

## 2. Verbatim Definitions & Headline Signatures
```lean
def TangWang.IsHurwitz {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ (μ : ℂ) (u : Fin n → ℂ), u ≠ 0 → M.map Complex.ofReal *ᵥ u = μ • u → μ.re < 0
def TangWang.HasPosRealEigenvalue {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (μ : ℝ) (u : Fin n → ℝ), 0 < μ ∧ u ≠ 0 ∧ M *ᵥ u = μ • u

theorem TangWang.tang_wang_at_most_three_steady_states
    {n m : ℕ} (hn_odd : Odd n) (hn3 : 3 ≤ n) (hm2 : 2 ≤ m)
    (N : SequestrationNetwork n m) :
    let S := N.posSteadyStates (by omega)
    S.Finite ∧ S.ncard ≤ 3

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

theorem TangWang.tang_wang_sublevel_convex
    {n : ℕ} (hn_odd : Odd n) (hn3 : 3 ≤ n) (P : ChainParams n)
    {t₀ : ℝ} (ht₀ : t₀ ∈ P.domChain) (γ : ℝ) :
    Convex ℝ {t ∈ P.domChain | P.anchoredSecant t₀ t < γ}
```
- **Additional Headlines (`TangWang/MainTheorem.lean`):** `TangWang.no_four_distinct_steady_states`, `TangWang.tang_wang_three_implies_all_nondegenerate`, `TangWang.tang_wang_three_stability_signs` (`P.c - deriv P.terminalLoss` signs `-`, `+`, `-`), `TangWang.tang_wang_three_attained_all_odd` (constructive 3-state attainment for all odd `n ≥ 3`, `m ≥ 2`), `TangWang.tang_wang_three_attained_n3`, `TangWang.tang_wang_theorem_1`, and Lemma 2 `TangWang.ChainParams.terminalLoss_third_deriv_pos_of_second_deriv_zero`.

## 3. Axioms, Hygiene & Non-Vacuity
- **Axioms Used:** Strictly `[propext, Classical.choice, Quot.sound]` across all 23 `#print axioms` checks in `scripts/Audit.lean`. Zero `sorry`, `admit`, custom `axiom`, `native_decide`, `unsafe`, `set_option`, or compiler warnings (`-DwarningAsError=true`).
- **Non-Vacuity (`scripts/Audit.lean`):**
  1. `TangWangAudit.nonvacuity_n3_m2_attained`: explicit `SequestrationNetwork 3 2` with 3 positive steady states (`IsHurwitz`, `HasPosRealEigenvalue`, `IsHurwitz`).
  2. `TangWangAudit.nonvacuity_n5_m6_attained`: explicit `SequestrationNetwork 5 6` (Tang-Wang Example 1 order/factor) with 3 nondegenerate steady states.
  3. `TangWangAudit.nonvacuity_n7_m3_signs`: explicit `SequestrationNetwork 7 3` with residual derivative signs `-`, `+`, `-`.
  4. `TangWangAudit.nonvacuity_corollary3_n5`: Corollary 3 on `witnessNetwork 5 6` anchored at `t₀ = 1`, `γ = 3`.
  5. `TangWangAudit.nonvacuity_jacobian_is_literal_deriv`: literal partial derivative identity on `SequestrationNetwork 5 2`.

## 4. One-Command Local Verification
- **Environment:** `leanprover/lean4:v4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`; files `TangWang.lean`, `TangWang/CrntCore.lean`, `TangWang/PositiveChain.lean`, `TangWang/InflectionInduction.lean`, `TangWang/SteadyStates.lean`, `TangWang/MainTheorem.lean`.
```bash
lake build TangWang --offline && lake env lean -DwarningAsError=true scripts/Audit.lean
```
Expected result: exit code `0`, zero warnings, and all 23 `#print axioms` declarations reporting only `[propext, Classical.choice, Quot.sound]`.
