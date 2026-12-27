module

public import TangWang

/-!
# Sharp Three-Steady-State Bound and Bistability for Odd-Order Sequestration Networks

Complete proofs of the five exported results from
[Zenodo DOI 10.5281/zenodo.25002955](https://doi.org/10.5281/zenodo.25002955),
delegating to the `TangWang` library.
-/

@[expose] public section

open scoped Matrix
open TangWang

/-- **Theorem 1 (Upper Bound, Conjecture 1 of Tang and Wang 2021):**
For every odd `n ≥ 3`, every integer `m ≥ 2`, and every strictly positive rate vector
`N : SequestrationNetwork n m`, the set `S` of positive mass-action steady states
is finite and satisfies `S.ncard ≤ 3`. -/
theorem tang_wang_at_most_three_steady_states
    {n m : ℕ} (hn_odd : Odd n) (hn3 : 3 ≤ n) (hm2 : 2 ≤ m)
    (N : SequestrationNetwork n m) :
    let S := N.posSteadyStates (Nat.le_of_succ_le hm2)
    S.Finite ∧ S.ncard ≤ 3 :=
  TangWang.tang_wang_at_most_three_steady_states hn_odd hn3 hm2 N

/-- **Theorem 1 (Nondegeneracy and Full Spectral Stability Pattern):**
Whenever an odd-order fully open sequestration network attains three distinct positive
steady states, all three are nondegenerate and, ordered by increasing first coordinate
`x₁ 0 < x₂ 0 < x₃ 0`, the outer two are Hurwitz stable and the middle one is linearly
unstable (admits a strictly positive real eigenvalue). -/
theorem tang_wang_three_spectral_stability
    {n m : ℕ} (hn_odd : Odd n) (hn3 : 3 ≤ n) (hm2 : 2 ≤ m)
    (N : SequestrationNetwork n m)
    (hcard : (N.posSteadyStates (Nat.le_of_succ_le hm2)).ncard = 3) :
    ∃ x₁ x₂ x₃ : Fin n → ℝ,
      x₁ ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn3⟩ <
        x₂ ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn3⟩ ∧
      x₂ ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn3⟩ <
        x₃ ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn3⟩ ∧
      N.posSteadyStates (Nat.le_of_succ_le hm2) = {x₁, x₂, x₃} ∧
      (N.jacobian (Nat.le_of_succ_le hm2) x₁).det ≠ 0 ∧
      (N.jacobian (Nat.le_of_succ_le hm2) x₂).det ≠ 0 ∧
      (N.jacobian (Nat.le_of_succ_le hm2) x₃).det ≠ 0 ∧
      IsHurwitz (N.jacobian (Nat.le_of_succ_le hm2) x₁) ∧
      HasPosRealEigenvalue (N.jacobian (Nat.le_of_succ_le hm2) x₂) ∧
      IsHurwitz (N.jacobian (Nat.le_of_succ_le hm2) x₃) :=
  TangWang.tang_wang_three_spectral_stability hn_odd hn3 hm2 N hcard

/-- **Theorem 1 (Unconditional Attainment for All Odd Orders):**
For every odd `n ≥ 3` and every integer `m ≥ 2`, there exists a positive mass-action rate
vector `N : SequestrationNetwork n m` attaining exactly 3 distinct nondegenerate positive
steady states with stability pattern (Hurwitz stable, linearly unstable, Hurwitz stable). -/
theorem tang_wang_three_attained_all_odd
    {n m : ℕ} (hn_odd : Odd n) (hn3 : 3 ≤ n) (hm2 : 2 ≤ m) :
    ∃ (N : SequestrationNetwork n m) (x₁ x₂ x₃ : Fin n → ℝ),
      (N.posSteadyStates (Nat.le_of_succ_le hm2)).Finite ∧
      (N.posSteadyStates (Nat.le_of_succ_le hm2)).ncard = 3 ∧
      x₁ ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn3⟩ <
        x₂ ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn3⟩ ∧
      x₂ ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn3⟩ <
        x₃ ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn3⟩ ∧
      N.posSteadyStates (Nat.le_of_succ_le hm2) = {x₁, x₂, x₃} ∧
      (N.jacobian (Nat.le_of_succ_le hm2) x₁).det ≠ 0 ∧
      (N.jacobian (Nat.le_of_succ_le hm2) x₂).det ≠ 0 ∧
      (N.jacobian (Nat.le_of_succ_le hm2) x₃).det ≠ 0 ∧
      IsHurwitz (N.jacobian (Nat.le_of_succ_le hm2) x₁) ∧
      HasPosRealEigenvalue (N.jacobian (Nat.le_of_succ_le hm2) x₂) ∧
      IsHurwitz (N.jacobian (Nat.le_of_succ_le hm2) x₃) :=
  TangWang.tang_wang_three_attained_all_odd hn_odd hn3 hm2

/-- **Corollary 3 (Convexity of Anchored Secant Sublevel Sets):**
For every odd `n ≥ 3`, positive `P : ChainParams n`, anchor `t₀ ∈ P.domChain`, and level `γ`,
the strict lower sublevel set `{t ∈ P.domChain | P.anchoredSecant t₀ t < γ}` is convex. -/
theorem tang_wang_sublevel_convex
    {n : ℕ} (hn_odd : Odd n) (hn3 : 3 ≤ n) (P : ChainParams n)
    {t₀ : ℝ} (ht₀ : t₀ ∈ P.domChain) (γ : ℝ) :
    Convex ℝ {t ∈ P.domChain | P.anchoredSecant t₀ t < γ} :=
  TangWang.tang_wang_sublevel_convex hn_odd hn3 P ht₀ γ

/-- **ODE and Jacobian Fidelity:**
For every `n ≥ 3`, `m ≥ 1`, physical network `N : SequestrationNetwork n m`, and state `x`,
entry `(i, j)` of `N.jacobian` is literally the partial derivative `∂(N.vectorField · i)/∂x_j` at `x`. -/
theorem tang_wang_jacobian_is_literal_deriv
    {n m : ℕ} (hn3 : 3 ≤ n) (hm : 1 ≤ m)
    (N : SequestrationNetwork n m) (x : Fin n → ℝ) (i j : Fin n) :
    HasDerivAt (fun s => N.vectorField hm (Function.update x j s) i)
      (N.jacobian hm x i j) (x j) :=
  (N.toChainParams hm).hasDerivAt_vectorField_update hn3 x i j

#print axioms _root_.tang_wang_at_most_three_steady_states
#print axioms _root_.tang_wang_three_spectral_stability
#print axioms _root_.tang_wang_three_attained_all_odd
#print axioms _root_.tang_wang_sublevel_convex
#print axioms _root_.tang_wang_jacobian_is_literal_deriv
