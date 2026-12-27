module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# At Most Three Positive Steady States in Fully Open Single-Reaction Mass-Action Networks

Challenge interface for the resolution of Conjecture 4.1 of Feliu and Helmer
(Zenodo DOI 10.5281/zenodo.24996497).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace FeliuHelmer

/-- Mass-action monomial `x^a = ∏ i, (x i) ^ (a i)`. -/
def monomial {n : ℕ} (x : Fin n → ℝ) (a : Fin n → ℕ) : ℝ :=
  ∏ i, (x i) ^ (a i)

/-- Positive mass-action steady-state predicate for a fully open network with one
reversible reaction `∑ a_i X_i <-> ∑ b_i X_i` (rate constants `k_pos, k_neg`) and
inflows/outflows `0 <-> X_i` (rate constants `p_i, q_i`). -/
def IsPosSteadyState {n : ℕ} (a b : Fin n → ℕ) (k_pos k_neg : ℝ)
    (p q : Fin n → ℝ) (x : Fin n → ℝ) : Prop :=
  (∀ i, 0 < x i) ∧
  ∀ i, ((b i : ℝ) - (a i : ℝ)) * (k_pos * monomial x a - k_neg * monomial x b) +
    p i - q i * x i = 0

/-- The set of all positive mass-action steady states. -/
def posSteadyStates {n : ℕ} (a b : Fin n → ℕ) (k_pos k_neg : ℝ)
    (p q : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x | IsPosSteadyState a b k_pos k_neg p q x}

end FeliuHelmer

open FeliuHelmer

set_option warn.sorry false

/-- Theorem 1 (Part A), resolving Feliu and Helmer's Conjecture 4.1: every fully open
mass-action network with one reversible reaction and arbitrary positive rate constants
has a finite set of positive steady states of cardinality at most 3 (including degenerate
steady states). -/
theorem feliu_helmer_conjecture_4_1_upper_bound
    {n : ℕ} (a b : Fin n → ℕ) (k_pos k_neg : ℝ)
    (hk_pos : 0 < k_pos) (hk_neg : 0 < k_neg)
    (p q : Fin n → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    let S := posSteadyStates a b k_pos k_neg p q
    S.Finite ∧ S.ncard ≤ 3 := by sorry

/-- Explicit four-point corollary: no four pairwise distinct positive mass-action steady
states exist for any fully open single-reversible-reaction network with positive rates. -/
theorem feliu_helmer_no_four_distinct_steady_states
    {n : ℕ} (a b : Fin n → ℕ) (k_pos k_neg : ℝ)
    (hk_pos : 0 < k_pos) (hk_neg : 0 < k_neg)
    (p q : Fin n → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (x₁ x₂ x₃ x₄ : Fin n → ℝ)
    (h1 : IsPosSteadyState a b k_pos k_neg p q x₁)
    (h2 : IsPosSteadyState a b k_pos k_neg p q x₂)
    (h3 : IsPosSteadyState a b k_pos k_neg p q x₃)
    (h4 : IsPosSteadyState a b k_pos k_neg p q x₄)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄)
    (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h34 : x₃ ≠ x₄) : False := by sorry

/-- Theorem 1 (Part B), sharpness: for `n = 1`, `a_0 = 2`, `b_0 = 3`, `k_pos = 6`,
`k_neg = 1`, `p_0 = 6`, `q_0 = 11`, there are exactly 3 pairwise distinct positive steady
states (`x_0 = 1, 2, 3`), so the bound 3 is sharp. -/
theorem feliu_helmer_bound_attained (a b : Fin 1 → ℕ) (p q : Fin 1 → ℝ)
    (ha : a 0 = 2) (hb : b 0 = 3) (hp : p 0 = 6) (hq : q 0 = 11) :
    let S := posSteadyStates a b 6 1 p q
    (∃ x₁ x₂ x₃ : Fin 1 → ℝ, x₁ ∈ S ∧ x₂ ∈ S ∧ x₃ ∈ S ∧
      x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃) ∧
    S.Finite ∧ S.ncard = 3 := by sorry
