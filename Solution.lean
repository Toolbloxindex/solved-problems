module

public import FeliuHelmer

/-!
# At Most Three Positive Steady States in Fully Open Single-Reaction Mass-Action Networks

Complete proofs of the three exported results from Zenodo DOI 10.5281/zenodo.24996497,
delegating to the `FeliuHelmer` library.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open FeliuHelmer

/-- Theorem 1 (Part A), resolving Feliu and Helmer's Conjecture 4.1: every fully open
mass-action network with one reversible reaction and arbitrary positive rate constants
has a finite set of positive steady states of cardinality at most 3 (including degenerate
steady states). -/
theorem feliu_helmer_conjecture_4_1_upper_bound
    {n : ℕ} (a b : Fin n → ℕ) (k_pos k_neg : ℝ)
    (hk_pos : 0 < k_pos) (hk_neg : 0 < k_neg)
    (p q : Fin n → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    let S := posSteadyStates a b k_pos k_neg p q
    S.Finite ∧ S.ncard ≤ 3 :=
  FeliuHelmer.feliu_helmer_conjecture_4_1_upper_bound a b k_pos k_neg hk_pos hk_neg p q hp hq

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
    (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h34 : x₃ ≠ x₄) : False :=
  FeliuHelmer.no_four_distinct_positive_steady_states a b k_pos k_neg hk_pos hk_neg p q hp hq
    x₁ x₂ x₃ x₄ h1 h2 h3 h4 h12 h13 h14 h23 h24 h34

/-- Theorem 1 (Part B), sharpness: for `n = 1`, `a_0 = 2`, `b_0 = 3`, `k_pos = 6`,
`k_neg = 1`, `p_0 = 6`, `q_0 = 11`, there are exactly 3 pairwise distinct positive steady
states (`x_0 = 1, 2, 3`), so the bound 3 is sharp. -/
theorem feliu_helmer_bound_attained (a b : Fin 1 → ℕ) (p q : Fin 1 → ℝ)
    (ha : a 0 = 2) (hb : b 0 = 3) (hp : p 0 = 6) (hq : q 0 = 11) :
    let S := posSteadyStates a b 6 1 p q
    (∃ x₁ x₂ x₃ : Fin 1 → ℝ, x₁ ∈ S ∧ x₂ ∈ S ∧ x₃ ∈ S ∧
      x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃) ∧
    S.Finite ∧ S.ncard = 3 :=
  FeliuHelmer.feliu_helmer_bound_attained a b p q ha hb hp hq

#print axioms feliu_helmer_conjecture_4_1_upper_bound
#print axioms feliu_helmer_no_four_distinct_steady_states
#print axioms feliu_helmer_bound_attained
