module

public import BehrendGogMagog

/-!
# Gog and Magog pentagon counts agree for every parameter triple in Gangl's Conjecture 6.6

This module proves the five theorems matching `Challenge.lean`, backed by the complete
`BehrendGogMagog` formalization of [the manuscript](https://doi.org/10.5281/zenodo.25048649).
-/

@[expose] public section

open BehrendGogMagog

/-- Theorem 1.1 (Original-Coordinate Form, Gangl Conjecture 6.6): for every admissible triple
`(n, l, r)` in `OrigDomain`, with `k = r + 2 - n`, the sets of `(n, k, r - l)`-Magog pentagons
and `(n, k, l + 1)`-Gog pentagons are finite and have the same cardinality. -/
theorem behrend_fischer_gangl_orig_domain {n : ℕ} {l r : ℤ} (hdom : OrigDomain n l r) :
    Finite (MagogPentagon n (r + 2 - (n : ℤ)).toNat (r - l).toNat) ∧
    Finite (GogPentagon n (r + 2 - (n : ℤ)).toNat (l + 1).toNat) ∧
    Nat.card (MagogPentagon n (r + 2 - (n : ℤ)).toNat (r - l).toNat) =
      Nat.card (GogPentagon n (r + 2 - (n : ℤ)).toNat (l + 1).toNat) := by
  refine ⟨Finite.of_fintype _, Finite.of_fintype _, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact theorem_1_1_orig_domain hdom

/-- Theorem 1.1 (Width-Coordinate Form, eq. (1.2)): for every `(n, k, l)` satisfying
`WidthDomain n k l` (`1 ≤ l ≤ k` and `k + l + 1 ≤ n`), the sets of `(n, k, l + 1)`-Gog pentagons
and `(n, k, n + k - 2 - l)`-Magog pentagons are finite and have the same cardinality. -/
theorem behrend_fischer_gangl_width_domain {n k l : ℕ} (hdom : WidthDomain n k l) :
    Finite (GogPentagon n k (l + 1)) ∧
    Finite (MagogPentagon n k (n + k - 2 - l)) ∧
    Nat.card (GogPentagon n k (l + 1)) =
      Nat.card (MagogPentagon n k (n + k - 2 - l)) := by
  refine ⟨Finite.of_fintype _, Finite.of_fintype _, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact theorem_1_1_width_domain hdom

/-- Theorem 1.2 (Deformed Determinant Identity, eq. (1.3)): for every `k ≥ 1` and `l ≤ k`,
`Δ * H_f = D_f * H_0` holds in `ℤ[x_1, ..., x_k]` for the cutoff vector `f = cutoffVec k l`. -/
theorem behrend_fischer_gangl_determinant_identity (k l : ℕ) (hk : 1 ≤ k) (hl : l ≤ k) :
    polyDelta k * polyHf k (cutoffVec k l) = polyDf k (cutoffVec k l) * polyH0 k :=
  theorem_1_2_determinant_identity k l hk hl

/-- Zeilberger Sublemma 1.5 and the Section 3 polynomial bridge: for every `k ≥ 1` and `l ≤ k`,
`Δ * 𝒜(V) = (-1)^k • H_0^2` and `Φ_k * H_f = D_f * 𝒜(V)` in `ℤ[x_1, ..., x_k]`. -/
theorem behrend_fischer_gangl_zeilberger_bridge (k l : ℕ) (hk : 1 ≤ k) (hl : l ≤ k) :
    polyDelta k * antisym (polyV k) = ((-1 : ℤ) ^ k) • polyH0 k ^ 2 ∧
    polyPhi k * polyHf k (cutoffVec k l) = polyDf k (cutoffVec k l) * antisym (polyV k) :=
  ⟨zeilberger_sublemma_1_5 k, polyPhi_mul_polyHf_eq_polyDf_mul_antisym_polyV k l hk hl⟩

/-- Concrete non-vacuity control at `(n, k, l) = (3, 1, 1)` (`(n, l, r) = (3, 1, 2)`):
both parameter domains are inhabited and both pentagon families have cardinality `3`. -/
theorem behrend_fischer_gangl_control_3_1_1 :
    WidthDomain 3 1 1 ∧
    OrigDomain 3 1 2 ∧
    Nat.card (GogPentagon 3 1 2) = 3 ∧
    Nat.card (MagogPentagon 3 1 1) = 3 := by
  refine ⟨control_widthDomain_3_1_1, control_origDomain_3_1_2, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card]; exact control_card_gog_3_1_2
  · rw [Nat.card_eq_fintype_card]; exact control_card_magog_3_1_1

#print axioms behrend_fischer_gangl_orig_domain
#print axioms behrend_fischer_gangl_width_domain
#print axioms behrend_fischer_gangl_determinant_identity
#print axioms behrend_fischer_gangl_zeilberger_bridge
#print axioms behrend_fischer_gangl_control_3_1_1
