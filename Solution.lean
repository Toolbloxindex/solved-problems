module

public import HerrRehn

/-!
# Core-Point Finiteness and 2-Homogeneity for Transitive Permutation Groups

Complete proofs of the five exported results from the `HerrRehn` library.
-/

@[expose] public section

open HerrRehn
open scoped BigOperators

/-- Herr-Rehn-Schurmann Conjecture 21: for every transitive permutation group `G ≤ S_n`
(`n ≥ 2`), `G` has finitely many core points modulo `ℤ · 1` if and only if `G` is 2-homogeneous. -/
theorem herr_rehn_conjecture21 {n : ℕ} (hn : 2 ≤ n)
    {G : Subgroup (Equiv.Perm (Fin n))} (htrans : IsTransitive G) :
    FiniteCorePointsModOnes G ↔ IsTwoHomogeneous G :=
  theorem1_conjecture21 hn htrans

/-- Layer-one infinitude strengthening: every transitive permutation group `G ≤ S_n` (`n ≥ 2`)
that is not 2-homogeneous has infinitely many core points of coordinate sum one. -/
theorem herr_rehn_not_twoHomogeneous_infinite_layerOne {n : ℕ} (hn : 2 ≤ n)
    {G : Subgroup (Equiv.Perm (Fin n))} (htrans : IsTransitive G) (hnot2h : ¬ IsTwoHomogeneous G) :
    Set.Infinite {u : Fin n → ℤ | u ∈ layerOne n ∧ IsCorePoint G u} :=
  theorem1_not_twoHomogeneous_infinite_layerOne hn htrans hnot2h

/-- Theorem 2 (primitive rational ray): if `G ≤ S_n` is primitive and `1^⊥` contains a nonzero
proper rational `G`-invariant subspace, then there exist `z ∈ layerOne n` and `w ≠ 0` with
`∑ w_i = 0` such that `z + m • w` is a `G`-core point for every `m : ℕ`. -/
theorem herr_rehn_theorem2_primitive_rational_ray {n : ℕ}
    {G : Subgroup (Equiv.Perm (Fin n))} (hprim : IsPrimitive G)
    {V : Submodule ℝ (Fin n → ℝ)}
    (hV_le : V ≤ sumZeroSubspace n)
    (hV_ne_bot : V ≠ ⊥)
    (hV_ne_top : V ≠ sumZeroSubspace n)
    (hV_rat : IsRationalSubspace V)
    (hV_inv : IsInvariantSubspace G V) :
    ∃ z w : Fin n → ℤ,
      z ∈ layerOne n ∧ (∑ i : Fin n, w i = 0) ∧ w ≠ 0 ∧
      ∀ m : ℕ, IsCorePoint G (z + m • w) :=
  theorem2_primitive_rational_ray hprim hV_le hV_ne_bot hV_ne_top hV_rat hV_inv

/-- Imprimitive integral core-point ray: if `G ≤ S_n` (`n ≥ 2`) is transitive and imprimitive,
then there exist `z ∈ layerOne n` and `w ≠ 0` with `∑ w_i = 0` such that `z + m • w` is a
`G`-core point for every `m : ℕ`. -/
theorem herr_rehn_imprimitive_core_ray {n : ℕ} (hn : 2 ≤ n)
    {G : Subgroup (Equiv.Perm (Fin n))} (htrans : IsTransitive G) (himprim : ¬ IsPrimitive G) :
    ∃ z w : Fin n → ℤ,
      z ∈ layerOne n ∧ (∑ i : Fin n, w i = 0) ∧ w ≠ 0 ∧
      ∀ m : ℕ, IsCorePoint G (z + m • w) :=
  imprimitive_core_ray hn htrans himprim

/-- Representation-theoretic characterization: a transitive permutation group `G ≤ S_n` (`n ≥ 2`)
is 2-homogeneous if and only if `1^⊥` is `ℝ`-irreducible under `G`. -/
theorem herr_rehn_twoHomogeneous_iff_irreducible_on_sumZero {n : ℕ} (hn : 2 ≤ n)
    {G : Subgroup (Equiv.Perm (Fin n))} (htrans : IsTransitive G) :
    IsTwoHomogeneous G ↔ IsIrreducibleOnSumZero G :=
  isTwoHomogeneous_iff_isIrreducibleOnSumZero hn htrans

#print axioms herr_rehn_conjecture21
#print axioms herr_rehn_not_twoHomogeneous_infinite_layerOne
#print axioms herr_rehn_theorem2_primitive_rational_ray
#print axioms herr_rehn_imprimitive_core_ray
#print axioms herr_rehn_twoHomogeneous_iff_irreducible_on_sumZero
