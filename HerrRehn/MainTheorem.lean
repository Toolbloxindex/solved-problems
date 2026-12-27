module

public import HerrRehn.Basic
public import HerrRehn.RationalProjector
public import HerrRehn.IncidenceCriterion
public import HerrRehn.Theorem2
public import HerrRehn.FiniteAndImprimitive
public import HerrRehn.IrrationalBranch

@[expose] public section

namespace HerrRehn

open scoped BigOperators

section MainTheorems

variable {n : ℕ}

/-- **Theorem 1 (Infinite / Layer-One Direction)** (`RESULT-5.md`, Section 1 & Section 4):
If `G ≤ S_n` (`n ≥ 2`) is transitive and NOT transitive on unordered coordinate pairs
(not 2-homogeneous), then `G` has infinitely many core points of coordinate sum one (`layerOne n`). -/
theorem theorem1_not_twoHomogeneous_infinite_layerOne (hn : 2 ≤ n)
    {G : Subgroup (Equiv.Perm (Fin n))} (htrans : IsTransitive G) (hnot2h : ¬ IsTwoHomogeneous G) :
    Set.Infinite {u : Fin n → ℤ | u ∈ layerOne n ∧ IsCorePoint G u} := by
  by_cases hprim : IsPrimitive G
  · by_cases hrat : ∃ V : Submodule ℝ (Fin n → ℝ),
        V ≤ sumZeroSubspace n ∧ V ≠ ⊥ ∧ V ≠ sumZeroSubspace n ∧
        IsRationalSubspace V ∧ IsInvariantSubspace G V
    · rcases hrat with ⟨V, hV_le, hV_bot, hV_top, hV_rat, hV_inv⟩
      obtain ⟨z, w, hz, hw_sum, hw_ne, hcore⟩ :=
        theorem2_primitive_rational_ray hprim hV_le hV_bot hV_top hV_rat hV_inv
      exact infinite_layerOne_corePoints_of_ray hz hw_sum hw_ne hcore
    · push Not at hrat
      exact infinite_layerOne_corePoints_of_no_rational_subspace hn htrans hnot2h hrat
  · exact infinite_layerOne_corePoints_of_imprimitive hn htrans hprim

/-- **Theorem 1 / Herr-Rehn-Schürmann Conjecture 21 (Full Equivalence, 100% Unconditional!)**
(`RESULT-5.md`, Section 1 & Section 4; Herr, Rehn, and Schürmann, *DCG* 53, 2015, Conjecture 21):
Let `G` be a transitive permutation group on `Fin n` with `n ≥ 2`. There are finitely many
`G`-core points in `ℤ^n` modulo `ℤ · 1` if and only if `G` is transitive on the unordered pairs
of distinct coordinates (2-homogeneous). -/
theorem theorem1_conjecture21 (hn : 2 ≤ n)
    {G : Subgroup (Equiv.Perm (Fin n))} (htrans : IsTransitive G) :
    FiniteCorePointsModOnes G ↔ IsTwoHomogeneous G := by
  constructor
  · intro hfin
    by_contra hnot2h
    exact not_finiteCorePointsModOnes_of_infinite_layerOne hn
      (theorem1_not_twoHomogeneous_infinite_layerOne hn htrans hnot2h) hfin
  · exact finiteCorePointsModOnes_of_isTwoHomogeneous hn htrans

/-- **Theorem 1 (Combined Statement)** (`RESULT-5.md`, Section 1):
Combines the full finiteness equivalence with the layer-one infinitude strengthening. -/
theorem theorem1_full (hn : 2 ≤ n)
    {G : Subgroup (Equiv.Perm (Fin n))} (htrans : IsTransitive G) :
    (FiniteCorePointsModOnes G ↔ IsTwoHomogeneous G) ∧
    (¬ IsTwoHomogeneous G →
      Set.Infinite {u : Fin n → ℤ | u ∈ layerOne n ∧ IsCorePoint G u}) :=
  ⟨theorem1_conjecture21 hn htrans, theorem1_not_twoHomogeneous_infinite_layerOne hn htrans⟩

/-- **Degree-one boundary remark** (`RESULT-5.md`, Section 4, final sentence):
In degree `n = 1`, every integral point `u : Fin 1 → ℤ` is a core point for every subgroup
`G ≤ S_1`, and all integral points form a single translation class modulo `ℤ · 1`. -/
theorem degree_one_all_core_one_class (G : Subgroup (Equiv.Perm (Fin 1))) :
    (∀ u : Fin 1 → ℤ, IsCorePoint G u) ∧
    (∀ u v : Fin 1 → ℤ, Quotient.mk (modOnesSetoid 1) u = Quotient.mk (modOnesSetoid 1) v) ∧
    FiniteCorePointsModOnes G := by
  have hall : ∀ u : Fin 1 → ℤ, IsCorePoint G u := by
    intro u y hy
    have hsum := sum_eq_of_mem_convexHull_orbitReal hy
    have hy0 : (y 0 : ℝ) = (u 0 : ℝ) := by simpa [intCastVec] using hsum
    have hyu : y = u := by
      ext i
      fin_cases i
      exact_mod_cast hy0
    rw [hyu]
    exact mem_orbitInt_self G u
  have hone : ∀ u v : Fin 1 → ℤ,
      Quotient.mk (modOnesSetoid 1) u = Quotient.mk (modOnesSetoid 1) v := by
    intro u v
    apply Quotient.sound
    refine ⟨u 0 - v 0, ?_⟩
    ext i
    fin_cases i
    simp [onesInt]
  have hfin : FiniteCorePointsModOnes G := by
    have hsub : Quotient.mk (modOnesSetoid 1) '' {u : Fin 1 → ℤ | IsCorePoint G u} ⊆
        {Quotient.mk (modOnesSetoid 1) (0 : Fin 1 → ℤ)} := by
      rintro _ ⟨u, _, rfl⟩
      exact Set.mem_singleton_iff.mpr (hone u 0)
    exact (Set.finite_singleton _).subset hsub
  exact ⟨hall, hone, hfin⟩

end MainTheorems

end HerrRehn
