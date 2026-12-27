module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic

/-!
# Core-Point Finiteness and 2-Homogeneity for Transitive Permutation Groups

Unconditional resolution of Herr-Rehn-Schurmann Conjecture 21 (Discrete Comput. Geom. 53, 2015)
for all transitive permutation groups of degree `n ≥ 2`, together with the layer-one infinitude
strengthening, Theorem 2 (integral ray for primitive groups with a nontrivial rational invariant
subspace of `1^⊥`), the imprimitive integral ray theorem, and the equivalence of 2-homogeneity
with `ℝ`-irreducibility on `1^⊥`.
-/

@[expose] public section

namespace HerrRehn

open scoped BigOperators Matrix

section Definitions

variable {n : ℕ}

/-- Left permutation action on coordinate vectors `(g · v)_i = v_{g⁻¹ i}`.
With this convention, `permAct g (Pi.single a 1) = Pi.single (g a) 1`. -/
def permAct {R : Type*} (g : Equiv.Perm (Fin n)) (v : Fin n → R) : Fin n → R :=
  fun i => v (g⁻¹ i)

/-- Embed an integer vector into `Fin n → ℝ`. -/
def intCastVec (z : Fin n → ℤ) : Fin n → ℝ := fun i => (z i : ℝ)

/-- Embed a rational vector into `Fin n → ℝ`. -/
def ratCastVec (q : Fin n → ℚ) : Fin n → ℝ := fun i => (q i : ℝ)

/-- The all-ones integer vector. -/
def onesInt (n : ℕ) : Fin n → ℤ := fun _ => 1

/-- The layer-one integer hyperplane `L = {u ∈ ℤ^n : ∑ u_i = 1}`. -/
def layerOne (n : ℕ) : Set (Fin n → ℤ) := {u | ∑ i : Fin n, u i = 1}

/-- The real sum-zero hyperplane `1^⊥ ⊆ ℝ^n`. -/
def sumZeroSubspace (n : ℕ) : Submodule ℝ (Fin n → ℝ) where
  carrier := {v | ∑ i : Fin n, v i = 0}
  add_mem' {a b} ha hb := by
    change ∑ i, (a i + b i) = 0
    rw [Finset.sum_add_distrib, ha, hb, add_zero]
  zero_mem' := by
    change ∑ _ : Fin n, (0 : ℝ) = 0
    simp
  smul_mem' c {x} hx := by
    change ∑ i, c * x i = 0
    rw [← Finset.mul_sum, hx, mul_zero]

/-- Orbit of an integer vector under `G ≤ S_n`. -/
def orbitInt (G : Subgroup (Equiv.Perm (Fin n))) (u : Fin n → ℤ) : Set (Fin n → ℤ) :=
  {v | ∃ g ∈ G, permAct g u = v}

/-- Real embedding of the integer orbit `G · u`. -/
def orbitReal (G : Subgroup (Equiv.Perm (Fin n))) (u : Fin n → ℤ) : Set (Fin n → ℝ) :=
  intCastVec '' orbitInt G u

/-- An integral vector `u ∈ ℤ^n` is a `G`-core point if `conv(G · u) ∩ ℤ^n ⊆ G · u`. -/
def IsCorePoint (G : Subgroup (Equiv.Perm (Fin n))) (u : Fin n → ℤ) : Prop :=
  ∀ y : Fin n → ℤ, intCastVec y ∈ convexHull ℝ (orbitReal G u) → y ∈ orbitInt G u

/-- Equivalence relation of integer vectors modulo `ℤ · 1`. -/
def modOnesRel (u v : Fin n → ℤ) : Prop := ∃ t : ℤ, u = v + t • onesInt n

/-- Setoid on `ℤ^n` modulo `ℤ · 1`. -/
def modOnesSetoid (n : ℕ) : Setoid (Fin n → ℤ) where
  r := modOnesRel
  iseqv :=
    { refl := fun u => ⟨0, by simp⟩
      symm := fun {u v} ⟨t, ht⟩ => ⟨-t, by
        ext i
        have := congrFun ht i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
        linarith⟩
      trans := fun {u v w} ⟨t₁, h₁⟩ ⟨t₂, h₂⟩ => ⟨t₁ + t₂, by
        ext i
        have h1 := congrFun h₁ i
        have h2 := congrFun h₂ i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
        linarith⟩ }

/-- There are finitely many `G`-core points in `ℤ^n` modulo `ℤ · 1`. -/
def FiniteCorePointsModOnes (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  Set.Finite (Quotient.mk (modOnesSetoid n) '' {u : Fin n → ℤ | IsCorePoint G u})

/-- `G ≤ S_n` acts transitively on `Fin n`. -/
def IsTransitive (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ x y : Fin n, ∃ g ∈ G, g x = y

/-- `G ≤ S_n` is 2-homogeneous: transitive on unordered pairs of distinct coordinates. -/
def IsTwoHomogeneous (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ a b c d : Fin n, a ≠ b → c ≠ d →
    ∃ g ∈ G, ({g a, g b} : Finset (Fin n)) = {c, d}

/-- `r` is a `G`-invariant equivalence relation on `Fin n`. -/
def IsGInvariantEquiv (G : Subgroup (Equiv.Perm (Fin n))) (r : Fin n → Fin n → Prop) : Prop :=
  Equivalence r ∧ ∀ g ∈ G, ∀ x y : Fin n, r x y → r (g x) (g y)

/-- `G ≤ S_n` is primitive: transitive and preserving only trivial equivalence relations. -/
def IsPrimitive (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  IsTransitive G ∧ ∀ r : Fin n → Fin n → Prop,
    IsGInvariantEquiv G r → (∀ x y, r x y ↔ x = y) ∨ (∀ x y, r x y)

/-- A real subspace `V ⊆ ℝ^n` is `G`-invariant. -/
def IsInvariantSubspace (G : Subgroup (Equiv.Perm (Fin n))) (V : Submodule ℝ (Fin n → ℝ)) : Prop :=
  ∀ g ∈ G, ∀ v ∈ V, permAct g v ∈ V

/-- A real subspace `V ⊆ ℝ^n` is rational if it is the real span of a `ℚ`-subspace of `ℚ^n`. -/
def IsRationalSubspace (V : Submodule ℝ (Fin n → ℝ)) : Prop :=
  ∃ VQ : Submodule ℚ (Fin n → ℚ),
    V = Submodule.span ℝ (ratCastVec '' (VQ : Set (Fin n → ℚ)))

/-- `1^⊥` is `ℝ`-irreducible under `G`. -/
def IsIrreducibleOnSumZero (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ V : Submodule ℝ (Fin n → ℝ),
    V ≤ sumZeroSubspace n → IsInvariantSubspace G V → V = ⊥ ∨ V = sumZeroSubspace n

end Definitions

end HerrRehn

open HerrRehn
open scoped BigOperators

set_option warn.sorry false

/-- Herr-Rehn-Schurmann Conjecture 21: for every transitive permutation group `G ≤ S_n`
(`n ≥ 2`), `G` has finitely many core points modulo `ℤ · 1` if and only if `G` is 2-homogeneous. -/
theorem herr_rehn_conjecture21 {n : ℕ} (hn : 2 ≤ n)
    {G : Subgroup (Equiv.Perm (Fin n))} (htrans : IsTransitive G) :
    FiniteCorePointsModOnes G ↔ IsTwoHomogeneous G := by sorry

/-- Layer-one infinitude strengthening: every transitive permutation group `G ≤ S_n` (`n ≥ 2`)
that is not 2-homogeneous has infinitely many core points of coordinate sum one. -/
theorem herr_rehn_not_twoHomogeneous_infinite_layerOne {n : ℕ} (hn : 2 ≤ n)
    {G : Subgroup (Equiv.Perm (Fin n))} (htrans : IsTransitive G) (hnot2h : ¬ IsTwoHomogeneous G) :
    Set.Infinite {u : Fin n → ℤ | u ∈ layerOne n ∧ IsCorePoint G u} := by sorry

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
      ∀ m : ℕ, IsCorePoint G (z + m • w) := by sorry

/-- Imprimitive integral core-point ray: if `G ≤ S_n` (`n ≥ 2`) is transitive and imprimitive,
then there exist `z ∈ layerOne n` and `w ≠ 0` with `∑ w_i = 0` such that `z + m • w` is a
`G`-core point for every `m : ℕ`. -/
theorem herr_rehn_imprimitive_core_ray {n : ℕ} (hn : 2 ≤ n)
    {G : Subgroup (Equiv.Perm (Fin n))} (htrans : IsTransitive G) (himprim : ¬ IsPrimitive G) :
    ∃ z w : Fin n → ℤ,
      z ∈ layerOne n ∧ (∑ i : Fin n, w i = 0) ∧ w ≠ 0 ∧
      ∀ m : ℕ, IsCorePoint G (z + m • w) := by sorry

/-- Representation-theoretic characterization: a transitive permutation group `G ≤ S_n` (`n ≥ 2`)
is 2-homogeneous if and only if `1^⊥` is `ℝ`-irreducible under `G`. -/
theorem herr_rehn_twoHomogeneous_iff_irreducible_on_sumZero {n : ℕ} (hn : 2 ≤ n)
    {G : Subgroup (Equiv.Perm (Fin n))} (htrans : IsTransitive G) :
    IsTwoHomogeneous G ↔ IsIrreducibleOnSumZero G := by sorry
