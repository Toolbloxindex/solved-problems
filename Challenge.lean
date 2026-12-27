module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Order
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Antichain
public import Mathlib.Tactic

/-!
# A Strict 311/1000 Balance Bound for Neighbors in Expected Rank Order

Statements for Theorems 1 and 2 of
[the manuscript](https://doi.org/10.5281/zenodo.25421444).
-/

@[expose] public section

namespace PosetNeighbors0311

open scoped BigOperators

section CoreDefs

variable {P : Type*} [Fintype P] [PartialOrder P]

/-- A bijection `f : P ≃ Fin |P|` is a linear extension if it is strictly order-preserving. -/
def IsLinExt (f : P ≃ Fin (Fintype.card P)) : Prop :=
  ∀ ⦃x y : P⦄, x < y → f x < f y

/-- The type of all linear extensions of a finite poset `P`. -/
abbrev LinExt (P : Type*) [Fintype P] [PartialOrder P] :=
  { f : P ≃ Fin (Fintype.card P) // IsLinExt f }

/-- A finite poset is a nonchain if it contains at least one incomparable pair. -/
def IsNonchain (P : Type*) [PartialOrder P] : Prop :=
  ∃ x y : P, ¬ (x ≤ y) ∧ ¬ (y ≤ x)

noncomputable instance instFintypeLinExt (P : Type*) [Fintype P] [PartialOrder P] :
    Fintype (LinExt P) := by
  classical
  infer_instance

/-- The number of linear extensions `e(P)`. -/
noncomputable def linExtCard (P : Type*) [Fintype P] [PartialOrder P] : ℕ :=
  Fintype.card (LinExt P)

/-- The 1-indexed rank of `x` in linear extension `f`, taking values in `{1, ..., n}`. -/
def rank (f : LinExt P) (x : P) : ℕ :=
  (f.1 x).val + 1

/-- Uniform expectation of a real-valued random variable on `LinExt P`. -/
noncomputable def expect (P : Type*) [Fintype P] [PartialOrder P] (X : LinExt P → ℝ) : ℝ :=
  (∑ f : LinExt P, X f) / (linExtCard P : ℝ)

/-- Uniform probability of an event on `LinExt P`. -/
noncomputable def prob (P : Type*) [Fintype P] [PartialOrder P] (E : LinExt P → Prop) : ℝ := by
  classical
  exact expect P (fun f => if E f then (1 : ℝ) else 0)

/-- Expected rank `h_x = E[f(x)]`. -/
noncomputable def expRank (P : Type*) [Fintype P] [PartialOrder P] (x : P) : ℝ :=
  expect P (fun f => (rank f x : ℝ))

/-- Event probability `Pr(x ◁ y) = Pr(f(x) < f(y))`. -/
noncomputable def probLt (P : Type*) [Fintype P] [PartialOrder P] (x y : P) : ℝ :=
  prob P (fun f => f.1 x < f.1 y)

/-- Balance of a pair `b_P(x, y) = min(Pr(x ◁ y), Pr(y ◁ x))`. -/
noncomputable def pairBalance (P : Type*) [Fintype P] [PartialOrder P] (x y : P) : ℝ :=
  min (probLt P x y) (probLt P y x)

/-- An ordering `σ : Fin |P| ≃ P` has nondecreasing expected ranks. -/
def IsExpectedRankOrder (P : Type*) [Fintype P] [PartialOrder P]
    (σ : Fin (Fintype.card P) ≃ P) : Prop :=
  Monotone (fun i => expRank P (σ i))

end CoreDefs

/-- A poset has width at most `2` if no three elements are pairwise incomparable. -/
def HasWidthLeTwo (P : Type*) [PartialOrder P] : Prop :=
  ∀ x y z : P, x ≤ y ∨ y ≤ x ∨ x ≤ z ∨ z ≤ x ∨ y ≤ z ∨ z ≤ y

/-- A poset has height at most `2` if it contains no `3`-element chain `x < y < z`. -/
def HasHeightLeTwo (P : Type*) [PartialOrder P] : Prop :=
  ∀ x y z : P, ¬ (x < y ∧ y < z)

end PosetNeighbors0311

open PosetNeighbors0311

/-- Neighbor balance `N(P, σ) = max_{1 ≤ i < n} b_P(x_i, x_{i+1})` (and `0` for `n ≤ 1`). -/
noncomputable def neighborBalance (P : Type*) [Fintype P] [PartialOrder P]
    (σ : Fin (Fintype.card P) ≃ P) : ℝ :=
  if h : 1 < Fintype.card P then
    (Finset.univ : Finset (Fin (Fintype.card P - 1))).sup'
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.sub_pos_of_lt h⟩⟩)
      (fun i => pairBalance P
        (σ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩)
        (σ ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩))
  else 0

set_option warn.sorry false

/-- Theorem 1 (Universal neighbor balance above `311/1000`): every finite nonchain poset `P`
and every nondecreasing expected-rank ordering `σ` satisfy `N(P, σ) > 311/1000`. -/
theorem poset_neighbor_balance_gt_311 {P : Type*} [Fintype P] [PartialOrder P]
    (hnc : IsNonchain P) {σ : Fin (Fintype.card P) ≃ P}
    (hord : IsExpectedRankOrder P σ) :
    (311 / 1000 : ℝ) < neighborBalance P σ := by sorry

/-- Theorem 2 (Width two): every finite nonchain poset of width at most `2` satisfies
`N(P, σ) ≥ 1/3` for every nondecreasing expected-rank ordering `σ`. -/
theorem poset_width_two_neighbor_ge_third {P : Type*} [Fintype P] [PartialOrder P]
    (hnc : IsNonchain P) (hw : HasWidthLeTwo P)
    {σ : Fin (Fintype.card P) ≃ P} (hord : IsExpectedRankOrder P σ) :
    (1 / 3 : ℝ) ≤ neighborBalance P σ := by sorry

/-- Theorem 2 (Height at most two): every finite nonchain poset of height at most `2`
satisfies `N(P, σ) ≥ 1/3` for every nondecreasing expected-rank ordering `σ`. -/
theorem poset_height_le_two_neighbor_ge_third {P : Type*} [Fintype P] [PartialOrder P]
    (hnc : IsNonchain P) (hh : HasHeightLeTwo P)
    {σ : Fin (Fintype.card P) ≃ P} (hord : IsExpectedRankOrder P σ) :
    (1 / 3 : ℝ) ≤ neighborBalance P σ := by sorry

/-- Theorem 2 (Size at most 9): every finite nonchain poset on at most `9` elements
satisfies `N(P, σ) ≥ 1/3` for every nondecreasing expected-rank ordering `σ`. -/
theorem poset_size_le_nine_neighbor_ge_third {P : Type*} [Fintype P] [PartialOrder P]
    (hnc : IsNonchain P) (hle9 : Fintype.card P ≤ 9)
    {σ : Fin (Fintype.card P) ≃ P} (hord : IsExpectedRankOrder P σ) :
    (1 / 3 : ℝ) ≤ neighborBalance P σ := by sorry

/-- Theorem 2 (Sharpness of `1/3`): at every cardinality `n ≥ 3`, there exists a finite
nonchain poset of width two (and height two at `n = 3`) with an expected-rank ordering `σ`
attaining `N(P, σ) = 1/3`. -/
theorem poset_neighbor_sharpness_one_third (n : ℕ) (hn : 3 ≤ n) :
    ∃ (P : Type) (_ : Fintype P) (_ : PartialOrder P) (σ : Fin (Fintype.card P) ≃ P),
      Fintype.card P = n ∧
      IsNonchain P ∧
      HasWidthLeTwo P ∧
      (n = 3 → HasHeightLeTwo P) ∧
      IsExpectedRankOrder P σ ∧
      neighborBalance P σ = 1 / 3 := by sorry
