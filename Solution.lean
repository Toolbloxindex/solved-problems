module

public import PosetNeighbors0311

/-!
# A Strict 311/1000 Balance Bound for Neighbors in Expected Rank Order

Top-level proofs for Theorems 1 and 2 of
[the manuscript](https://doi.org/10.5281/zenodo.25421444), delegating directly
to the complete `PosetNeighbors0311` library.
-/

@[expose] public section

open PosetNeighbors0311 hiding neighborBalance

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

/-- Theorem 1 (Universal neighbor balance above `311/1000`): every finite nonchain poset `P`
and every nondecreasing expected-rank ordering `σ` satisfy `N(P, σ) > 311/1000`. -/
theorem poset_neighbor_balance_gt_311 {P : Type*} [Fintype P] [PartialOrder P]
    (hnc : IsNonchain P) {σ : Fin (Fintype.card P) ≃ P}
    (hord : IsExpectedRankOrder P σ) :
    (311 / 1000 : ℝ) < neighborBalance P σ :=
  thm_neighbor_gt_311 hnc hord

/-- Theorem 2 (Width two): every finite nonchain poset of width at most `2` satisfies
`N(P, σ) ≥ 1/3` for every nondecreasing expected-rank ordering `σ`. -/
theorem poset_width_two_neighbor_ge_third {P : Type*} [Fintype P] [PartialOrder P]
    (hnc : IsNonchain P) (hw : HasWidthLeTwo P)
    {σ : Fin (Fintype.card P) ≃ P} (hord : IsExpectedRankOrder P σ) :
    (1 / 3 : ℝ) ≤ neighborBalance P σ :=
  thm_width_two_ge_third hnc hw hord

/-- Theorem 2 (Height at most two): every finite nonchain poset of height at most `2`
satisfies `N(P, σ) ≥ 1/3` for every nondecreasing expected-rank ordering `σ`. -/
theorem poset_height_le_two_neighbor_ge_third {P : Type*} [Fintype P] [PartialOrder P]
    (hnc : IsNonchain P) (hh : HasHeightLeTwo P)
    {σ : Fin (Fintype.card P) ≃ P} (hord : IsExpectedRankOrder P σ) :
    (1 / 3 : ℝ) ≤ neighborBalance P σ :=
  thm_height_le_two_ge_third hnc hh hord

/-- Theorem 2 (Size at most 9): every finite nonchain poset on at most `9` elements
satisfies `N(P, σ) ≥ 1/3` for every nondecreasing expected-rank ordering `σ`. -/
theorem poset_size_le_nine_neighbor_ge_third {P : Type*} [Fintype P] [PartialOrder P]
    (hnc : IsNonchain P) (hle9 : Fintype.card P ≤ 9)
    {σ : Fin (Fintype.card P) ≃ P} (hord : IsExpectedRankOrder P σ) :
    (1 / 3 : ℝ) ≤ neighborBalance P σ :=
  thm_size_le_nine_ge_third hnc hle9 hord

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
      neighborBalance P σ = 1 / 3 :=
  thm_sharpness_one_third n hn

#print axioms poset_neighbor_balance_gt_311
#print axioms poset_width_two_neighbor_ge_third
#print axioms poset_height_le_two_neighbor_ge_third
#print axioms poset_size_le_nine_neighbor_ge_third
#print axioms poset_neighbor_sharpness_one_third
