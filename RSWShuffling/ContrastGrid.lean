module

public import RSWShuffling.HookNoncomm
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

open scoped BigOperators Matrix

namespace RSWShuffling

/-!
# Contrast Grid, Block Colorings, and Range Degrees (Section 3.1)

This module builds:
1. `GenColoring`: finite colorings with prescribed color multiplicities, exact
   multinomial cardinality, restriction bijection, and equivalence with `LabeledWord`.
2. `range_A_op_eq_range_K_elem`: `range (A_op n eps heps lam) = range (K_op lam)`
   and commutativity invariance (`mem_range_K_elem_of_comm`).
3. `fwdDiff` and `fwdDiff2`: univariate and bivariate Newton forward differences,
   Newton interpolation, Kronecker-delta action on binomial coefficients, and the
   shifted Vandermonde identity.
4. `hGridVec`, `H_val`, `H_grid`: the 4-position contrast on the triangular grid
   `Delta_n` (parametrized by `(x, d) = (i, j - i - 2)`), its exact expansion on
   `range (K_op lam)` via `GenColoring` double-counting (`eq:D1`, `eq:D2`), and the
   resulting forward-difference vanishing and top-coefficient extraction theorems.
-/

/-! ## Section 1: Generalized Block Colorings and Equivalence with `LabeledWord` -/

lemma cg_perm_inv_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    σ⁻¹ (σ x) = x := by
  change σ.symm (σ x) = x; exact σ.symm_apply_apply x

lemma cg_perm_apply_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    σ (σ⁻¹ x) = x := by
  change σ (σ.symm x) = x; exact σ.apply_symm_apply x

/-- A coloring of a finite type `α` by `Fin m` with prescribed fiber sizes `cnt`. -/
abbrev GenColoring (α : Type*) [Fintype α] [DecidableEq α] {m : ℕ} (cnt : Fin m → ℕ) : Type _ :=
  { c : α → Fin m // ∀ b : Fin m, (Finset.univ.filter (fun x : α => c x = b)).card = cnt b }

/-- Multinomial cardinality formula for `GenColoring`:
`|GenColoring α cnt| * ∏ b, (cnt b)! = |α|!`. -/
theorem card_genColoring_mul_prod_fact :
    ∀ {m : ℕ} (α : Type*) [Fintype α] [DecidableEq α] (cnt : Fin m → ℕ),
      (∑ b : Fin m, cnt b) = Fintype.card α →
      Fintype.card (GenColoring α cnt) * ∏ b : Fin m, (cnt b).factorial =
        (Fintype.card α).factorial
  | 0, α, _, _, cnt, hsum => by
      have hcard0 : Fintype.card α = 0 := by simpa using hsum.symm
      have : IsEmpty α := Fintype.card_eq_zero_iff.mp hcard0
      have h1 : Fintype.card (GenColoring α cnt) = 1 := by
        rw [Fintype.card_eq_one_iff]
        refine ⟨⟨isEmptyElim, fun b => Fin.elim0 b⟩, ?_⟩
        intro ⟨c, _⟩
        apply Subtype.ext
        funext x
        exact isEmptyElim x
      rw [h1, hcard0]
      simp
  | m + 1, α, _, _, cnt, hsum => by
      let k := cnt (Fin.last m)
      let cnt' : Fin m → ℕ := fun b => cnt b.castSucc
      have hsum_split : (∑ b : Fin m, cnt' b) + k = Fintype.card α := by
        simpa [Fin.sum_univ_castSucc, cnt', k] using hsum
      have hk_le : k ≤ Fintype.card α := by omega
      -- Bijection between `GenColoring α cnt` and sigma over `S : powersetCard k univ`
      -- of `GenColoring { x : α // x ∉ S } cnt'`.
      let PS := (Finset.univ : Finset α).powersetCard k
      let e : GenColoring α cnt ≃
          Σ S : PS, GenColoring { x : α // x ∉ S.1 } cnt' :=
        { toFun := fun c =>
            let S : Finset α := Finset.univ.filter (fun x => c.1 x = Fin.last m)
            have hS : S ∈ PS := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, c.2 (Fin.last m)⟩
            ⟨⟨S, hS⟩, ⟨fun x =>
              have hne : c.1 x.1 ≠ Fin.last m := by
                intro heq
                exact x.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
              ⟨(c.1 x.1).val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (c.1 x.1).isLt)
                (fun hv => hne (Fin.ext hv))⟩, by
              intro b
              have hbij : (Finset.univ.filter (fun x : { x : α // x ∉ S } =>
                  (⟨(c.1 x.1).val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (c.1 x.1).isLt)
                    (fun hv => (fun heq => x.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩))
                      (Fin.ext hv))⟩ : Fin m) = b)).card =
                  (Finset.univ.filter (fun x : α => c.1 x = b.castSucc)).card := by
                refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
                · intro x hx
                  have hx' := (Finset.mem_filter.mp hx).2
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                  have hval : (c.1 x.1).val = b.val := congrArg Fin.val hx'
                  exact Fin.ext hval
                · intro x₁ _ x₂ _ h; exact Subtype.ext h
                · intro y hy
                  have hy' := (Finset.mem_filter.mp hy).2
                  have hnotS : y ∉ S := by
                    intro hmem
                    have hlast := (Finset.mem_filter.mp hmem).2
                    have hval := congrArg Fin.val (hy'.symm.trans hlast)
                    exact Nat.ne_of_lt b.isLt hval
                  refine ⟨⟨y, hnotS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
                  exact Fin.ext (show (c.1 y).val = b.val from congrArg Fin.val hy')
              rw [hbij, c.2 b.castSucc]⟩⟩
          invFun := fun ⟨S, c'⟩ =>
            ⟨fun x => if hx : x ∈ S.1 then Fin.last m else (c'.1 ⟨x, hx⟩).castSucc, by
              intro b
              refine Fin.lastCases ?_ ?_ b
              · have heq : Finset.univ.filter (fun x : α =>
                    (if hx : x ∈ S.1 then Fin.last m else (c'.1 ⟨x, hx⟩).castSucc) = Fin.last m) = S.1 := by
                  ext x
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  by_cases hx : x ∈ S.1
                  · simp [hx]
                  · rw [dite_eq_right hx]
                    simp only [hx, iff_false]
                    intro h
                    exact Nat.ne_of_lt (c'.1 ⟨x, hx⟩).isLt (congrArg Fin.val h)
                rw [heq, (Finset.mem_powersetCard.mp S.2).2]
              · intro b'
                have hbij : (Finset.univ.filter (fun x : α =>
                    (if hx : x ∈ S.1 then Fin.last m else (c'.1 ⟨x, hx⟩).castSucc) = b'.castSucc)).card =
                    (Finset.univ.filter (fun x : { x : α // x ∉ S.1 } => c'.1 x = b')).card := by
                  refine Finset.card_bij
                    (fun x hx => ⟨x, by
                      intro hmem
                      have h := (Finset.mem_filter.mp hx).2
                      rw [dite_eq_left hmem] at h
                      exact Nat.ne_of_lt b'.isLt (congrArg Fin.val h.symm)⟩) ?_ ?_ ?_
                  · intro x hx
                    have h := (Finset.mem_filter.mp hx).2
                    have hnot : x ∉ S.1 := by
                      intro hmem
                      rw [dite_eq_left hmem] at h
                      exact Nat.ne_of_lt b'.isLt (congrArg Fin.val h.symm)
                    rw [dite_eq_right hnot] at h
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_injective m h⟩
                  · intro x₁ _ x₂ _ h
                    exact congrArg Subtype.val h
                  · intro y hy
                    have hy' := (Finset.mem_filter.mp hy).2
                    refine ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Subtype.ext rfl⟩
                    rw [dite_eq_right y.2, hy']
                rw [hbij, c'.2 b']⟩
          left_inv := by
            intro c
            apply Subtype.ext
            funext x
            dsimp only
            by_cases hx : c.1 x = Fin.last m
            · have hmem : x ∈ Finset.univ.filter (fun y => c.1 y = Fin.last m) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
              rw [dite_eq_left hmem, hx]
            · have hnot : x ∉ Finset.univ.filter (fun y => c.1 y = Fin.last m) := by
                intro hmem; exact hx (Finset.mem_filter.mp hmem).2
              rw [dite_eq_right hnot]
              rfl
          right_inv := by
            intro ⟨S, c'⟩
            have hS_eq : Finset.univ.filter (fun x : α =>
                (if hx : x ∈ S.1 then Fin.last m else (c'.1 ⟨x, hx⟩).castSucc) = Fin.last m) = S.1 := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hx : x ∈ S.1
              · simp [hx]
              · rw [dite_eq_right hx]
                simp only [hx, iff_false]
                intro h
                exact Nat.ne_of_lt (c'.1 ⟨x, hx⟩).isLt (congrArg Fin.val h)
            have hheq : ∀ (S₁ S₂ : PS) (_h : S₁ = S₂)
                (c₁ : GenColoring { x : α // x ∉ S₁.1 } cnt')
                (c₂ : GenColoring { x : α // x ∉ S₂.1 } cnt'),
                (∀ x (hx₁ : x ∉ S₁.1) (hx₂ : x ∉ S₂.1), c₁.1 ⟨x, hx₁⟩ = c₂.1 ⟨x, hx₂⟩) →
                HEq c₁ c₂ := by
              rintro S₁ _ rfl c₁ c₂ hall
              exact heq_of_eq (Subtype.ext (funext fun ⟨x, hx⟩ => hall x hx hx))
            refine Sigma.ext (Subtype.ext hS_eq) ?_
            refine hheq _ _ (Subtype.ext hS_eq) _ _ ?_
            intro x _ hx₂
            apply Fin.ext
            dsimp only
            rw [dite_eq_right hx₂]
            rfl }
      have hcard_e := Fintype.card_congr e
      rw [Fintype.card_sigma] at hcard_e
      have hcard_fiber : ∀ S : PS,
          Fintype.card (GenColoring { x : α // x ∉ S.1 } cnt') * ∏ b : Fin m, (cnt' b).factorial =
            (Fintype.card α - k).factorial := by
        intro S
        have hScard : S.1.card = k := (Finset.mem_powersetCard.mp S.2).2
        have hcard_sub : Fintype.card { x : α // x ∉ S.1 } = Fintype.card α - k := by
          rw [Fintype.card_subtype_compl, Fintype.card_coe, hScard]
        have hsum' : (∑ b : Fin m, cnt' b) = Fintype.card { x : α // x ∉ S.1 } := by
          omega
        simpa [hcard_sub] using card_genColoring_mul_prod_fact { x : α // x ∉ S.1 } cnt' hsum'
      rw [Fin.prod_univ_castSucc]
      calc
        Fintype.card (GenColoring α cnt) * ((∏ b : Fin m, (cnt' b).factorial) * k.factorial)
            = (∑ S : PS, Fintype.card (GenColoring { x : α // x ∉ S.1 } cnt')) *
                (∏ b : Fin m, (cnt' b).factorial) * k.factorial := by
              rw [hcard_e, mul_assoc]
        _ = (∑ S : PS,
              Fintype.card (GenColoring { x : α // x ∉ S.1 } cnt') *
                ∏ b : Fin m, (cnt' b).factorial) * k.factorial := by
              rw [Finset.sum_mul]
        _ = (∑ _S : PS, (Fintype.card α - k).factorial) * k.factorial := by
              congr 1
              exact Finset.sum_congr rfl fun S _ => hcard_fiber S
        _ = PS.card * (Fintype.card α - k).factorial * k.factorial := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
        _ = (Fintype.card α).choose k * k.factorial * (Fintype.card α - k).factorial := by
              have hPS : PS.card = (Fintype.card α).choose k := by
                simp [PS, Finset.card_powersetCard]
              rw [hPS]
              ring
        _ = (Fintype.card α).factorial := Nat.choose_mul_factorial_mul_factorial hk_le

/-- Restricting a `GenColoring` with fixed values on a subset `S` gives a `GenColoring` on `Sᶜ`. -/
def genColoringRestrictEquiv {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (cnt : Fin m → ℕ) (S : Finset α) (f : S → Fin m)
    (hle : ∀ b : Fin m, (Finset.univ.filter (fun x : S => f x = b)).card ≤ cnt b) :
    { c : GenColoring α cnt // ∀ x : S, c.1 x.1 = f x } ≃
      GenColoring { x : α // x ∉ S }
        (fun b => cnt b - (Finset.univ.filter (fun x : S => f x = b)).card) where
  toFun := fun ⟨c, hc⟩ =>
    ⟨fun x => c.1 x.1, by
      intro b
      have hsplit : (Finset.univ.filter (fun y : α => c.1 y = b)).card =
          (Finset.univ.filter (fun y : α => y ∈ S ∧ c.1 y = b)).card +
          (Finset.univ.filter (fun y : α => y ∉ S ∧ c.1 y = b)).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext y
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          tauto
        · rw [Finset.disjoint_left]
          intro y hy1 hy2
          exact (Finset.mem_filter.mp hy2).2.1 (Finset.mem_filter.mp hy1).2.1
      have hS : (Finset.univ.filter (fun y : α => y ∈ S ∧ c.1 y = b)).card =
          (Finset.univ.filter (fun x : S => f x = b)).card := by
        refine Finset.card_bij (fun y hy => ⟨y, (Finset.mem_filter.mp hy).2.1⟩) ?_ ?_ ?_
        · intro y hy
          have h := (Finset.mem_filter.mp hy).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hc ⟨y, h.1⟩).symm.trans h.2⟩
        · intro y₁ _ y₂ _ h; exact congrArg Subtype.val h
        · intro x hx
          refine ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2, (hc x).trans (Finset.mem_filter.mp hx).2⟩,
            Subtype.ext rfl⟩
      have hSc : (Finset.univ.filter (fun y : α => y ∉ S ∧ c.1 y = b)).card =
          (Finset.univ.filter (fun x : { x : α // x ∉ S } => c.1 x.1 = b)).card := by
        refine Finset.card_bij (fun y hy => ⟨y, (Finset.mem_filter.mp hy).2.1⟩) ?_ ?_ ?_
        · intro y hy
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2.2⟩
        · intro y₁ _ y₂ _ h; exact congrArg Subtype.val h
        · intro x hx
          exact ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2, (Finset.mem_filter.mp hx).2⟩,
            Subtype.ext rfl⟩
      have htot := c.2 b
      dsimp only
      rw [← htot, hsplit, hS, hSc]
      exact (Nat.add_sub_cancel_left _ _).symm⟩
  invFun := fun c' =>
    ⟨⟨fun x => if hx : x ∈ S then f ⟨x, hx⟩ else c'.1 ⟨x, hx⟩, by
      intro b
      have hsplit : (Finset.univ.filter (fun y : α =>
            (if hy : y ∈ S then f ⟨y, hy⟩ else c'.1 ⟨y, hy⟩) = b)).card =
          (Finset.univ.filter (fun y : α => y ∈ S ∧
            (if hy : y ∈ S then f ⟨y, hy⟩ else c'.1 ⟨y, hy⟩) = b)).card +
          (Finset.univ.filter (fun y : α => y ∉ S ∧
            (if hy : y ∈ S then f ⟨y, hy⟩ else c'.1 ⟨y, hy⟩) = b)).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext y
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          tauto
        · rw [Finset.disjoint_left]
          intro y hy1 hy2
          exact (Finset.mem_filter.mp hy2).2.1 (Finset.mem_filter.mp hy1).2.1
      have hS : (Finset.univ.filter (fun y : α => y ∈ S ∧
            (if hy : y ∈ S then f ⟨y, hy⟩ else c'.1 ⟨y, hy⟩) = b)).card =
          (Finset.univ.filter (fun x : S => f x = b)).card := by
        refine Finset.card_bij (fun y hy => ⟨y, (Finset.mem_filter.mp hy).2.1⟩) ?_ ?_ ?_
        · intro y hy
          have h := (Finset.mem_filter.mp hy).2
          have h2 := h.2
          rw [dite_eq_left h.1] at h2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
        · intro y₁ _ y₂ _ h; exact congrArg Subtype.val h
        · intro x hx
          refine ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2, ?_⟩, Subtype.ext rfl⟩
          rw [dite_eq_left x.2]
          exact (Finset.mem_filter.mp hx).2
      have hSc : (Finset.univ.filter (fun y : α => y ∉ S ∧
            (if hy : y ∈ S then f ⟨y, hy⟩ else c'.1 ⟨y, hy⟩) = b)).card =
          (Finset.univ.filter (fun x : { x : α // x ∉ S } => c'.1 x = b)).card := by
        refine Finset.card_bij (fun y hy => ⟨y, (Finset.mem_filter.mp hy).2.1⟩) ?_ ?_ ?_
        · intro y hy
          have h := (Finset.mem_filter.mp hy).2
          have h2 := h.2
          rw [dite_eq_right h.1] at h2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
        · intro y₁ _ y₂ _ h; exact congrArg Subtype.val h
        · intro x hx
          refine ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2, ?_⟩, Subtype.ext rfl⟩
          rw [dite_eq_right x.2]
          exact (Finset.mem_filter.mp hx).2
      rw [hsplit, hS, hSc, c'.2 b]
      exact Nat.add_sub_of_le (hle b)⟩, by
      intro x
      exact dite_eq_left x.2⟩
  left_inv := by
    intro ⟨c, hc⟩
    apply Subtype.ext
    apply Subtype.ext
    funext x
    dsimp only
    by_cases hx : x ∈ S
    · rw [dite_eq_left hx]; exact (hc ⟨x, hx⟩).symm
    · rw [dite_eq_right hx]
  right_inv := by
    intro c'
    apply Subtype.ext
    funext x
    dsimp only
    exact dite_eq_right x.2

/-- Exact cardinality of colorings extending a fixed partial coloring `f` on `S`. -/
theorem card_genColoring_restrict {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (cnt : Fin m → ℕ) (hsum : (∑ b : Fin m, cnt b) = Fintype.card α)
    (S : Finset α) (f : S → Fin m)
    (hle : ∀ b : Fin m, (Finset.univ.filter (fun x : S => f x = b)).card ≤ cnt b) :
    Fintype.card { c : GenColoring α cnt // ∀ x : S, c.1 x.1 = f x } *
        ∏ b : Fin m, (cnt b - (Finset.univ.filter (fun x : S => f x = b)).card).factorial =
      (Fintype.card α - S.card).factorial := by
  rw [Fintype.card_congr (genColoringRestrictEquiv cnt S f hle)]
  have hsum_used : (∑ b : Fin m, (Finset.univ.filter (fun x : S => f x = b)).card) = S.card := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := f) (s := (Finset.univ : Finset S))
      (t := (Finset.univ : Finset (Fin m))) (fun _ _ => Finset.mem_univ _)
    simpa [Fintype.card_coe] using h1.symm
  have hcard_sub : Fintype.card { x : α // x ∉ S } = Fintype.card α - S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  have hsum' : (∑ b : Fin m, (cnt b - (Finset.univ.filter (fun x : S => f x = b)).card)) =
      Fintype.card { x : α // x ∉ S } := by
    have hadd : (∑ b : Fin m, (cnt b - (Finset.univ.filter (fun x : S => f x = b)).card)) +
        (∑ b : Fin m, (Finset.univ.filter (fun x : S => f x = b)).card) =
        ∑ b : Fin m, cnt b := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => Nat.sub_add_cancel (hle b)
    omega
  simpa [hcard_sub] using card_genColoring_mul_prod_fact { x : α // x ∉ S }
    (fun b => cnt b - (Finset.univ.filter (fun x : S => f x = b)).card) hsum'

/-- Block coloring specialization for a list `L` summing to `n`. -/
abbrev BlockColoring {n : ℕ} (L : List ℕ) : Type :=
  GenColoring (Fin n) (fun b : Fin L.length => L[b.val])

/-- Underlying map `LabeledWord L hsum → BlockColoring L`. -/
def labeledWordToColoring {n : ℕ} (L : List ℕ) (hsum : L.sum = n)
    (s : LabeledWord L hsum) : BlockColoring (n := n) L :=
  ⟨fun k => blockOf L hsum (s.1⁻¹ k), by
    intro b
    have hbij : (Finset.univ.filter (fun k : Fin n => blockOf L hsum (s.1⁻¹ k) = b)).card =
        (refBlock L hsum b).card := by
      refine Finset.card_bij (fun k _ => s.1⁻¹ k) ?_ ?_ ?_
      · intro k hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
      · intro k₁ _ k₂ _ h; exact s.1⁻¹.injective h
      · intro x hx
        refine ⟨s.1 x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [cg_perm_inv_apply]; exact (Finset.mem_filter.mp hx).2
        · exact cg_perm_inv_apply s.1 x
    rw [hbij, card_refBlock]⟩

lemma labeledWordToColoring_bijective {n : ℕ} (L : List ℕ) (hsum : L.sum = n) :
    Function.Bijective (labeledWordToColoring L hsum) := by
  let toF := labeledWordToColoring L hsum
  have htoF_inj : Function.Injective toF := by
    intro s₁ s₂ heq
    have hc : ∀ k : Fin n, blockOf L hsum (s₁.1⁻¹ k) = blockOf L hsum (s₂.1⁻¹ k) :=
      fun k => congrFun (congrArg Subtype.val heq) k
    apply Subtype.ext
    ext x
    let b := blockOf L hsum x
    have hsame_rank : ∀ (s : LabeledWord L hsum) (y : Fin n) (hy : blockOf L hsum y = b),
        (Finset.univ.filter (fun z : Fin n => blockOf L hsum z = b ∧ z < y)).card =
        (Finset.univ.filter (fun k : Fin n => blockOf L hsum (s.1⁻¹ k) = b ∧ k < s.1 y)).card := by
      intro s y hy
      refine Finset.card_bij (fun z _ => s.1 z) ?_ ?_ ?_
      · intro z hz
        have h := (Finset.mem_filter.mp hz).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, s.2 z y (h.1.trans hy.symm) h.2⟩
        rw [cg_perm_inv_apply]; exact h.1
      · intro z₁ _ z₂ _ h; exact s.1.injective h
      · intro k hk
        have h := (Finset.mem_filter.mp hk).2
        refine ⟨s.1⁻¹ k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, ?_⟩, cg_perm_apply_inv s.1 k⟩
        by_contra hnot
        rcases eq_or_lt_of_le (not_lt.mp hnot) with heq' | hgt
        · rw [heq', cg_perm_apply_inv] at h; exact lt_irrefl _ h.2
        · have := s.2 y (s.1⁻¹ k) (hy.trans h.1.symm) hgt
          rw [cg_perm_apply_inv] at this
          exact lt_asymm h.2 this
    have hlt_eq : (Finset.univ.filter (fun k : Fin n => blockOf L hsum (s₁.1⁻¹ k) = b ∧ k < s₁.1 x)).card =
        (Finset.univ.filter (fun k : Fin n => blockOf L hsum (s₁.1⁻¹ k) = b ∧ k < s₂.1 x)).card := by
      have h1 := hsame_rank s₁ x rfl
      have h2 := hsame_rank s₂ x rfl
      have h3 : (Finset.univ.filter (fun k : Fin n => blockOf L hsum (s₂.1⁻¹ k) = b ∧ k < s₂.1 x)) =
          (Finset.univ.filter (fun k : Fin n => blockOf L hsum (s₁.1⁻¹ k) = b ∧ k < s₂.1 x)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hc]
      rw [← h1, h2, h3]
    have hmem₁ : blockOf L hsum (s₁.1⁻¹ (s₁.1 x)) = b := by rw [cg_perm_inv_apply]
    have hmem₂ : blockOf L hsum (s₁.1⁻¹ (s₂.1 x)) = b := by rw [hc, cg_perm_inv_apply]
    rcases lt_trichotomy (s₁.1 x) (s₂.1 x) with hlt | heq' | hgt
    · have hss : Finset.univ.filter (fun k : Fin n => blockOf L hsum (s₁.1⁻¹ k) = b ∧ k < s₁.1 x) ⊂
          Finset.univ.filter (fun k : Fin n => blockOf L hsum (s₁.1⁻¹ k) = b ∧ k < s₂.1 x) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨s₁.1 x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem₁, hlt⟩,
            fun hm => lt_irrefl _ (Finset.mem_filter.mp hm).2.2⟩
        · intro k hk
          have h := (Finset.mem_filter.mp hk).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, lt_trans h.2 hlt⟩
      exact absurd hlt_eq (ne_of_lt (Finset.card_lt_card hss))
    · exact congrArg Fin.val heq'
    · have hss : Finset.univ.filter (fun k : Fin n => blockOf L hsum (s₁.1⁻¹ k) = b ∧ k < s₂.1 x) ⊂
          Finset.univ.filter (fun k : Fin n => blockOf L hsum (s₁.1⁻¹ k) = b ∧ k < s₁.1 x) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨s₂.1 x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem₂, hgt⟩,
            fun hm => lt_irrefl _ (Finset.mem_filter.mp hm).2.2⟩
        · intro k hk
          have h := (Finset.mem_filter.mp hk).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, lt_trans h.2 hgt⟩
      exact absurd hlt_eq.symm (ne_of_lt (Finset.card_lt_card hss))
  have hcard_eq : Fintype.card (LabeledWord L hsum) = Fintype.card (BlockColoring (n := n) L) := by
    have h1 := card_labeledWord_mul_prod_fact L hsum
    have hsum_fin : (∑ b : Fin L.length, L[b.val]) = Fintype.card (Fin n) := by
      rw [Fintype.card_fin]
      simpa [Fin.sum_univ_def, List.sum_ofFn] using hsum
    have h2 := card_genColoring_mul_prod_fact (Fin n) (fun b : Fin L.length => L[b.val]) hsum_fin
    rw [Fintype.card_fin] at h2
    have hprod_pos : 0 < ∏ b : Fin L.length, (L[b.val]).factorial :=
      Finset.prod_pos fun b _ => Nat.factorial_pos _
    exact Nat.eq_of_mul_eq_mul_right hprod_pos (h1.trans h2.symm)
  exact (Fintype.bijective_iff_injective_and_card toF).mpr ⟨htoF_inj, hcard_eq⟩

/-- Bijection between `LabeledWord L hsum` and `BlockColoring L` sending `s` to
`k ↦ blockOf L hsum (s⁻¹ k)`. -/
noncomputable def labeledWordEquivColoring {n : ℕ} (L : List ℕ) (hsum : L.sum = n) :
    LabeledWord L hsum ≃ BlockColoring (n := n) L :=
  Equiv.ofBijective (labeledWordToColoring L hsum) (labeledWordToColoring_bijective L hsum)

lemma labeledWordEquivColoring_apply {n : ℕ} (L : List ℕ) (hsum : L.sum = n)
    (s : LabeledWord L hsum) (k : Fin n) :
    (labeledWordEquivColoring L hsum s).1 k = blockOf L hsum (s.1⁻¹ k) := by
  have h : labeledWordEquivColoring L hsum s = labeledWordToColoring L hsum s :=
    Equiv.ofBijective_apply (labeledWordToColoring L hsum) (labeledWordToColoring_bijective L hsum) s
  rw [h]
  rfl

/-- Under `c = labeledWordEquivColoring L hsum s`, the within-block rank of `s⁻¹ k`
equals the number of positions `< k` with the same color `c k`. -/
lemma labeledWord_inv_eq_blockElem {n : ℕ} (L : List ℕ) (hsum : L.sum = n)
    (s : LabeledWord L hsum) (k : Fin n) :
    let c := (labeledWordEquivColoring L hsum s).1
    let b := c k
    let r := (Finset.univ.filter (fun m : Fin n => m < k ∧ c m = b)).card
    ∃ hr : r < L[b.val], s.1⁻¹ k = blockElem L hsum b r hr := by
  intro c b r
  have hck : ∀ m, c m = blockOf L hsum (s.1⁻¹ m) := labeledWordEquivColoring_apply L hsum s
  have hmem : s.1⁻¹ k ∈ refBlock L hsum b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hck k).symm⟩
  let e := Finset.orderIsoOfFin (refBlock L hsum b) (card_refBlock L hsum b)
  let r0 : Fin L[b.val] := e.symm ⟨s.1⁻¹ k, hmem⟩
  have hr_eq : r = r0.val := by
    have h1 : (Finset.univ.filter (fun m : Fin n => m < k ∧ c m = b)).card =
        (Finset.univ.filter (fun z : Fin L[b.val] => z < r0)).card := by
      refine Finset.card_bij (fun m hm => e.symm ⟨s.1⁻¹ m, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (hck m).symm.trans (Finset.mem_filter.mp hm).2.2⟩⟩) ?_ ?_ ?_
      · intro m hm
        have h := (Finset.mem_filter.mp hm).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← e.lt_iff_lt]
        simp only [r0, OrderIso.apply_symm_apply]
        change s.1⁻¹ m < s.1⁻¹ k
        by_contra hnot
        rcases eq_or_lt_of_le (not_lt.mp hnot) with heq | hgt
        · have := s.1⁻¹.injective heq; exact lt_irrefl _ (this ▸ h.1)
        · have hblk : blockOf L hsum (s.1⁻¹ k) = blockOf L hsum (s.1⁻¹ m) :=
            (hck k).symm.trans (h.2.symm.trans (hck m))
          have hlt := s.2 (s.1⁻¹ k) (s.1⁻¹ m) hblk hgt
          rw [cg_perm_apply_inv, cg_perm_apply_inv] at hlt
          exact lt_asymm h.1 hlt
      · intro m₁ _ m₂ _ heq
        have h2 := congrArg (fun t => (e t).1) heq
        simp only [OrderIso.apply_symm_apply] at h2
        exact s.1⁻¹.injective h2
      · intro z hz
        have hlt : z < r0 := (Finset.mem_filter.mp hz).2
        have hxlt : (e z).1 < s.1⁻¹ k := by
          have h1 : (e z).1 < (e r0).1 := e.strictMono hlt
          have h2 : (e r0).1 = s.1⁻¹ k := congrArg Subtype.val (e.apply_symm_apply ⟨s.1⁻¹ k, hmem⟩)
          rwa [h2] at h1
        have hxblk : blockOf L hsum (e z).1 = b := (Finset.mem_filter.mp (e z).2).2
        refine ⟨s.1 (e z).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · have := s.2 (e z).1 (s.1⁻¹ k) (hxblk.trans (hck k)) hxlt
          rwa [cg_perm_apply_inv] at this
        · rw [hck, cg_perm_inv_apply]; exact hxblk
        · apply e.injective
          simp only [OrderIso.apply_symm_apply]
          exact Subtype.ext (cg_perm_inv_apply s.1 (e z).1)
    have h2 : (Finset.univ.filter (fun z : Fin L[b.val] => z < r0)).card = r0.val := by
      have heq : Finset.univ.filter (fun z : Fin L[b.val] => z < r0) = Finset.Iio r0 := by
        ext z; simp
      rw [heq, Fin.card_Iio]
    exact h1.trans h2
  refine ⟨hr_eq ▸ r0.isLt, ?_⟩
  have hfin : (⟨r, hr_eq ▸ r0.isLt⟩ : Fin L[b.val]) = r0 := Fin.ext hr_eq
  unfold blockElem
  rw [hfin]
  have := congrArg Subtype.val (e.apply_symm_apply ⟨s.1⁻¹ k, hmem⟩)
  exact this.symm

/-! ## Section 2: `range A_op = range K_elem` and Commutativity Invariance -/

/-- The placement operator `K_elem` on `PairVec n`. -/
noncomputable def K_op (n : ℕ) (eps : ℝ) (heps : eps * eps = 1) (lam : Nat.Partition n) :
    PairVec n →ₗ[ℝ] PairVec n :=
  evalRep (rhoPair n eps heps) (K_elem ℝ (sortedParts lam) (sortedParts_sum lam))

/-- The adjoint placement operator `K_elem_adj` on `PairVec n`. -/
noncomputable def K_op_adj (n : ℕ) (eps : ℝ) (heps : eps * eps = 1) (lam : Nat.Partition n) :
    PairVec n →ₗ[ℝ] PairVec n :=
  evalRep (rhoPair n eps heps) (K_elem_adj ℝ (sortedParts lam) (sortedParts_sum lam))

lemma pairDot_K_op_adj (n : ℕ) {eps : ℝ} (heps : eps * eps = 1) (lam : Nat.Partition n)
    (u v : PairVec n) :
    pairDot (K_op_adj n eps heps lam u) v = pairDot u (K_op n eps heps lam v) := by
  unfold K_op K_op_adj K_elem K_elem_adj
  rw [evalRep_sum, evalRep_sum]
  simp only [LinearMap.sum_apply, evalRep_single, one_smul]
  have hsumL : ∀ (S : Finset (LabeledWord (sortedParts lam) (sortedParts_sum lam)))
      (f : LabeledWord (sortedParts lam) (sortedParts_sum lam) → PairVec n),
      pairDot (∑ s ∈ S, f s) v = ∑ s ∈ S, pairDot (f s) v := by
    intro S f
    induction S using Finset.induction_on with
    | empty => simp [pairDot]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, pairDot_add_left, ih]
  have hsumR : ∀ (S : Finset (LabeledWord (sortedParts lam) (sortedParts_sum lam)))
      (f : LabeledWord (sortedParts lam) (sortedParts_sum lam) → PairVec n),
      pairDot u (∑ s ∈ S, f s) = ∑ s ∈ S, pairDot u (f s) := by
    intro S f
    induction S using Finset.induction_on with
    | empty => simp [pairDot]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, pairDot_add_right, ih]
  rw [hsumL, hsumR]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [pairDot_rhoPair_adj, inv_inv]

lemma A_op_eq_inv_D_mul_K_comp_K_adj (n : ℕ) {eps : ℝ} (heps : eps * eps = 1)
    (lam : Nat.Partition n) :
    A_op n eps heps lam =
      ((D_factor lam : ℝ)⁻¹) • (K_op n eps heps lam ∘ₗ K_op_adj n eps heps lam) := by
  apply LinearMap.ext; intro v; funext p
  have hD : (D_factor lam : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (D_factor_pos lam))
  have hgram := pairDot_A_op_gram n heps lam (pairBasis p) v
  rw [pairDot_pairBasis_left] at hgram
  have hK : pairDot (K_op_adj n eps heps lam (pairBasis p)) (K_op_adj n eps heps lam v) =
      (K_op n eps heps lam (K_op_adj n eps heps lam v)) p := by
    rw [pairDot_K_op_adj, pairDot_pairBasis_left]
  change (A_op n eps heps lam v) p = (D_factor lam : ℝ)⁻¹ * (K_op n eps heps lam (K_op_adj n eps heps lam v)) p
  have hgram' : (D_factor lam : ℝ) * (A_op n eps heps lam v) p =
      (K_op n eps heps lam (K_op_adj n eps heps lam v)) p := by
    change (D_factor lam : ℝ) * (A_op n eps heps lam v) p =
        pairDot (K_op_adj n eps heps lam (pairBasis p)) (K_op_adj n eps heps lam v) at hgram
    rw [hgram, hK]
  field_simp [hD]
  linarith

/-- `range (A_op n eps heps lam) = range (K_op n eps heps lam)`. -/
theorem range_A_op_eq_range_K_op (n : ℕ) {eps : ℝ} (heps : eps * eps = 1)
    (lam : Nat.Partition n) :
    LinearMap.range (A_op n eps heps lam) = LinearMap.range (K_op n eps heps lam) := by
  have hle : LinearMap.range (A_op n eps heps lam) ≤ LinearMap.range (K_op n eps heps lam) := by
    rintro y ⟨x, rfl⟩
    rw [A_op_eq_inv_D_mul_K_comp_K_adj]
    exact ⟨(D_factor lam : ℝ)⁻¹ • K_op_adj n eps heps lam x, by simp [map_smul]⟩
  have hker : LinearMap.ker (A_op n eps heps lam) = LinearMap.ker (K_op_adj n eps heps lam) := by
    ext x
    simp only [LinearMap.mem_ker]
    constructor
    · intro hx
      have hdot := pairDot_A_op_gram n heps lam x x
      rw [hx, show pairDot x 0 = 0 from by simp [pairDot], mul_zero] at hdot
      exact (pairDot_self_eq_zero_iff _).mp hdot.symm
    · intro hx
      rw [A_op_eq_inv_D_mul_K_comp_K_adj]
      simp [hx]
  -- `toMatrix` of `K_op_adj` is the transpose of `toMatrix` of `K_op`.
  let b := Pi.basisFun ℝ (PairIdx n)
  have hmat : LinearMap.toMatrix b b (K_op_adj n eps heps lam) =
      (LinearMap.toMatrix b b (K_op n eps heps lam))ᵀ := by
    ext p q
    simp only [Matrix.transpose_apply, LinearMap.toMatrix_apply, b, Pi.basisFun_repr,
      Pi.basisFun_apply]
    have h1 : pairDot (K_op_adj n eps heps lam (pairBasis q)) (pairBasis p) =
        pairDot (pairBasis q) (K_op n eps heps lam (pairBasis p)) :=
      pairDot_K_op_adj n heps lam (pairBasis q) (pairBasis p)
    have hpb : ∀ r : PairIdx n, Pi.single r (1 : ℝ) = pairBasis r := by
      intro r; ext s; simp [pairBasis, Pi.single_apply, eq_comm]
    rw [hpb, hpb]
    rw [pairDot_comm, pairDot_pairBasis_left] at h1
    rw [pairDot_pairBasis_left] at h1
    exact h1
  have hrank_adj : Module.finrank ℝ (LinearMap.range (K_op_adj n eps heps lam)) =
      Module.finrank ℝ (LinearMap.range (K_op n eps heps lam)) := by
    have h1 : (LinearMap.toMatrix b b (K_op_adj n eps heps lam)).rank =
        Module.finrank ℝ (LinearMap.range (K_op_adj n eps heps lam)) := by
      rw [Matrix.rank_eq_finrank_range_toLin (LinearMap.toMatrix b b (K_op_adj n eps heps lam)) b b,
        Matrix.toLin_toMatrix]
    have h2 : (LinearMap.toMatrix b b (K_op n eps heps lam)).rank =
        Module.finrank ℝ (LinearMap.range (K_op n eps heps lam)) := by
      rw [Matrix.rank_eq_finrank_range_toLin (LinearMap.toMatrix b b (K_op n eps heps lam)) b b,
        Matrix.toLin_toMatrix]
    rw [← h1, ← h2, hmat, Matrix.rank_transpose]
  have hfin_eq : Module.finrank ℝ (LinearMap.range (A_op n eps heps lam)) =
      Module.finrank ℝ (LinearMap.range (K_op n eps heps lam)) := by
    have hr1 := LinearMap.finrank_range_add_finrank_ker (A_op n eps heps lam)
    have hr2 := LinearMap.finrank_range_add_finrank_ker (K_op_adj n eps heps lam)
    rw [hker] at hr1
    omega
  exact Submodule.eq_of_le_of_finrank_eq hle hfin_eq

/-- If `nu ℝ lam` and `nu ℝ gam` commute, then `A_op gam` preserves `range (K_op lam)`. -/
lemma mem_range_K_op_of_comm {n : ℕ} {eps : ℝ} (heps : eps * eps = 1)
    {lam gam : Nat.Partition n}
    (hcomm : evalRep (rhoPair n eps heps) (nu ℝ lam) * evalRep (rhoPair n eps heps) (nu ℝ gam) =
             evalRep (rhoPair n eps heps) (nu ℝ gam) * evalRep (rhoPair n eps heps) (nu ℝ lam))
    {z : PairVec n} (hz : z ∈ LinearMap.range (K_op n eps heps lam)) :
    A_op n eps heps gam z ∈ LinearMap.range (K_op n eps heps lam) := by
  rw [← range_A_op_eq_range_K_op] at hz ⊢
  rcases hz with ⟨u, rfl⟩
  refine ⟨A_op n eps heps gam u, ?_⟩
  have h := LinearMap.congr_fun hcomm u
  simpa [A_op] using h

/-! ## Section 3: Forward Differences and Newton Interpolation -/

/-- Univariate forward difference operator `(Δ f)(n) = f(n + 1) - f(n)`. -/
def fwdDiff (f : ℕ → ℝ) : ℕ → ℝ := fun n => f (n + 1) - f n

lemma fwdDiff_add (f g : ℕ → ℝ) : fwdDiff (fun n => f n + g n) = fun n => fwdDiff f n + fwdDiff g n := by
  ext n; simp [fwdDiff]; ring

lemma fwdDiff_sub (f g : ℕ → ℝ) : fwdDiff (fun n => f n - g n) = fun n => fwdDiff f n - fwdDiff g n := by
  ext n; simp [fwdDiff]; ring

lemma fwdDiff_const_mul (c : ℝ) (f : ℕ → ℝ) :
    fwdDiff (fun n => c * f n) = fun n => c * fwdDiff f n := by
  ext n; simp [fwdDiff]; ring

lemma fwdDiff_zero : fwdDiff (fun _ => (0 : ℝ)) = fun _ => 0 := by
  ext n; simp [fwdDiff]

lemma fwdDiff_iter_add (k : ℕ) (f g : ℕ → ℝ) (n : ℕ) :
    fwdDiff^[k] (fun m => f m + g m) n = fwdDiff^[k] f n + fwdDiff^[k] g n := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
      simp only [Function.iterate_succ_apply]
      rw [fwdDiff_add, ih]

lemma fwdDiff_iter_sub (k : ℕ) (f g : ℕ → ℝ) (n : ℕ) :
    fwdDiff^[k] (fun m => f m - g m) n = fwdDiff^[k] f n - fwdDiff^[k] g n := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
      simp only [Function.iterate_succ_apply]
      rw [fwdDiff_sub, ih]

lemma fwdDiff_iter_const_mul (k : ℕ) (c : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    fwdDiff^[k] (fun m => c * f m) n = c * fwdDiff^[k] f n := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
      simp only [Function.iterate_succ_apply]
      rw [fwdDiff_const_mul, ih]

lemma fwdDiff_iter_zero (k : ℕ) (n : ℕ) :
    fwdDiff^[k] (fun _ => (0 : ℝ)) n = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [Function.iterate_succ_apply, fwdDiff_zero]
      exact ih

lemma fwdDiff_iter_sum {ι : Type*} (s : Finset ι) (k : ℕ) (f : ι → ℕ → ℝ) (n : ℕ) :
    fwdDiff^[k] (fun m => ∑ i ∈ s, f i m) n = ∑ i ∈ s, fwdDiff^[k] (f i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fwdDiff_iter_zero]
  | insert a s ha ih =>
      have h1 : (fun m => ∑ i ∈ insert a s, f i m) = fun m => f a m + ∑ i ∈ s, f i m := by
        ext m; exact Finset.sum_insert ha
      rw [h1, fwdDiff_iter_add, ih, Finset.sum_insert ha]

/-- `fwdDiff^[k] f n` depends only on `f m` for `n ≤ m ≤ n + k`. -/
lemma fwdDiff_iter_congr {k n : ℕ} {f g : ℕ → ℝ}
    (h : ∀ m, n ≤ m → m ≤ n + k → f m = g m) :
    fwdDiff^[k] f n = fwdDiff^[k] g n := by
  induction k generalizing n with
  | zero => exact h n le_rfl (by omega)
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      dsimp only [fwdDiff]
      rw [ih (n := n + 1) (fun m h1 h2 => h m (by omega) (by omega)),
          ih (n := n) (fun m h1 h2 => h m h1 (by omega))]

/-- Explicit alternating binomial expansion of `fwdDiff^[k] f n`. -/
lemma fwdDiff_iter_eq (k : ℕ) (f : ℕ → ℝ) (n : ℕ) :
    fwdDiff^[k] f n =
      ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) * f (n + j) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      dsimp only [fwdDiff]
      rw [ih (n + 1), ih n]
      -- Reindex first sum `j ↦ j + 1` and combine via Pascal's identity.
      rw [Finset.sum_range_succ' (f := fun j => (-1 : ℝ) ^ (k + 1 - j) * ((k + 1).choose j : ℝ) * f (n + j))]
      rw [Finset.sum_range_succ (f := fun j => (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) * f (n + 1 + j))]
      rw [Finset.sum_range_succ' (f := fun j => (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) * f (n + j))]
      -- Split `range (k + 1)` on RHS as `j = k` + `range k`
      rw [Finset.sum_range_succ (f := fun j =>
          (-1 : ℝ) ^ (k + 1 - (j + 1)) * ((k + 1).choose (j + 1) : ℝ) * f (n + (j + 1)))]
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self, pow_zero,
        Nat.cast_one, mul_one, one_mul, add_zero]
      have hmid :
          ∑ x ∈ Finset.range k,
            ((-1 : ℝ) ^ (k - x) * (k.choose x : ℝ) * f (n + 1 + x) -
             (-1 : ℝ) ^ (k - (x + 1)) * (k.choose (x + 1) : ℝ) * f (n + (x + 1))) =
          ∑ x ∈ Finset.range k,
            (-1 : ℝ) ^ (k + 1 - (x + 1)) * ((k + 1).choose (x + 1) : ℝ) * f (n + (x + 1)) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxk : x < k := Finset.mem_range.mp hx
        have hsub1 : k + 1 - (x + 1) = k - x := by omega
        have hsub2 : k - x = (k - (x + 1)) + 1 := by omega
        have hadd : n + 1 + x = n + (x + 1) := by omega
        rw [hsub1, hadd, Nat.choose_succ_succ, Nat.cast_add, hsub2, pow_succ]
        ring
      rw [Finset.sum_sub_distrib] at hmid
      have hpow : (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k) := by rw [pow_succ]; ring
      have haddk : n + 1 + k = n + (k + 1) := by omega
      rw [hpow, haddk]
      linarith

/-- Forward difference of `x ↦ x.choose k`. -/
lemma fwdDiff_choose (k : ℕ) (x : ℕ) :
    fwdDiff (fun m => (m.choose k : ℝ)) x = if k = 0 then 0 else (x.choose (k - 1) : ℝ) := by
  cases k with
  | zero => simp [fwdDiff]
  | succ k =>
      simp only [fwdDiff, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, Nat.choose_succ_succ, Nat.cast_add]
      ring

/-- Iterated forward difference of `x ↦ x.choose k`. -/
lemma fwdDiff_iter_choose (m k x : ℕ) :
    fwdDiff^[m] (fun t => (t.choose k : ℝ)) x = if m ≤ k then (x.choose (k - m) : ℝ) else 0 := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
      simp only [Function.iterate_succ_apply]
      have hstep : fwdDiff (fun t => (t.choose k : ℝ)) =
          if k = 0 then (fun _ => 0) else (fun t => (t.choose (k - 1) : ℝ)) := by
        ext t
        rw [fwdDiff_choose]
        split_ifs <;> rfl
      rw [hstep]
      by_cases hk : k = 0
      · subst hk
        rw [ite_eq_left rfl, fwdDiff_iter_zero]
        simp
      · rw [ite_eq_right hk, ih (k - 1)]
        have hiff : m ≤ k - 1 ↔ m + 1 ≤ k := by omega
        have hsub : k - 1 - m = k - (m + 1) := by omega
        by_cases h : m ≤ k - 1
        · rw [ite_eq_left h, ite_eq_left (hiff.mp h), hsub]
        · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]

/-- Kronecker-delta property: `fwdDiff^[m] (·.choose k) 0 = δ_{m, k}`. -/
lemma fwdDiff_iter_choose_zero (m k : ℕ) :
    fwdDiff^[m] (fun t => (t.choose k : ℝ)) 0 = if m = k then 1 else 0 := by
  rw [fwdDiff_iter_choose]
  by_cases hmk : m = k
  · subst hmk; simp
  · by_cases hle : m ≤ k
    · rw [ite_eq_left hle, ite_eq_right hmk]
      have hpos : 0 < k - m := by omega
      simp [Nat.choose_eq_zero_of_lt hpos]
    · rw [ite_eq_right hle, ite_eq_right hmk]

/-- Newton's forward-difference interpolation formula: for `N ≤ M`,
`f N = ∑ k ∈ range (M + 1), (fwdDiff^[k] f 0) * N.choose k`. -/
theorem newton_expansion (f : ℕ → ℝ) :
    ∀ N M : ℕ, N ≤ M →
      f N = ∑ k ∈ Finset.range (M + 1), fwdDiff^[k] f 0 * (N.choose k : ℝ) := by
  have hbase : ∀ N : ℕ, ∀ f : ℕ → ℝ,
      f N = ∑ k ∈ Finset.range (N + 1), fwdDiff^[k] f 0 * (N.choose k : ℝ) := by
    intro N
    induction N with
    | zero => intro f; simp
    | succ N ih =>
        intro f
        have h1 := ih f
        have h2 := ih (fwdDiff f)
        have hf : f (N + 1) = f N + fwdDiff f N := by simp [fwdDiff]
        rw [hf, h1, h2]
        rw [Finset.sum_range_succ' (f := fun k => fwdDiff^[k] f 0 * ((N + 1).choose k : ℝ))]
        rw [Finset.sum_range_succ' (f := fun k => fwdDiff^[k] f 0 * (N.choose k : ℝ))]
        rw [Finset.sum_range_succ (f := fun k => fwdDiff^[k] (fwdDiff f) 0 * (N.choose k : ℝ))]
        simp only [Nat.choose_zero_right, Nat.choose_self, Function.iterate_zero_apply,
          Nat.cast_one, mul_one]
        have htop : fwdDiff^[N] (fwdDiff f) 0 = fwdDiff^[N + 1] f 0 :=
          (Function.iterate_succ_apply fwdDiff N f).symm ▸ rfl
        have hmid :
            ∑ k ∈ Finset.range N, fwdDiff^[k + 1] f 0 * (N.choose (k + 1) : ℝ) +
            ∑ k ∈ Finset.range N, fwdDiff^[k] (fwdDiff f) 0 * (N.choose k : ℝ) =
            ∑ k ∈ Finset.range N, fwdDiff^[k + 1] f 0 * ((N + 1).choose (k + 1) : ℝ) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hk : fwdDiff^[k] (fwdDiff f) 0 = fwdDiff^[k + 1] f 0 :=
            (Function.iterate_succ_apply fwdDiff k f).symm ▸ rfl
          rw [hk, Nat.choose_succ_succ, Nat.cast_add]
          ring
        rw [Finset.sum_range_succ (f := fun k => fwdDiff^[k + 1] f 0 * ((N + 1).choose (k + 1) : ℝ))]
        simp only [Nat.choose_self, Nat.cast_one, mul_one]
        linarith
  intro N M hNM
  rw [hbase N f]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hNM)) ?_
  intro k hk hnot
  have hlt : N < k := by
    simp only [Finset.mem_range] at hk hnot
    omega
  rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]

/-- Bivariate forward difference `(Δ_1^p Δ_2^q F)(x, d)`. -/
def fwdDiff2 (p q : ℕ) (F : ℕ → ℕ → ℝ) (x d : ℕ) : ℝ :=
  fwdDiff^[p] (fun a => fwdDiff^[q] (F a) d) x

lemma fwdDiff2_add (p q : ℕ) (F G : ℕ → ℕ → ℝ) (x d : ℕ) :
    fwdDiff2 p q (fun a b => F a b + G a b) x d = fwdDiff2 p q F x d + fwdDiff2 p q G x d := by
  unfold fwdDiff2
  have h : (fun a => fwdDiff^[q] (fun b => F a b + G a b) d) =
      fun a => fwdDiff^[q] (F a) d + fwdDiff^[q] (G a) d := by
    ext a; exact fwdDiff_iter_add q (F a) (G a) d
  rw [h, fwdDiff_iter_add]

lemma fwdDiff2_const_mul (p q : ℕ) (c : ℝ) (F : ℕ → ℕ → ℝ) (x d : ℕ) :
    fwdDiff2 p q (fun a b => c * F a b) x d = c * fwdDiff2 p q F x d := by
  unfold fwdDiff2
  have h : (fun a => fwdDiff^[q] (fun b => c * F a b) d) =
      fun a => c * fwdDiff^[q] (F a) d := by
    ext a; exact fwdDiff_iter_const_mul q c (F a) d
  rw [h, fwdDiff_iter_const_mul]

lemma fwdDiff2_sum {ι : Type*} (s : Finset ι) (p q : ℕ) (F : ι → ℕ → ℕ → ℝ) (x d : ℕ) :
    fwdDiff2 p q (fun a b => ∑ i ∈ s, F i a b) x d = ∑ i ∈ s, fwdDiff2 p q (F i) x d := by
  unfold fwdDiff2
  have h : (fun a => fwdDiff^[q] (fun b => ∑ i ∈ s, F i a b) d) =
      fun a => ∑ i ∈ s, fwdDiff^[q] (F i a) d := by
    ext a; exact fwdDiff_iter_sum s q (fun i => F i a) d
  rw [h, fwdDiff_iter_sum]

lemma fwdDiff2_congr {p q x d : ℕ} {F G : ℕ → ℕ → ℝ}
    (h : ∀ a b, x ≤ a → a ≤ x + p → d ≤ b → b ≤ d + q → F a b = G a b) :
    fwdDiff2 p q F x d = fwdDiff2 p q G x d := by
  unfold fwdDiff2
  refine fwdDiff_iter_congr fun a ha1 ha2 => ?_
  exact fwdDiff_iter_congr fun b hb1 hb2 => h a b ha1 ha2 hb1 hb2

lemma fwdDiff2_prod_choose_zero (p q u w : ℕ) :
    fwdDiff2 p q (fun x d => (x.choose u : ℝ) * (d.choose w : ℝ)) 0 0 =
      if p = u ∧ q = w then 1 else 0 := by
  unfold fwdDiff2
  have h : (fun a : ℕ => fwdDiff^[q] (fun d => (a.choose u : ℝ) * (d.choose w : ℝ)) 0) =
      fun a : ℕ => (a.choose u : ℝ) * (if q = w then 1 else 0) := by
    ext a
    rw [fwdDiff_iter_const_mul, fwdDiff_iter_choose_zero]
  rw [h]
  by_cases hqw : q = w
  · rw [ite_eq_left hqw]
    have h1 : (fun a : ℕ => (a.choose u : ℝ) * (1 : ℝ)) = fun a : ℕ => (a.choose u : ℝ) := by ext a; ring
    rw [h1, fwdDiff_iter_choose_zero]
    by_cases hpu : p = u
    · simp [hpu, hqw]
    · simp [hpu, hqw]
  · rw [ite_eq_right hqw]
    have h0 : (fun a : ℕ => (a.choose u : ℝ) * (0 : ℝ)) = fun _ => 0 := by ext a; ring
    rw [h0, fwdDiff_iter_zero]
    simp [hqw]

/-- Bivariate Newton interpolation on `0 ≤ P ≤ A, 0 ≤ Q ≤ B`. -/
theorem newton_expansion_2d (F : ℕ → ℕ → ℝ) {P Q A B : ℕ} (hP : P ≤ A) (hQ : Q ≤ B) :
    F P Q = ∑ p ∈ Finset.range (A + 1), ∑ q ∈ Finset.range (B + 1),
      fwdDiff2 p q F 0 0 * (P.choose p : ℝ) * (Q.choose q : ℝ) := by
  have h1 := newton_expansion (fun a => F a Q) P A hP
  rw [h1]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h2 := newton_expansion (fun b => fwdDiff^[p] (fun a => F a b) 0) Q B hQ
  have hcomm : fwdDiff^[p] (fun a => F a Q) 0 =
      ∑ q ∈ Finset.range (B + 1), fwdDiff2 p q F 0 0 * (Q.choose q : ℝ) := by
    rw [h2]
    refine Finset.sum_congr rfl fun q _ => ?_
    congr 1
    -- `fwdDiff^[q] (fun b => fwdDiff^[p] (fun a => F a b) 0) 0 = fwdDiff2 p q F 0 0`
    rw [fwdDiff_iter_eq, fwdDiff2, fwdDiff_iter_eq]
    simp only [zero_add]
    have hL : ∑ j ∈ Finset.range (q + 1), (-1 : ℝ) ^ (q - j) * (q.choose j : ℝ) *
          fwdDiff^[p] (fun a => F a j) 0 =
        ∑ j ∈ Finset.range (q + 1), ∑ i ∈ Finset.range (p + 1),
          (-1 : ℝ) ^ (q - j) * (q.choose j : ℝ) * ((-1 : ℝ) ^ (p - i) * (p.choose i : ℝ) * F i j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [fwdDiff_iter_eq, Finset.mul_sum]
      simp only [zero_add]
    have hR : ∑ i ∈ Finset.range (p + 1), (-1 : ℝ) ^ (p - i) * (p.choose i : ℝ) *
          fwdDiff^[q] (F i) 0 =
        ∑ i ∈ Finset.range (p + 1), ∑ j ∈ Finset.range (q + 1),
          (-1 : ℝ) ^ (p - i) * (p.choose i : ℝ) * ((-1 : ℝ) ^ (q - j) * (q.choose j : ℝ) * F i j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [fwdDiff_iter_eq, Finset.mul_sum]
      simp only [zero_add]
    rw [hL, hR, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hcomm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => by ring

/-- Shifted Vandermonde identity in `ℕ`:
`C(x, p') * C(x + d - p', q') = ∑_{r=0}^{q'} C(p' + q' - r, p') * C(x, p' + q' - r) * C(d, r)`. -/
lemma choose_mul_choose_add_sub (x d p' q' : ℕ) :
    x.choose p' * (x + d - p').choose q' =
      ∑ r ∈ Finset.range (q' + 1),
        (p' + q' - r).choose p' * x.choose (p' + q' - r) * d.choose r := by
  by_cases hxp : x < p'
  · rw [Nat.choose_eq_zero_of_lt hxp, zero_mul]
    symm
    refine Finset.sum_eq_zero fun r hr => ?_
    have hrle : r ≤ q' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hlt : x < p' + q' - r := by omega
    rw [Nat.choose_eq_zero_of_lt hlt, mul_zero, zero_mul]
  · push Not at hxp
    have hsub : x + d - p' = (x - p') + d := by omega
    rw [hsub, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => (x - p').choose a * d.choose b), Finset.mul_sum]
    -- Reverse sum index `r ↦ q' - r`
    rw [← Finset.sum_range_reflect (fun r => x.choose p' * ((x - p').choose r * d.choose (q' - r))) (q' + 1)]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrle : r ≤ q' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have h1 : q' + 1 - 1 - r = q' - r := by omega
    have h2 : q' - (q' - r) = r := by omega
    rw [h1, h2]
    have hmul : x.choose p' * (x - p').choose (q' - r) =
        (p' + (q' - r)).choose p' * x.choose (p' + (q' - r)) := by
      have h3 := Nat.choose_mul (n := x) (k := p' + (q' - r)) (s := p') (by omega)
      -- `choose_mul` says: `x.choose (p' + (q'-r)) * (p' + (q'-r)).choose p' = x.choose p' * (x - p').choose (q'-r)`
      have h4 : p' + (q' - r) - p' = q' - r := by omega
      rw [h4] at h3
      linarith [mul_comm (x.choose (p' + (q' - r))) ((p' + (q' - r)).choose p')]
    have h5 : p' + (q' - r) = p' + q' - r := by omega
    rw [h5] at hmul
    calc x.choose p' * ((x - p').choose (q' - r) * d.choose r)
        = (x.choose p' * (x - p').choose (q' - r)) * d.choose r := by ring
      _ = (p' + q' - r).choose p' * x.choose (p' + q' - r) * d.choose r := by rw [hmul]

/-- Applying `fwdDiff2 p q` at `(0, 0)` to `C(x, p') * C(x + d - p', q')`:
vanishes if `p + q ≠ p' + q'` or `q > q'`, and equals `C(p, p')` when `p + q = p' + q'` and `q ≤ q'`. -/
lemma fwdDiff2_shifted_choose_zero (p q p' q' : ℕ) :
    fwdDiff2 p q (fun x d => (x.choose p' : ℝ) * ((x + d - p').choose q' : ℝ)) 0 0 =
      if p + q = p' + q' ∧ q ≤ q' then (p.choose p' : ℝ) else 0 := by
  have hexp : (fun x d => (x.choose p' : ℝ) * ((x + d - p').choose q' : ℝ)) =
      fun x d => ∑ r ∈ Finset.range (q' + 1),
        ((p' + q' - r).choose p' : ℝ) * ((x.choose (p' + q' - r) : ℝ) * (d.choose r : ℝ)) := by
    ext x d
    have h := congrArg (Nat.cast (R := ℝ)) (choose_mul_choose_add_sub x d p' q')
    push_cast at h
    rw [h]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hexp, fwdDiff2_sum]
  have hterm : ∀ r ∈ Finset.range (q' + 1),
      fwdDiff2 p q (fun x d => ((p' + q' - r).choose p' : ℝ) *
        ((x.choose (p' + q' - r) : ℝ) * (d.choose r : ℝ))) 0 0 =
      if p = p' + q' - r ∧ q = r then ((p' + q' - r).choose p' : ℝ) else 0 := by
    intro r _
    rw [fwdDiff2_const_mul, fwdDiff2_prod_choose_zero]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm]
  by_cases hcond : p + q = p' + q' ∧ q ≤ q'
  · rw [ite_eq_left hcond]
    rw [Finset.sum_eq_single q]
    · have hp : p = p' + q' - q := by omega
      rw [ite_eq_left ⟨hp, rfl⟩, ← hp]
    · intro r _ hrq
      rw [ite_eq_right (fun h => hrq h.2.symm)]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [ite_eq_right hcond]
    refine Finset.sum_eq_zero fun r hr => ?_
    have hrle : r ≤ q' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [ite_eq_right]
    rintro ⟨h1, rfl⟩
    exact hcond ⟨by omega, hrle⟩

/-! ## Section 4: Four-Position Contrast Grid and `K_op` Expansion -/

/-- The four-position contrast vector `h_{i, j} = e_{i, j+1} + e_{i+1, j} - e_{i, j} - e_{i+1, j+1}`
parametrized by `(x, d)` where `i = x`, `j = x + d + 2` (`x + d + 4 ≤ n`). -/
def hGridVec (n x d : ℕ) (hxd : x + d + 4 ≤ n) : PairVec n :=
  pairBasis ⟨(⟨x, by omega⟩, ⟨x + d + 3, by omega⟩), by simp only [Fin.mk_lt_mk]; omega⟩ +
  pairBasis ⟨(⟨x + 1, by omega⟩, ⟨x + d + 2, by omega⟩), by simp only [Fin.mk_lt_mk]; omega⟩ -
  pairBasis ⟨(⟨x, by omega⟩, ⟨x + d + 2, by omega⟩), by simp only [Fin.mk_lt_mk]; omega⟩ -
  pairBasis ⟨(⟨x + 1, by omega⟩, ⟨x + d + 3, by omega⟩), by simp only [Fin.mk_lt_mk]; omega⟩

/-- The contrast grid evaluation `H_grid v x d = <hGridVec n x d, v>` on `x + d + 4 ≤ n`
(and `0` outside the valid grid). -/
def H_grid {n : ℕ} (v : PairVec n) (x d : ℕ) : ℝ :=
  if h : x + d + 4 ≤ n then pairDot (hGridVec n x d h) v else 0

/-- Given a block list `L`, `F : Fin n → Fin n → ℝ`, and blocks `A, B`, the discrete
block-pair contrast `G_AB F A B p q`. -/
noncomputable def blockPairContrast {n : ℕ} (L : List ℕ) (hsum : L.sum = n)
    (F : Fin n → Fin n → ℝ) (A B : Fin L.length) (p q : ℕ) : ℝ :=
  if hp : p + 1 < L[A.val] then
    if hq : q + 1 < L[B.val] then
      F (blockElem L hsum A p (by omega)) (blockElem L hsum B (q + 1) hq) +
      F (blockElem L hsum A (p + 1) hp) (blockElem L hsum B q (by omega)) -
      F (blockElem L hsum A p (by omega)) (blockElem L hsum B q (by omega)) -
      F (blockElem L hsum A (p + 1) hp) (blockElem L hsum B (q + 1) hq)
    else 0
  else 0

/-- Distinct-block multinomial factor: number of colorings of `n - 4 - p' - q'` slots
with block `A` reduced by `2 + p'` and block `B` reduced by `2 + q'`. -/
noncomputable def diffBlockMult {n : ℕ} (L : List ℕ) (_hsum : L.sum = n)
    (A B : Fin L.length) (p' q' : ℕ) : ℕ :=
  if h : A ≠ B ∧ p' + 2 ≤ L[A.val] ∧ q' + 2 ≤ L[B.val] then
    let cnt : Fin L.length → ℕ := fun C =>
      if C = A then L[A.val] - (p' + 2)
      else if C = B then L[B.val] - (q' + 2)
      else L[C.val]
    Fintype.card (GenColoring (Fin (n - 4 - p' - q')) cnt)
  else 0

/-- Same-block multinomial factor: number of colorings of `n - 4 - m` slots
with block `A` reduced by `4 + m`. -/
noncomputable def sameBlockMult {n : ℕ} (L : List ℕ) (_hsum : L.sum = n)
    (A : Fin L.length) (m : ℕ) : ℕ :=
  if h : m + 4 ≤ L[A.val] then
    let cnt : Fin L.length → ℕ := fun C =>
      if C = A then L[A.val] - (m + 4) else L[C.val]
    Fintype.card (GenColoring (Fin (n - 4 - m)) cnt)
  else 0

lemma diffBlockMult_pos {n : ℕ} (L : List ℕ) (hsum : L.sum = n)
    (A B : Fin L.length) (hAB : A ≠ B) {p' q' : ℕ}
    (hp : p' + 2 ≤ L[A.val]) (hq : q' + 2 ≤ L[B.val]) :
    0 < diffBlockMult L hsum A B p' q' := by
  unfold diffBlockMult
  rw [dite_eq_left ⟨hAB, hp, hq⟩]
  set cnt : Fin L.length → ℕ := fun C =>
    if C = A then L[A.val] - (p' + 2) else if C = B then L[B.val] - (q' + 2) else L[C.val]
  have hsumL : (∑ C : Fin L.length, L[C.val]) = n := by
    simpa [Fin.sum_univ_def, List.sum_ofFn] using hsum
  have hleAB : L[A.val] + L[B.val] ≤ n := by
    have hsub : ({A, B} : Finset (Fin L.length)) ⊆ Finset.univ := Finset.subset_univ _
    have h1 := Finset.sum_le_sum_of_subset (f := fun C : Fin L.length => L[C.val]) hsub
    rw [Finset.sum_pair hAB, hsumL] at h1
    exact h1
  have hsum_cnt : (∑ C : Fin L.length, cnt C) = Fintype.card (Fin (n - 4 - p' - q')) := by
    rw [Fintype.card_fin]
    have hadd : (∑ C : Fin L.length, cnt C) + (p' + 2) + (q' + 2) = ∑ C : Fin L.length, L[C.val] := by
      have hA : L[A.val] = cnt A + (p' + 2) := by
        simp only [cnt, ↓reduceIte]; omega
      have hB : L[B.val] = cnt B + (q' + 2) := by
        simp only [cnt, hAB.symm, ↓reduceIte]; omega
      have hrest : ∑ C ∈ Finset.univ.erase A |>.erase B, cnt C =
          ∑ C ∈ Finset.univ.erase A |>.erase B, L[C.val] := by
        refine Finset.sum_congr rfl fun C hC => ?_
        have hCB : C ≠ B := (Finset.mem_erase.mp hC).1
        have hCA : C ≠ A := (Finset.mem_erase.mp (Finset.mem_erase.mp hC).2).1
        simp [cnt, hCA, hCB]
      have hBmem : B ∈ (Finset.univ : Finset (Fin L.length)).erase A :=
        Finset.mem_erase.mpr ⟨hAB.symm, Finset.mem_univ _⟩
      have hsplit1 := Finset.add_sum_erase Finset.univ (fun C => cnt C) (Finset.mem_univ A)
      have hsplit2 := Finset.add_sum_erase _ (fun C => cnt C) hBmem
      have hsplit3 := Finset.add_sum_erase Finset.univ (fun C => L[C.val]) (Finset.mem_univ A)
      have hsplit4 := Finset.add_sum_erase _ (fun C => L[C.val]) hBmem
      omega
    omega
  have hcard := card_genColoring_mul_prod_fact (Fin (n - 4 - p' - q')) cnt hsum_cnt
  by_contra hzero
  push Not at hzero
  have hz : Fintype.card (GenColoring (Fin (n - 4 - p' - q')) cnt) = 0 := Nat.eq_zero_of_le_zero hzero
  rw [hz, zero_mul] at hcard
  exact Nat.factorial_ne_zero _ hcard.symm

/-- Exact double-counting of `∑ C(P(c), p') * C(Q(c), q')` over colorings with
`(i, i+1)` colored `A` and `(j, j+1)` colored `B` (`A ≠ B`). -/
lemma sum_diff_block_choose {n x d : ℕ} (hxd : x + d + 4 ≤ n)
    (L : List ℕ) (hsum : L.sum = n) (A B : Fin L.length) (hAB : A ≠ B)
    (p' q' : ℕ) (hp' : p' + 2 ≤ L[A.val]) (hq' : q' + 2 ≤ L[B.val]) :
    let i0 : Fin n := ⟨x, by omega⟩
    let i1 : Fin n := ⟨x + 1, by omega⟩
    let j0 : Fin n := ⟨x + d + 2, by omega⟩
    let j1 : Fin n := ⟨x + d + 3, by omega⟩
    (∑ c ∈ (Finset.univ : Finset (BlockColoring L)).filter
        (fun c => c.1 i0 = A ∧ c.1 i1 = A ∧ c.1 j0 = B ∧ c.1 j1 = B),
      (((Finset.univ.filter (fun m : Fin n => m < i0 ∧ c.1 m = A)).card).choose p' : ℝ) *
      (((Finset.univ.filter (fun m : Fin n => m < j0 ∧ c.1 m = B)).card).choose q' : ℝ)) =
      (diffBlockMult L hsum A B p' q' : ℝ) *
        (x.choose p' : ℝ) * ((x + d - p').choose q' : ℝ) := by
  intro i0 i1 j0 j1
  -- Work in `ℕ` first, then cast to `ℝ`.
  suffices hnat :
      (∑ c ∈ (Finset.univ : Finset (BlockColoring L)).filter
          (fun c => c.1 i0 = A ∧ c.1 i1 = A ∧ c.1 j0 = B ∧ c.1 j1 = B),
        ((Finset.univ.filter (fun m : Fin n => m < i0 ∧ c.1 m = A)).card).choose p' *
        ((Finset.univ.filter (fun m : Fin n => m < j0 ∧ c.1 m = B)).card).choose q') =
      diffBlockMult L hsum A B p' q' * x.choose p' * (x + d - p').choose q' by
    have hc := congrArg (Nat.cast (R := ℝ)) hnat
    push_cast at hc
    exact hc
  let prefX : Finset (Fin n) := Finset.univ.filter (fun m : Fin n => m < i0)
  let prefY : Finset (Fin n) := Finset.univ.filter (fun m : Fin n => m < j0 ∧ m ≠ i0 ∧ m ≠ i1)
  have hcardX : prefX.card = x := by
    have heq : prefX = Finset.Iio i0 := by ext m; simp [prefX]
    rw [heq, Fin.card_Iio]
  have hcardY : prefY.card = x + d := by
    have hsub : ({i0, i1} : Finset (Fin n)) ⊆ Finset.Iio j0 := by
      intro m hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · simp only [Finset.mem_Iio, Fin.lt_def, i0, j0]; omega
      · simp only [Finset.mem_Iio, Fin.lt_def, i1, j0]; omega
    have heq : prefY = Finset.Iio j0 \ {i0, i1} := by
      ext m; simp [prefY, Finset.mem_sdiff, Finset.mem_Iio]
    rw [heq, Finset.card_sdiff_of_subset hsub, Fin.card_Iio,
        Finset.card_pair (by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega)]
    dsimp only [j0]; omega
  have hXsubY : prefX ⊆ prefY := by
    intro m hm
    have hlt : m < i0 := (Finset.mem_filter.mp hm).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ne_of_lt hlt, ?_⟩
    · exact lt_trans hlt (by simp only [Fin.lt_def, i0, j0]; omega)
    · exact ne_of_lt (lt_trans hlt (by simp only [Fin.lt_def, i0, i1]; omega))
  -- Rewrite LHS as cardinality of triples `(c, U, V)`.
  let Surv := (Finset.univ : Finset (BlockColoring L)).filter
    (fun c => c.1 i0 = A ∧ c.1 i1 = A ∧ c.1 j0 = B ∧ c.1 j1 = B)
  have hLHS :
      (∑ c ∈ Surv,
        ((Finset.univ.filter (fun m : Fin n => m < i0 ∧ c.1 m = A)).card).choose p' *
        ((Finset.univ.filter (fun m : Fin n => m < j0 ∧ c.1 m = B)).card).choose q') =
      ∑ U ∈ prefX.powersetCard p', ∑ V ∈ (prefY \ U).powersetCard q',
        (Surv.filter (fun c => (∀ m ∈ U, c.1 m = A) ∧ (∀ m ∈ V, c.1 m = B))).card := by
    -- Express each summand as double sum over `(U, V)` of indicator `1`
    have hstep : ∀ c ∈ Surv,
        ((Finset.univ.filter (fun m : Fin n => m < i0 ∧ c.1 m = A)).card).choose p' *
        ((Finset.univ.filter (fun m : Fin n => m < j0 ∧ c.1 m = B)).card).choose q' =
        ∑ U ∈ prefX.powersetCard p', ∑ V ∈ (prefY \ U).powersetCard q',
          if (∀ m ∈ U, c.1 m = A) ∧ (∀ m ∈ V, c.1 m = B) then 1 else 0 := by
      intro c hc
      have hcs := (Finset.mem_filter.mp hc).2
      let SA := Finset.univ.filter (fun m : Fin n => m < i0 ∧ c.1 m = A)
      let SB := Finset.univ.filter (fun m : Fin n => m < j0 ∧ c.1 m = B)
      have hSA_sub : SA ⊆ prefX := fun m hm =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm).2.1⟩
      have hSB_sub : SB ⊆ prefY := by
        intro m hm
        have h := (Finset.mem_filter.mp hm).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, ?_, ?_⟩
        · intro heq; subst heq; exact hAB (hcs.1.symm.trans h.2)
        · intro heq; subst heq; exact hAB (hcs.2.1.symm.trans h.2)
      have hSA_card : SA.card.choose p' = (SA.powersetCard p').card := (Finset.card_powersetCard _ _).symm
      have hSB_card : SB.card.choose q' = (SB.powersetCard q').card := (Finset.card_powersetCard _ _).symm
      rw [hSA_card, hSB_card]
      have hsumU : (SA.powersetCard p').card * (SB.powersetCard q').card =
          ∑ U ∈ prefX.powersetCard p', if U ∈ SA.powersetCard p' then (SB.powersetCard q').card else 0 := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        congr 1
        have heq : (prefX.powersetCard p').filter (fun U => U ∈ SA.powersetCard p') = SA.powersetCard p' := by
          ext U
          simp only [Finset.mem_filter, Finset.mem_powersetCard, and_iff_right_iff_imp]
          exact fun ⟨hU, hUc⟩ => ⟨hU.trans hSA_sub, hUc⟩
        rw [heq]
      rw [hsumU]
      refine Finset.sum_congr rfl fun U hU => ?_
      have hU_in : U ∈ SA.powersetCard p' ↔ ∀ m ∈ U, c.1 m = A := by
        have hUp := Finset.mem_powersetCard.mp hU
        simp only [Finset.mem_powersetCard, hUp.2, and_true]
        constructor
        · intro hsub m hm; exact (Finset.mem_filter.mp (hsub hm)).2.2
        · intro hall m hm
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (hUp.1 hm)).2, hall m hm⟩
      by_cases hUA : ∀ m ∈ U, c.1 m = A
      · rw [ite_eq_left (hU_in.mpr hUA)]
        have hSB_sub_diff : SB ⊆ prefY \ U := by
          intro m hm
          refine Finset.mem_sdiff.mpr ⟨hSB_sub hm, fun hmU => ?_⟩
          exact hAB ((hUA m hmU).symm.trans (Finset.mem_filter.mp hm).2.2)
        have hinner : (SB.powersetCard q').card =
            ∑ V ∈ (prefY \ U).powersetCard q', if ∀ m ∈ V, c.1 m = B then 1 else 0 := by
          rw [Finset.sum_boole, Nat.cast_id]
          congr 1
          ext V
          simp only [Finset.mem_filter, Finset.mem_powersetCard]
          constructor
          · intro ⟨hVsub, hVcard⟩
            exact ⟨⟨hVsub.trans hSB_sub_diff, hVcard⟩, fun m hm => (Finset.mem_filter.mp (hVsub hm)).2.2⟩
          · intro ⟨⟨hVsub, hVcard⟩, hVB⟩
            refine ⟨fun m hm => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hVsub hm)).1).2.1, hVB m hm⟩, hVcard⟩
        rw [hinner]
        refine Finset.sum_congr rfl fun V _ => ?_
        by_cases hVB : ∀ m ∈ V, c.1 m = B
        · rw [ite_eq_left hVB, ite_eq_left ⟨hUA, hVB⟩]
        · rw [ite_eq_right hVB, ite_eq_right (fun h => hVB h.2)]
      · rw [ite_eq_right (mt hU_in.mp hUA)]
        symm
        refine Finset.sum_eq_zero fun V _ => by simp only [hUA, false_and, ↓reduceIte]
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun V _ => ?_
    rw [Finset.sum_boole, Nat.cast_id]
  rw [hLHS]
  -- Each fiber `(U, V)` has exact cardinality `diffBlockMult L hsum A B p' q'`.
  have hfiber : ∀ U ∈ prefX.powersetCard p', ∀ V ∈ (prefY \ U).powersetCard q',
      (Surv.filter (fun c => (∀ m ∈ U, c.1 m = A) ∧ (∀ m ∈ V, c.1 m = B))).card =
        diffBlockMult L hsum A B p' q' := by
    intro U hU V hV
    have hUp := Finset.mem_powersetCard.mp hU
    have hVp := Finset.mem_powersetCard.mp hV
    -- Define the fixed set `S = {i0, i1, j0, j1} ∪ U ∪ V` and partial coloring `f`.
    let SA_set : Finset (Fin n) := {i0, i1} ∪ U
    let SB_set : Finset (Fin n) := {j0, j1} ∪ V
    have hdisj_i0U : i0 ∉ U := fun hm =>
      lt_irrefl _ (Finset.mem_filter.mp (hUp.1 hm)).2
    have hdisj_i1U : i1 ∉ U := fun hm => by
      have h := (Finset.mem_filter.mp (hUp.1 hm)).2
      simp only [Fin.lt_def, i0, i1] at h; omega
    have hdisj_j0V : j0 ∉ V := fun hm =>
      lt_irrefl _ (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hVp.1 hm)).1).2.1
    have hdisj_j1V : j1 ∉ V := fun hm => by
      have h := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hVp.1 hm)).1).2.1
      simp only [Fin.lt_def, j0, j1] at h; omega
    have hSA_card : SA_set.card = p' + 2 := by
      have hdisj : Disjoint ({i0, i1} : Finset (Fin n)) U := by
        rw [Finset.disjoint_left]
        intro m hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl <;> assumption
      rw [Finset.card_union_of_disjoint hdisj,
          Finset.card_pair (by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega),
          hUp.2]
      omega
    have hSB_card : SB_set.card = q' + 2 := by
      have hdisj : Disjoint ({j0, j1} : Finset (Fin n)) V := by
        rw [Finset.disjoint_left]
        intro m hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl <;> assumption
      rw [Finset.card_union_of_disjoint hdisj,
          Finset.card_pair (by intro h; have := congrArg Fin.val h; dsimp [j0, j1] at this; omega),
          hVp.2]
      omega
    have hdisj_AB : Disjoint SA_set SB_set := by
      rw [Finset.disjoint_left]
      intro m hmA hmB
      simp only [SA_set, SB_set, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmA hmB
      rcases hmA with (rfl | rfl) | hmU
      · rcases hmB with (h | h) | hmV
        · have := congrArg Fin.val h; dsimp [i0, j0] at this; omega
        · have := congrArg Fin.val h; dsimp [i0, j1] at this; omega
        · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hVp.1 hmV)).1).2.2.1 rfl
      · rcases hmB with (h | h) | hmV
        · have := congrArg Fin.val h; dsimp [i1, j0] at this; omega
        · have := congrArg Fin.val h; dsimp [i1, j1] at this; omega
        · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hVp.1 hmV)).1).2.2.2 rfl
      · rcases hmB with (rfl | rfl) | hmV
        · have h := (Finset.mem_filter.mp (hUp.1 hmU)).2
          simp only [Fin.lt_def, i0, j0] at h; omega
        · have h := (Finset.mem_filter.mp (hUp.1 hmU)).2
          simp only [Fin.lt_def, i0, j1] at h; omega
        · exact (Finset.mem_sdiff.mp (hVp.1 hmV)).2 hmU
    let S := SA_set ∪ SB_set
    have hS_card : S.card = 4 + p' + q' := by
      rw [Finset.card_union_of_disjoint hdisj_AB, hSA_card, hSB_card]; omega
    let f : S → Fin L.length := fun m => if m.1 ∈ SA_set then A else B
    have hused : ∀ C : Fin L.length,
        (Finset.univ.filter (fun m : S => f m = C)).card =
          if C = A then p' + 2 else if C = B then q' + 2 else 0 := by
      intro C
      by_cases hCA : C = A
      · subst hCA
        rw [ite_eq_left rfl]
        have hbij : (Finset.univ.filter (fun m : S => f m = C)).card = SA_set.card := by
          refine Finset.card_bij (fun m _ => m.1) ?_ ?_ ?_
          · intro m hm
            have hf := (Finset.mem_filter.mp hm).2
            by_contra hnot
            dsimp only [f] at hf
            rw [ite_eq_right hnot] at hf
            exact hAB hf.symm
          · intro m₁ _ m₂ _ h; exact Subtype.ext h
          · intro m hm
            refine ⟨⟨m, Finset.mem_union_left _ hm⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ite_eq_left hm⟩, rfl⟩
        rw [hbij, hSA_card]
      · rw [ite_eq_right hCA]
        by_cases hCB : C = B
        · subst hCB
          rw [ite_eq_left rfl]
          have hbij : (Finset.univ.filter (fun m : S => f m = C)).card = SB_set.card := by
            refine Finset.card_bij (fun m _ => m.1) ?_ ?_ ?_
            · intro m hm
              have hf := (Finset.mem_filter.mp hm).2
              have hnotA : m.1 ∉ SA_set := by
                intro hA
                dsimp only [f] at hf
                rw [ite_eq_left hA] at hf
                exact hAB hf
              exact (Finset.mem_union.mp m.2).resolve_left hnotA
            · intro m₁ _ m₂ _ h; exact Subtype.ext h
            · intro m hm
              have hnotA : m ∉ SA_set := fun hA => Finset.disjoint_left.mp hdisj_AB hA hm
              refine ⟨⟨m, Finset.mem_union_right _ hm⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ite_eq_right hnotA⟩, rfl⟩
          rw [hbij, hSB_card]
        · rw [ite_eq_right hCB]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro m _
          dsimp only [f]
          split_ifs
          · exact Ne.symm hCA
          · exact Ne.symm hCB
    have hle : ∀ C : Fin L.length,
        (Finset.univ.filter (fun m : S => f m = C)).card ≤ L[C.val] := by
      intro C; rw [hused C]; split_ifs with h1 h2
      · subst h1; exact hp'
      · subst h2; exact hq'
      · exact Nat.zero_le _
    -- Match the filter cardinality with `Fintype.card { c : BlockColoring L // ∀ m : S, c.1 m.1 = f m }`.
    have hcard_filter : (Surv.filter (fun c => (∀ m ∈ U, c.1 m = A) ∧ (∀ m ∈ V, c.1 m = B))).card =
        Fintype.card { c : BlockColoring L // ∀ m : S, c.1 m.1 = f m } := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun ⟨c, hc⟩ => ⟨c, by
            intro m
            have h1 := Finset.mem_filter.mp hc
            have h2 := (Finset.mem_filter.mp h1.1).2
            dsimp only [f]
            by_cases hmA : m.1 ∈ SA_set
            · rw [ite_eq_left hmA]
              simp only [SA_set, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmA
              rcases hmA with (hm0 | hm1) | hmU
              · rw [hm0]; exact h2.1
              · rw [hm1]; exact h2.2.1
              · exact h1.2.1 m.1 hmU
            · rw [ite_eq_right hmA]
              have hmB := (Finset.mem_union.mp m.2).resolve_left hmA
              simp only [SB_set, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmB
              rcases hmB with (hm0 | hm1) | hmV
              · rw [hm0]; exact h2.2.2.1
              · rw [hm1]; exact h2.2.2.2
              · exact h1.2.2 m.1 hmV⟩
          invFun := fun ⟨c, hc⟩ => ⟨c, by
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
            · exact (hc ⟨i0, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))⟩).trans
                (ite_eq_left (Finset.mem_union_left _ (Finset.mem_insert_self _ _)))
            · exact (hc ⟨i1, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩).trans
                (ite_eq_left (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
            · have hn : j0 ∉ SA_set := fun hA => Finset.disjoint_left.mp hdisj_AB hA
                (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
              exact (hc ⟨j0, Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))⟩).trans (ite_eq_right hn)
            · have hn : j1 ∉ SA_set := fun hA => Finset.disjoint_left.mp hdisj_AB hA
                (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
              exact (hc ⟨j1, Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩).trans (ite_eq_right hn)
            · intro m hmU
              exact (hc ⟨m, Finset.mem_union_left _ (Finset.mem_union_right _ hmU)⟩).trans
                (ite_eq_left (Finset.mem_union_right _ hmU))
            · intro m hmV
              have hn : m ∉ SA_set := fun hA => Finset.disjoint_left.mp hdisj_AB hA (Finset.mem_union_right _ hmV)
              exact (hc ⟨m, Finset.mem_union_right _ (Finset.mem_union_right _ hmV)⟩).trans (ite_eq_right hn)⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
    rw [hcard_filter]
    -- Compare both sides via `card_genColoring_restrict` and `card_genColoring_mul_prod_fact`.
    have hsumL : (∑ C : Fin L.length, L[C.val]) = Fintype.card (Fin n) := by
      rw [Fintype.card_fin]; simpa [Fin.sum_univ_def, List.sum_ofFn] using hsum
    have hc1 := card_genColoring_restrict (fun C : Fin L.length => L[C.val]) hsumL S f hle
    rw [Fintype.card_fin, hS_card] at hc1
    unfold diffBlockMult
    rw [dite_eq_left ⟨hAB, hp', hq'⟩]
    set cnt : Fin L.length → ℕ := fun C =>
      if C = A then L[A.val] - (p' + 2) else if C = B then L[B.val] - (q' + 2) else L[C.val]
    have hcnt_eq : ∀ C : Fin L.length,
        L[C.val] - (Finset.univ.filter (fun m : S => f m = C)).card = cnt C := by
      intro C; rw [hused C]; dsimp only [cnt]
      split_ifs with h1 h2
      · subst h1; rfl
      · subst h2; rfl
      · simp
    have hprod_eq : (∏ C : Fin L.length, (L[C.val] - (Finset.univ.filter (fun m : S => f m = C)).card).factorial) =
        ∏ C : Fin L.length, (cnt C).factorial :=
      Finset.prod_congr rfl fun C _ => by rw [hcnt_eq C]
    rw [hprod_eq] at hc1
    have hsum_cnt : (∑ C : Fin L.length, cnt C) = Fintype.card (Fin (n - 4 - p' - q')) := by
      rw [Fintype.card_fin]
      have hused_sum : (∑ C : Fin L.length, (Finset.univ.filter (fun m : S => f m = C)).card) = S.card := by
        have h := Finset.card_eq_sum_card_fiberwise (f := f) (s := (Finset.univ : Finset S))
          (t := (Finset.univ : Finset (Fin L.length))) (fun _ _ => Finset.mem_univ _)
        simpa [Fintype.card_coe] using h.symm
      have hadd : (∑ C : Fin L.length, cnt C) + S.card = n := by
        rw [← hused_sum, ← Finset.sum_add_distrib]
        have : ∀ C : Fin L.length, cnt C + (Finset.univ.filter (fun m : S => f m = C)).card = L[C.val] := by
          intro C; rw [← hcnt_eq C]; exact Nat.sub_add_cancel (hle C)
        rw [Finset.sum_congr rfl fun C _ => this C]
        simpa [Fintype.card_fin] using hsumL
      omega
    have hc2 := card_genColoring_mul_prod_fact (Fin (n - 4 - p' - q')) cnt hsum_cnt
    rw [Fintype.card_fin] at hc2
    have hsub_eq : n - (4 + p' + q') = n - 4 - p' - q' := by omega
    rw [hsub_eq] at hc1
    have hprod_pos : 0 < ∏ C : Fin L.length, (cnt C).factorial :=
      Finset.prod_pos fun C _ => Nat.factorial_pos _
    exact Nat.eq_of_mul_eq_mul_right hprod_pos (hc1.trans hc2.symm)
  -- Sum the constant `diffBlockMult` over `(U, V)`.
  calc
    (∑ U ∈ prefX.powersetCard p', ∑ V ∈ (prefY \ U).powersetCard q',
        (Surv.filter (fun c => (∀ m ∈ U, c.1 m = A) ∧ (∀ m ∈ V, c.1 m = B))).card)
        = ∑ U ∈ prefX.powersetCard p', ∑ _V ∈ (prefY \ U).powersetCard q',
            diffBlockMult L hsum A B p' q' := by
          refine Finset.sum_congr rfl fun U hU => Finset.sum_congr rfl fun V hV => hfiber U hU V hV
    _ = ∑ U ∈ prefX.powersetCard p',
          ((prefY \ U).card.choose q') * diffBlockMult L hsum A B p' q' := by
          refine Finset.sum_congr rfl fun U _ => ?_
          rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
    _ = ∑ _U ∈ prefX.powersetCard p',
          ((x + d - p').choose q') * diffBlockMult L hsum A B p' q' := by
          refine Finset.sum_congr rfl fun U hU => ?_
          have hUp := Finset.mem_powersetCard.mp hU
          rw [Finset.card_sdiff_of_subset (hUp.1.trans hXsubY), hcardY, hUp.2]
    _ = (x.choose p') * (((x + d - p').choose q') * diffBlockMult L hsum A B p' q') := by
          rw [Finset.sum_const, Finset.card_powersetCard, hcardX, smul_eq_mul]
    _ = diffBlockMult L hsum A B p' q' * x.choose p' * (x + d - p').choose q' := by ring

/-- Exact double-counting of `∑ C(P(c), p') * C(R(c), r')` over colorings with
`(i, i+1, j, j+1)` all colored `A`. -/
lemma sum_same_block_choose {n x d : ℕ} (hxd : x + d + 4 ≤ n)
    (L : List ℕ) (hsum : L.sum = n) (A : Fin L.length)
    (p' r' : ℕ) (hpr : p' + r' + 4 ≤ L[A.val]) :
    let i0 : Fin n := ⟨x, by omega⟩
    let i1 : Fin n := ⟨x + 1, by omega⟩
    let j0 : Fin n := ⟨x + d + 2, by omega⟩
    let j1 : Fin n := ⟨x + d + 3, by omega⟩
    (∑ c ∈ (Finset.univ : Finset (BlockColoring L)).filter
        (fun c => c.1 i0 = A ∧ c.1 i1 = A ∧ c.1 j0 = A ∧ c.1 j1 = A),
      (((Finset.univ.filter (fun m : Fin n => m < i0 ∧ c.1 m = A)).card).choose p' : ℝ) *
      (((Finset.univ.filter (fun m : Fin n => i1 < m ∧ m < j0 ∧ c.1 m = A)).card).choose r' : ℝ)) =
      (sameBlockMult L hsum A (p' + r') : ℝ) * (x.choose p' : ℝ) * (d.choose r' : ℝ) := by
  intro i0 i1 j0 j1
  suffices hnat :
      (∑ c ∈ (Finset.univ : Finset (BlockColoring L)).filter
          (fun c => c.1 i0 = A ∧ c.1 i1 = A ∧ c.1 j0 = A ∧ c.1 j1 = A),
        ((Finset.univ.filter (fun m : Fin n => m < i0 ∧ c.1 m = A)).card).choose p' *
        ((Finset.univ.filter (fun m : Fin n => i1 < m ∧ m < j0 ∧ c.1 m = A)).card).choose r') =
      sameBlockMult L hsum A (p' + r') * x.choose p' * d.choose r' by
    have hc := congrArg (Nat.cast (R := ℝ)) hnat
    push_cast at hc
    exact hc
  let prefX : Finset (Fin n) := Finset.univ.filter (fun m : Fin n => m < i0)
  let midD : Finset (Fin n) := Finset.univ.filter (fun m : Fin n => i1 < m ∧ m < j0)
  have hcardX : prefX.card = x := by
    have heq : prefX = Finset.Iio i0 := by ext m; simp [prefX]
    rw [heq, Fin.card_Iio]
  have hcardD : midD.card = d := by
    have hbij : midD.card = (Finset.range d).card := by
      refine Finset.card_bij (fun m _ => m.val - (x + 2)) ?_ ?_ ?_
      · intro m hm
        have h := (Finset.mem_filter.mp hm).2
        simp only [Fin.lt_def, i1, j0] at h
        exact Finset.mem_range.mpr (by omega)
      · intro m₁ hm₁ m₂ hm₂ heq
        have h1 := (Finset.mem_filter.mp hm₁).2
        have h2 := (Finset.mem_filter.mp hm₂).2
        simp only [Fin.lt_def, i1, j0] at h1 h2
        exact Fin.ext (by omega)
      · intro k hk
        have hkd := Finset.mem_range.mp hk
        refine ⟨⟨x + 2 + k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, by dsimp only; omega⟩
        · simp only [Fin.lt_def, i1]; omega
        · simp only [Fin.lt_def, j0]; omega
    rw [hbij, Finset.card_range]
  let Surv := (Finset.univ : Finset (BlockColoring L)).filter
    (fun c => c.1 i0 = A ∧ c.1 i1 = A ∧ c.1 j0 = A ∧ c.1 j1 = A)
  have hLHS :
      (∑ c ∈ Surv,
        ((Finset.univ.filter (fun m : Fin n => m < i0 ∧ c.1 m = A)).card).choose p' *
        ((Finset.univ.filter (fun m : Fin n => i1 < m ∧ m < j0 ∧ c.1 m = A)).card).choose r') =
      ∑ U ∈ prefX.powersetCard p', ∑ V ∈ midD.powersetCard r',
        (Surv.filter (fun c => (∀ m ∈ U, c.1 m = A) ∧ (∀ m ∈ V, c.1 m = A))).card := by
    have hstep : ∀ c ∈ Surv,
        ((Finset.univ.filter (fun m : Fin n => m < i0 ∧ c.1 m = A)).card).choose p' *
        ((Finset.univ.filter (fun m : Fin n => i1 < m ∧ m < j0 ∧ c.1 m = A)).card).choose r' =
        ∑ U ∈ prefX.powersetCard p', ∑ V ∈ midD.powersetCard r',
          if (∀ m ∈ U, c.1 m = A) ∧ (∀ m ∈ V, c.1 m = A) then 1 else 0 := by
      intro c _
      let SA := Finset.univ.filter (fun m : Fin n => m < i0 ∧ c.1 m = A)
      let SB := Finset.univ.filter (fun m : Fin n => i1 < m ∧ m < j0 ∧ c.1 m = A)
      have h1 : SA.card.choose p' = ∑ U ∈ prefX.powersetCard p', if ∀ m ∈ U, c.1 m = A then 1 else 0 := by
        rw [← Finset.card_powersetCard, Finset.sum_boole, Nat.cast_id]
        congr 1; ext U
        simp only [Finset.mem_powersetCard, Finset.mem_filter]
        constructor
        · intro ⟨hsub, hcard⟩
          exact ⟨⟨fun m hm => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (hsub hm)).2.1⟩,
            hcard⟩, fun m hm => (Finset.mem_filter.mp (hsub hm)).2.2⟩
        · intro ⟨⟨hsub, hcard⟩, hall⟩
          exact ⟨fun m hm => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp (hsub hm)).2, hall m hm⟩, hcard⟩
      have h2 : SB.card.choose r' = ∑ V ∈ midD.powersetCard r', if ∀ m ∈ V, c.1 m = A then 1 else 0 := by
        rw [← Finset.card_powersetCard, Finset.sum_boole, Nat.cast_id]
        congr 1; ext V
        simp only [Finset.mem_powersetCard, Finset.mem_filter]
        constructor
        · intro ⟨hsub, hcard⟩
          exact ⟨⟨fun m hm => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp (hsub hm)).2.1, (Finset.mem_filter.mp (hsub hm)).2.2.1⟩, hcard⟩,
            fun m hm => (Finset.mem_filter.mp (hsub hm)).2.2.2⟩
        · intro ⟨⟨hsub, hcard⟩, hall⟩
          exact ⟨fun m hm => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp (hsub hm)).2.1, (Finset.mem_filter.mp (hsub hm)).2.2, hall m hm⟩, hcard⟩
      rw [h1, h2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun U _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun V _ => ?_
      have hite : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
          (if P then (1 : ℕ) else 0) * (if Q then 1 else 0) = if P ∧ Q then 1 else 0 := by
        intro P Q _ _
        by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
      exact hite _ _
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun V _ => ?_
    rw [Finset.sum_boole, Nat.cast_id]
  rw [hLHS]
  have hfiber : ∀ U ∈ prefX.powersetCard p', ∀ V ∈ midD.powersetCard r',
      (Surv.filter (fun c => (∀ m ∈ U, c.1 m = A) ∧ (∀ m ∈ V, c.1 m = A))).card =
        sameBlockMult L hsum A (p' + r') := by
    intro U hU V hV
    have hUp := Finset.mem_powersetCard.mp hU
    have hVp := Finset.mem_powersetCard.mp hV
    let M4 : Finset (Fin n) := {i0, i1, j0, j1}
    have hM4_card : M4.card = 4 := by
      have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
      have hi0j0 : i0 ≠ j0 := by intro h; have := congrArg Fin.val h; dsimp [i0, j0] at this; omega
      have hi0j1 : i0 ≠ j1 := by intro h; have := congrArg Fin.val h; dsimp [i0, j1] at this; omega
      have hi1j0 : i1 ≠ j0 := by intro h; have := congrArg Fin.val h; dsimp [i1, j0] at this; omega
      have hi1j1 : i1 ≠ j1 := by intro h; have := congrArg Fin.val h; dsimp [i1, j1] at this; omega
      have hj01 : j0 ≠ j1 := by intro h; have := congrArg Fin.val h; dsimp [j0, j1] at this; omega
      simp [M4, hi01, hi0j0, hi0j1, hi1j0, hi1j1, hj01]
    have hdisj_UV : Disjoint U V := by
      rw [Finset.disjoint_left]
      intro m hmU hmV
      have h1 := (Finset.mem_filter.mp (hUp.1 hmU)).2
      have h2 := (Finset.mem_filter.mp (hVp.1 hmV)).2.1
      simp only [Fin.lt_def, i0, i1] at h1 h2; omega
    have hdisj_M4_UV : Disjoint M4 (U ∪ V) := by
      rw [Finset.disjoint_left]
      intro m hmM hmUV
      simp only [M4, Finset.mem_insert, Finset.mem_singleton] at hmM
      rcases Finset.mem_union.mp hmUV with hmU | hmV
      · have h := (Finset.mem_filter.mp (hUp.1 hmU)).2
        rcases hmM with rfl | rfl | rfl | rfl <;> (simp only [Fin.lt_def, i0, i1, j0, j1] at h; omega)
      · have h := (Finset.mem_filter.mp (hVp.1 hmV)).2
        rcases hmM with rfl | rfl | rfl | rfl <;> (simp only [Fin.lt_def, i0, i1, j0, j1] at h; omega)
    let S := M4 ∪ (U ∪ V)
    have hS_card : S.card = 4 + (p' + r') := by
      rw [Finset.card_union_of_disjoint hdisj_M4_UV, Finset.card_union_of_disjoint hdisj_UV,
        hM4_card, hUp.2, hVp.2]
    let f : S → Fin L.length := fun _ => A
    have hused : ∀ C : Fin L.length,
        (Finset.univ.filter (fun m : S => f m = C)).card =
          if C = A then 4 + (p' + r') else 0 := by
      intro C
      by_cases hCA : C = A
      · subst hCA
        simp [f, hS_card]
      · rw [ite_eq_right hCA, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro _ _; exact Ne.symm hCA
    have hle : ∀ C : Fin L.length, (Finset.univ.filter (fun m : S => f m = C)).card ≤ L[C.val] := by
      intro C; rw [hused C]; split_ifs with hCA
      · subst hCA; omega
      · exact Nat.zero_le _
    have hcard_filter : (Surv.filter (fun c => (∀ m ∈ U, c.1 m = A) ∧ (∀ m ∈ V, c.1 m = A))).card =
        Fintype.card { c : BlockColoring L // ∀ m : S, c.1 m.1 = f m } := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun ⟨c, hc⟩ => ⟨c, by
            intro m
            have h1 := Finset.mem_filter.mp hc
            have h2 := (Finset.mem_filter.mp h1.1).2
            rcases Finset.mem_union.mp m.2 with hmM | hmUV
            · simp only [M4, Finset.mem_insert, Finset.mem_singleton] at hmM
              rcases hmM with h | h | h | h <;> rw [h]
              · exact h2.1
              · exact h2.2.1
              · exact h2.2.2.1
              · exact h2.2.2.2
            · rcases Finset.mem_union.mp hmUV with hmU | hmV
              · exact h1.2.1 m.1 hmU
              · exact h1.2.2 m.1 hmV⟩
          invFun := fun ⟨c, hc⟩ => ⟨c, by
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
            · exact hc ⟨i0, Finset.mem_union_left _ (by simp [M4])⟩
            · exact hc ⟨i1, Finset.mem_union_left _ (by simp [M4])⟩
            · exact hc ⟨j0, Finset.mem_union_left _ (by simp [M4])⟩
            · exact hc ⟨j1, Finset.mem_union_left _ (by simp [M4])⟩
            · intro m hmU; exact hc ⟨m, Finset.mem_union_right _ (Finset.mem_union_left _ hmU)⟩
            · intro m hmV; exact hc ⟨m, Finset.mem_union_right _ (Finset.mem_union_right _ hmV)⟩⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
    rw [hcard_filter]
    have hsumL : (∑ C : Fin L.length, L[C.val]) = Fintype.card (Fin n) := by
      rw [Fintype.card_fin]; simpa [Fin.sum_univ_def, List.sum_ofFn] using hsum
    have hc1 := card_genColoring_restrict (fun C : Fin L.length => L[C.val]) hsumL S f hle
    rw [Fintype.card_fin, hS_card] at hc1
    unfold sameBlockMult
    rw [dite_eq_left hpr]
    set cnt : Fin L.length → ℕ := fun C => if C = A then L[A.val] - (p' + r' + 4) else L[C.val]
    have hcnt_eq : ∀ C : Fin L.length,
        L[C.val] - (Finset.univ.filter (fun m : S => f m = C)).card = cnt C := by
      intro C; rw [hused C]; dsimp only [cnt]
      split_ifs with hCA
      · subst hCA; omega
      · simp
    rw [Finset.prod_congr rfl fun C _ => by rw [hcnt_eq C]] at hc1
    have hsum_cnt : (∑ C : Fin L.length, cnt C) = Fintype.card (Fin (n - 4 - (p' + r'))) := by
      rw [Fintype.card_fin]
      have hused_sum : (∑ C : Fin L.length, (Finset.univ.filter (fun m : S => f m = C)).card) = S.card := by
        have h := Finset.card_eq_sum_card_fiberwise (f := f) (s := (Finset.univ : Finset S))
          (t := (Finset.univ : Finset (Fin L.length))) (fun _ _ => Finset.mem_univ _)
        simpa [Fintype.card_coe] using h.symm
      have hadd : (∑ C : Fin L.length, cnt C) + S.card = n := by
        rw [← hused_sum, ← Finset.sum_add_distrib]
        have : ∀ C : Fin L.length, cnt C + (Finset.univ.filter (fun m : S => f m = C)).card = L[C.val] := by
          intro C; rw [← hcnt_eq C]; exact Nat.sub_add_cancel (hle C)
        rw [Finset.sum_congr rfl fun C _ => this C]
        simpa [Fintype.card_fin] using hsumL
      omega
    have hc2 := card_genColoring_mul_prod_fact (Fin (n - 4 - (p' + r'))) cnt hsum_cnt
    rw [Fintype.card_fin] at hc2
    have hsub_eq : n - (4 + (p' + r')) = n - 4 - (p' + r') := by omega
    rw [hsub_eq] at hc1
    have hprod_pos : 0 < ∏ C : Fin L.length, (cnt C).factorial :=
      Finset.prod_pos fun C _ => Nat.factorial_pos _
    exact Nat.eq_of_mul_eq_mul_right hprod_pos (hc1.trans hc2.symm)
  calc
    (∑ U ∈ prefX.powersetCard p', ∑ V ∈ midD.powersetCard r',
        (Surv.filter (fun c => (∀ m ∈ U, c.1 m = A) ∧ (∀ m ∈ V, c.1 m = A))).card)
        = ∑ U ∈ prefX.powersetCard p', ∑ _V ∈ midD.powersetCard r',
            sameBlockMult L hsum A (p' + r') := by
          refine Finset.sum_congr rfl fun U hU => Finset.sum_congr rfl fun V hV => hfiber U hU V hV
    _ = (x.choose p') * ((d.choose r') * sameBlockMult L hsum A (p' + r')) := by
          simp only [Finset.sum_const, Finset.card_powersetCard, hcardX, hcardD, smul_eq_mul]
    _ = sameBlockMult L hsum A (p' + r') * x.choose p' * d.choose r' := by ring

/-- Master contrast expansion (`eq:D1`, `eq:D2` combined with same-block contribution) for
`H_grid (evalRep (rhoPair n eps heps) (K_elem ℝ L hsum) u) x d` on `x + d + 4 ≤ n`. -/
theorem H_grid_K_elem_expansion {n : ℕ} {eps : ℝ} (heps : eps * eps = 1)
    (L : List ℕ) (hsum : L.sum = n) (u : PairVec n) (x d : ℕ) (hxd : x + d + 4 ≤ n) :
    let F : Fin n → Fin n → ℝ := fun a b => pairExt eps u a b
    H_grid (evalRep (rhoPair n eps heps) (K_elem ℝ L hsum) u) x d =
      (∑ A : Fin L.length, ∑ B : Fin L.length,
        if A ≠ B ∧ 2 ≤ L[A.val] ∧ 2 ≤ L[B.val] then
          ∑ p' ∈ Finset.range (L[A.val] - 1), ∑ q' ∈ Finset.range (L[B.val] - 1),
            fwdDiff2 p' q' (blockPairContrast L hsum F A B) 0 0 *
              (diffBlockMult L hsum A B p' q' : ℝ) *
              (x.choose p' : ℝ) * ((x + d - p').choose q' : ℝ)
        else 0) +
      (∑ A : Fin L.length,
        if 4 ≤ L[A.val] then
          ∑ p' ∈ Finset.range (L[A.val] - 3), ∑ r' ∈ Finset.range (L[A.val] - 3),
            if p' + r' ≤ L[A.val] - 4 then
              fwdDiff2 p' r' (fun p r => blockPairContrast L hsum F A A p (p + 2 + r)) 0 0 *
                (sameBlockMult L hsum A (p' + r') : ℝ) *
                (x.choose p' : ℝ) * (d.choose r' : ℝ)
            else 0
        else 0) := by
  intro F
  unfold H_grid
  rw [dite_eq_left hxd]
  let i0 : Fin n := ⟨x, by omega⟩
  let i1 : Fin n := ⟨x + 1, by omega⟩
  let j0 : Fin n := ⟨x + d + 2, by omega⟩
  let j1 : Fin n := ⟨x + d + 3, by omega⟩
  have h01 : i0 < i1 := by simp only [Fin.lt_def, i0, i1]; omega
  have h12 : i1 < j0 := by simp only [Fin.lt_def, i1, j0]; omega
  have h23 : j0 < j1 := by simp only [Fin.lt_def, j0, j1]; omega
  -- Step 1: express `<hGridVec, K_elem u>` as sum over `LabeledWord`.
  have hstep1 : pairDot (hGridVec n x d hxd) (evalRep (rhoPair n eps heps) (K_elem ℝ L hsum) u) =
      ∑ s : LabeledWord L hsum,
        (F (s.1⁻¹ i0) (s.1⁻¹ j1) + F (s.1⁻¹ i1) (s.1⁻¹ j0) -
         F (s.1⁻¹ i0) (s.1⁻¹ j0) - F (s.1⁻¹ i1) (s.1⁻¹ j1)) := by
    have hadj : ∀ v w : PairVec n,
        pairDot v (evalRep (rhoPair n eps heps) (K_elem ℝ L hsum) w) =
        pairDot (evalRep (rhoPair n eps heps) (K_elem_adj ℝ L hsum) v) w := by
      intro v w
      unfold K_elem K_elem_adj
      rw [evalRep_sum, evalRep_sum]
      simp only [LinearMap.sum_apply, evalRep_single, one_smul]
      have hsumL : ∀ (S : Finset (LabeledWord L hsum)) (g : LabeledWord L hsum → PairVec n),
          pairDot (∑ s ∈ S, g s) w = ∑ s ∈ S, pairDot (g s) w := by
        intro S g; induction S using Finset.induction_on with
        | empty => simp [pairDot]
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, pairDot_add_left, ih]
      have hsumR : ∀ (S : Finset (LabeledWord L hsum)) (g : LabeledWord L hsum → PairVec n),
          pairDot v (∑ s ∈ S, g s) = ∑ s ∈ S, pairDot v (g s) := by
        intro S g; induction S using Finset.induction_on with
        | empty => simp [pairDot]
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, pairDot_add_right, ih]
      rw [hsumL, hsumR]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [pairDot_rhoPair_adj, inv_inv]
    rw [hadj]
    unfold hGridVec
    rw [map_sub, map_sub, map_add, pairDot_sub_left, pairDot_sub_left, pairDot_add_left,
      pairDot_K_elem_adj_pairBasis, pairDot_K_elem_adj_pairBasis,
      pairDot_K_elem_adj_pairBasis, pairDot_K_elem_adj_pairBasis]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, F, i0, i1, j0, j1]
  rw [hstep1]
  -- Step 2: adjacent-swap cancellation at `(i0, i1)` and `(j0, j1)`.
  let summand : LabeledWord L hsum → ℝ := fun s =>
    F (s.1⁻¹ i0) (s.1⁻¹ j1) + F (s.1⁻¹ i1) (s.1⁻¹ j0) -
    F (s.1⁻¹ i0) (s.1⁻¹ j0) - F (s.1⁻¹ i1) (s.1⁻¹ j1)
  have hcancel1 : ∑ s : LabeledWord L hsum, summand s =
      ∑ s ∈ Finset.univ.filter (fun s : LabeledWord L hsum =>
          blockOf L hsum (s.1⁻¹ i0) = blockOf L hsum (s.1⁻¹ i1)), summand s := by
    refine sum_labeledWord_swap_cancel Finset.univ i0 i1 (rfl : i1.val = i0.val + 1) summand
      (fun _ _ _ => Finset.mem_univ _) ?_
    intro s _ hne
    have hswap : ∀ k : Fin n, (labeledWordSwapAdj s i0 i1 (rfl : i1.val = i0.val + 1) hne).1⁻¹ k =
        s.1⁻¹ (Equiv.swap i0 i1 k) := by
      intro k
      change (Equiv.swap i0 i1 * s.1)⁻¹ k = _
      rw [mul_inv_rev, Equiv.Perm.mul_apply, Equiv.swap_inv]
    have hi0j0 : i0 ≠ j0 := ne_of_lt (lt_trans h01 h12)
    have hi1j0 : i1 ≠ j0 := ne_of_lt h12
    have hi0j1 : i0 ≠ j1 := ne_of_lt (lt_trans h01 (lt_trans h12 h23))
    have hi1j1 : i1 ≠ j1 := ne_of_lt (lt_trans h12 h23)
    dsimp only [summand]
    rw [hswap i0, hswap i1, hswap j0, hswap j1,
      Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hi0j0.symm hi1j0.symm,
      Equiv.swap_apply_of_ne_of_ne hi0j1.symm hi1j1.symm]
    ring
  have hcancel2 :
      ∑ s ∈ Finset.univ.filter (fun s : LabeledWord L hsum =>
          blockOf L hsum (s.1⁻¹ i0) = blockOf L hsum (s.1⁻¹ i1)), summand s =
      ∑ s ∈ Finset.univ.filter (fun s : LabeledWord L hsum =>
          blockOf L hsum (s.1⁻¹ i0) = blockOf L hsum (s.1⁻¹ i1) ∧
          blockOf L hsum (s.1⁻¹ j0) = blockOf L hsum (s.1⁻¹ j1)), summand s := by
    have h := sum_labeledWord_swap_cancel
      (Finset.univ.filter (fun s : LabeledWord L hsum =>
          blockOf L hsum (s.1⁻¹ i0) = blockOf L hsum (s.1⁻¹ i1)))
      j0 j1 (rfl : j1.val = j0.val + 1) summand ?_ ?_
    · rw [h]; congr 1; ext s; simp
    · intro s hs hne
      have hswap : ∀ k : Fin n, (labeledWordSwapAdj s j0 j1 (rfl : j1.val = j0.val + 1) hne).1⁻¹ k =
          s.1⁻¹ (Equiv.swap j0 j1 k) := by
        intro k
        change (Equiv.swap j0 j1 * s.1)⁻¹ k = _
        rw [mul_inv_rev, Equiv.Perm.mul_apply, Equiv.swap_inv]
      have hi0j0 : i0 ≠ j0 := ne_of_lt (lt_trans h01 h12)
      have hi0j1 : i0 ≠ j1 := ne_of_lt (lt_trans h01 (lt_trans h12 h23))
      have hi1j0 : i1 ≠ j0 := ne_of_lt h12
      have hi1j1 : i1 ≠ j1 := ne_of_lt (lt_trans h12 h23)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hswap i0, hswap i1, Equiv.swap_apply_of_ne_of_ne hi0j0 hi0j1,
        Equiv.swap_apply_of_ne_of_ne hi1j0 hi1j1]
      exact (Finset.mem_filter.mp hs).2
    · intro s _ hne
      have hswap : ∀ k : Fin n, (labeledWordSwapAdj s j0 j1 (rfl : j1.val = j0.val + 1) hne).1⁻¹ k =
          s.1⁻¹ (Equiv.swap j0 j1 k) := by
        intro k
        change (Equiv.swap j0 j1 * s.1)⁻¹ k = _
        rw [mul_inv_rev, Equiv.Perm.mul_apply, Equiv.swap_inv]
      have hi0j0 : i0 ≠ j0 := ne_of_lt (lt_trans h01 h12)
      have hi0j1 : i0 ≠ j1 := ne_of_lt (lt_trans h01 (lt_trans h12 h23))
      have hi1j0 : i1 ≠ j0 := ne_of_lt h12
      have hi1j1 : i1 ≠ j1 := ne_of_lt (lt_trans h12 h23)
      dsimp only [summand]
      rw [hswap i0, hswap i1, hswap j0, hswap j1,
        Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hi0j0 hi0j1,
        Equiv.swap_apply_of_ne_of_ne hi1j0 hi1j1]
      ring
  rw [hcancel1, hcancel2]
  -- Step 3: transport surviving sum from `LabeledWord` to `BlockColoring L` and partition by `(A, B)`.
  have hcol_sum :
      ∑ s ∈ Finset.univ.filter (fun s : LabeledWord L hsum =>
          blockOf L hsum (s.1⁻¹ i0) = blockOf L hsum (s.1⁻¹ i1) ∧
          blockOf L hsum (s.1⁻¹ j0) = blockOf L hsum (s.1⁻¹ j1)), summand s =
      ∑ A : Fin L.length, ∑ B : Fin L.length,
        ∑ c ∈ (Finset.univ : Finset (BlockColoring L)).filter
            (fun c => c.1 i0 = A ∧ c.1 i1 = A ∧ c.1 j0 = B ∧ c.1 j1 = B),
          blockPairContrast L hsum F A B
            ((Finset.univ.filter (fun m : Fin n => m < i0 ∧ c.1 m = A)).card)
            ((Finset.univ.filter (fun m : Fin n => m < j0 ∧ c.1 m = B)).card) := by
    let e := labeledWordEquivColoring L hsum
    have hrew : ∀ s : LabeledWord L hsum,
        blockOf L hsum (s.1⁻¹ i0) = blockOf L hsum (s.1⁻¹ i1) →
        blockOf L hsum (s.1⁻¹ j0) = blockOf L hsum (s.1⁻¹ j1) →
        summand s = blockPairContrast L hsum F ((e s).1 i0) ((e s).1 j0)
          ((Finset.univ.filter (fun m : Fin n => m < i0 ∧ (e s).1 m = (e s).1 i0)).card)
          ((Finset.univ.filter (fun m : Fin n => m < j0 ∧ (e s).1 m = (e s).1 j0)).card) := by
      intro s hi hj
      rcases labeledWord_inv_eq_blockElem L hsum s i0 with ⟨hr_i0, h_i0⟩
      rcases labeledWord_inv_eq_blockElem L hsum s i1 with ⟨hr_i1, h_i1⟩
      rcases labeledWord_inv_eq_blockElem L hsum s j0 with ⟨hr_j0, h_j0⟩
      rcases labeledWord_inv_eq_blockElem L hsum s j1 with ⟨hr_j1, h_j1⟩
      have he_i01 : (e s).1 i1 = (e s).1 i0 := by
        simp only [e, labeledWordEquivColoring_apply]; exact hi.symm
      have he_j01 : (e s).1 j1 = (e s).1 j0 := by
        simp only [e, labeledWordEquivColoring_apply]; exact hj.symm
      have hcard_i1 : (Finset.univ.filter (fun m : Fin n => m < i1 ∧ (e s).1 m = (e s).1 i1)).card =
          (Finset.univ.filter (fun m : Fin n => m < i0 ∧ (e s).1 m = (e s).1 i0)).card + 1 := by
        have heq : Finset.univ.filter (fun m : Fin n => m < i1 ∧ (e s).1 m = (e s).1 i1) =
            insert i0 (Finset.univ.filter (fun m : Fin n => m < i0 ∧ (e s).1 m = (e s).1 i0)) := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, he_i01]
          constructor
          · rintro ⟨hlt, hcm⟩
            have hval : m.val < x + 1 := hlt
            rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hval) with hm | hm
            · left; exact Fin.ext hm
            · right; exact ⟨hm, hcm⟩
          · rintro (rfl | ⟨hlt, hcm⟩)
            · exact ⟨h01, rfl⟩
            · exact ⟨lt_trans hlt h01, hcm⟩
        rw [heq, Finset.card_insert_of_notMem (by simp)]
      have hcard_j1 : (Finset.univ.filter (fun m : Fin n => m < j1 ∧ (e s).1 m = (e s).1 j1)).card =
          (Finset.univ.filter (fun m : Fin n => m < j0 ∧ (e s).1 m = (e s).1 j0)).card + 1 := by
        have heq : Finset.univ.filter (fun m : Fin n => m < j1 ∧ (e s).1 m = (e s).1 j1) =
            insert j0 (Finset.univ.filter (fun m : Fin n => m < j0 ∧ (e s).1 m = (e s).1 j0)) := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, he_j01]
          constructor
          · rintro ⟨hlt, hcm⟩
            have hval : m.val < x + d + 3 := hlt
            rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hval) with hm | hm
            · left; exact Fin.ext hm
            · right; exact ⟨hm, hcm⟩
          · rintro (rfl | ⟨hlt, hcm⟩)
            · exact ⟨h23, rfl⟩
            · exact ⟨lt_trans hlt h23, hcm⟩
        rw [heq, Finset.card_insert_of_notMem (by simp)]
      have hp1 : (Finset.univ.filter (fun m : Fin n => m < i0 ∧ (e s).1 m = (e s).1 i0)).card + 1 <
          L[((e s).1 i0).val] := by
        have hLeq : L[((e s).1 i1).val] = L[((e s).1 i0).val] :=
          congrArg (fun b : Fin L.length => L[b.val]) he_i01
        rw [← hcard_i1, ← hLeq]; exact hr_i1
      have hq1 : (Finset.univ.filter (fun m : Fin n => m < j0 ∧ (e s).1 m = (e s).1 j0)).card + 1 <
          L[((e s).1 j0).val] := by
        have hLeq : L[((e s).1 j1).val] = L[((e s).1 j0).val] :=
          congrArg (fun b : Fin L.length => L[b.val]) he_j01
        rw [← hcard_j1, ← hLeq]; exact hr_j1
      unfold blockPairContrast
      rw [dite_eq_left hp1, dite_eq_left hq1]
      dsimp only [summand]
      have h_i1' : s.1⁻¹ i1 = blockElem L hsum ((e s).1 i0)
          ((Finset.univ.filter (fun m : Fin n => m < i0 ∧ (e s).1 m = (e s).1 i0)).card + 1) hp1 := by
        rw [h_i1]
        have hcongr : ∀ (b₁ b₂ : Fin L.length) (r₁ r₂ : ℕ) (h₁ : r₁ < L[b₁.val]) (h₂ : r₂ < L[b₂.val]),
            b₁ = b₂ → r₁ = r₂ → blockElem L hsum b₁ r₁ h₁ = blockElem L hsum b₂ r₂ h₂ := by
          rintro b _ r _ _ _ rfl rfl; rfl
        exact hcongr _ _ _ _ _ _ he_i01 hcard_i1
      have h_j1' : s.1⁻¹ j1 = blockElem L hsum ((e s).1 j0)
          ((Finset.univ.filter (fun m : Fin n => m < j0 ∧ (e s).1 m = (e s).1 j0)).card + 1) hq1 := by
        rw [h_j1]
        have hcongr : ∀ (b₁ b₂ : Fin L.length) (r₁ r₂ : ℕ) (h₁ : r₁ < L[b₁.val]) (h₂ : r₂ < L[b₂.val]),
            b₁ = b₂ → r₁ = r₂ → blockElem L hsum b₁ r₁ h₁ = blockElem L hsum b₂ r₂ h₂ := by
          rintro b _ r _ _ _ rfl rfl; rfl
        exact hcongr _ _ _ _ _ _ he_j01 hcard_j1
      rw [h_i0, h_i1', h_j0, h_j1']
    -- Push sum through `e` and group by `(c i0, c j0)`.
    have hbij :
        ∑ s ∈ Finset.univ.filter (fun s : LabeledWord L hsum =>
            blockOf L hsum (s.1⁻¹ i0) = blockOf L hsum (s.1⁻¹ i1) ∧
            blockOf L hsum (s.1⁻¹ j0) = blockOf L hsum (s.1⁻¹ j1)), summand s =
        ∑ c ∈ Finset.univ.filter (fun c : BlockColoring L =>
            c.1 i0 = c.1 i1 ∧ c.1 j0 = c.1 j1),
          blockPairContrast L hsum F (c.1 i0) (c.1 j0)
            ((Finset.univ.filter (fun m : Fin n => m < i0 ∧ c.1 m = c.1 i0)).card)
            ((Finset.univ.filter (fun m : Fin n => m < j0 ∧ c.1 m = c.1 j0)).card) := by
      refine Finset.sum_bij (fun s _ => e s) ?_ ?_ ?_ ?_
      · intro s hs
        have h := (Finset.mem_filter.mp hs).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simp only [e, labeledWordEquivColoring_apply]; exact h.1,
          by simp only [e, labeledWordEquivColoring_apply]; exact h.2⟩
      · intro s₁ _ s₂ _ h; exact e.injective h
      · intro c hc
        have h := (Finset.mem_filter.mp hc).2
        refine ⟨e.symm c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, e.apply_symm_apply c⟩
        · have h1 := labeledWordEquivColoring_apply L hsum (e.symm c) i0
          have h2 := labeledWordEquivColoring_apply L hsum (e.symm c) i1
          rw [e.apply_symm_apply] at h1 h2; rw [← h1, ← h2]; exact h.1
        · have h1 := labeledWordEquivColoring_apply L hsum (e.symm c) j0
          have h2 := labeledWordEquivColoring_apply L hsum (e.symm c) j1
          rw [e.apply_symm_apply] at h1 h2; rw [← h1, ← h2]; exact h.2
      · intro s hs
        have h := (Finset.mem_filter.mp hs).2
        exact hrew s h.1 h.2
    rw [hbij]
    -- Partition by `(A, B) = (c i0, c j0)`.
    rw [← Finset.sum_product']
    have hpart : ∀ c ∈ Finset.univ.filter (fun c : BlockColoring L => c.1 i0 = c.1 i1 ∧ c.1 j0 = c.1 j1),
        (c.1 i0, c.1 j0) ∈ (Finset.univ : Finset (Fin L.length × Fin L.length)) := fun _ _ => Finset.mem_univ _
    rw [← Finset.sum_fiberwise_of_maps_to hpart]
    refine Finset.sum_congr rfl fun AB _ => ?_
    rcases AB with ⟨A, B⟩
    have hfilt : (Finset.univ.filter (fun c : BlockColoring L => c.1 i0 = c.1 i1 ∧ c.1 j0 = c.1 j1)).filter
        (fun c => (c.1 i0, c.1 j0) = (A, B)) =
        Finset.univ.filter (fun c : BlockColoring L =>
          c.1 i0 = A ∧ c.1 i1 = A ∧ c.1 j0 = B ∧ c.1 j1 = B) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨h3, h1.symm.trans h3, h4, h2.symm.trans h4⟩
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1.trans h2.symm, h3.trans h4.symm⟩, h1, h3⟩
    rw [hfilt]
    refine Finset.sum_congr rfl fun c hc => ?_
    have h := (Finset.mem_filter.mp hc).2
    rw [h.1, h.2.2.1]
  rw [hcol_sum]
  -- Step 4: split `(A, B)` into `A ≠ B` and `A = B`.
  have hsplit_diag :
      (∑ A : Fin L.length, ∑ B : Fin L.length,
        ∑ c ∈ (Finset.univ : Finset (BlockColoring L)).filter
            (fun c => c.1 i0 = A ∧ c.1 i1 = A ∧ c.1 j0 = B ∧ c.1 j1 = B),
          blockPairContrast L hsum F A B
            ((Finset.univ.filter (fun m : Fin n => m < i0 ∧ c.1 m = A)).card)
            ((Finset.univ.filter (fun m : Fin n => m < j0 ∧ c.1 m = B)).card)) =
      (∑ A : Fin L.length, ∑ B : Fin L.length,
        if A ≠ B then
          ∑ c ∈ (Finset.univ : Finset (BlockColoring L)).filter
              (fun c => c.1 i0 = A ∧ c.1 i1 = A ∧ c.1 j0 = B ∧ c.1 j1 = B),
            blockPairContrast L hsum F A B
              ((Finset.univ.filter (fun m : Fin n => m < i0 ∧ c.1 m = A)).card)
              ((Finset.univ.filter (fun m : Fin n => m < j0 ∧ c.1 m = B)).card)
        else 0) +
      (∑ A : Fin L.length,
        ∑ c ∈ (Finset.univ : Finset (BlockColoring L)).filter
            (fun c => c.1 i0 = A ∧ c.1 i1 = A ∧ c.1 j0 = A ∧ c.1 j1 = A),
          blockPairContrast L hsum F A A
            ((Finset.univ.filter (fun m : Fin n => m < i0 ∧ c.1 m = A)).card)
            ((Finset.univ.filter (fun m : Fin n => m < j0 ∧ c.1 m = A)).card)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    have h1 := Finset.add_sum_erase Finset.univ
      (fun B : Fin L.length =>
        ∑ c ∈ (Finset.univ : Finset (BlockColoring L)).filter
            (fun c => c.1 i0 = A ∧ c.1 i1 = A ∧ c.1 j0 = B ∧ c.1 j1 = B),
          blockPairContrast L hsum F A B
            ((Finset.univ.filter (fun m : Fin n => m < i0 ∧ c.1 m = A)).card)
            ((Finset.univ.filter (fun m : Fin n => m < j0 ∧ c.1 m = B)).card))
      (Finset.mem_univ A)
    have h2 : ∑ B : Fin L.length,
        (if A ≠ B then
          ∑ c ∈ (Finset.univ : Finset (BlockColoring L)).filter
              (fun c => c.1 i0 = A ∧ c.1 i1 = A ∧ c.1 j0 = B ∧ c.1 j1 = B),
            blockPairContrast L hsum F A B
              ((Finset.univ.filter (fun m : Fin n => m < i0 ∧ c.1 m = A)).card)
              ((Finset.univ.filter (fun m : Fin n => m < j0 ∧ c.1 m = B)).card)
        else 0) =
        ∑ B ∈ Finset.univ.erase A,
          ∑ c ∈ (Finset.univ : Finset (BlockColoring L)).filter
              (fun c => c.1 i0 = A ∧ c.1 i1 = A ∧ c.1 j0 = B ∧ c.1 j1 = B),
            blockPairContrast L hsum F A B
              ((Finset.univ.filter (fun m : Fin n => m < i0 ∧ c.1 m = A)).card)
              ((Finset.univ.filter (fun m : Fin n => m < j0 ∧ c.1 m = B)).card) := by
      rw [← Finset.sum_filter]
      congr 1; ext B; simp [ne_comm]
    linarith
  rw [hsplit_diag]
  congr 1
  · -- Off-diagonal `A ≠ B`: expand via `newton_expansion_2d` + `sum_diff_block_choose`.
    refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
    by_cases hAB : A ≠ B
    · by_cases hsz : 2 ≤ L[A.val] ∧ 2 ≤ L[B.val]
      · rw [ite_eq_left hAB, ite_eq_left ⟨hAB, hsz.1, hsz.2⟩]
        have hstep : ∀ c ∈ (Finset.univ : Finset (BlockColoring L)).filter
            (fun c => c.1 i0 = A ∧ c.1 i1 = A ∧ c.1 j0 = B ∧ c.1 j1 = B),
            blockPairContrast L hsum F A B
              ((Finset.univ.filter (fun m : Fin n => m < i0 ∧ c.1 m = A)).card)
              ((Finset.univ.filter (fun m : Fin n => m < j0 ∧ c.1 m = B)).card) =
            ∑ p' ∈ Finset.range (L[A.val] - 1), ∑ q' ∈ Finset.range (L[B.val] - 1),
              fwdDiff2 p' q' (blockPairContrast L hsum F A B) 0 0 *
                (((Finset.univ.filter (fun m : Fin n => m < i0 ∧ c.1 m = A)).card).choose p' : ℝ) *
                (((Finset.univ.filter (fun m : Fin n => m < j0 ∧ c.1 m = B)).card).choose q' : ℝ) := by
          intro c hc
          have hcs := (Finset.mem_filter.mp hc).2
          have hP_le : (Finset.univ.filter (fun m : Fin n => m < i0 ∧ c.1 m = A)).card ≤ L[A.val] - 2 := by
            have hss : (Finset.univ.filter (fun m : Fin n => m < i0 ∧ c.1 m = A)) ∪ {i0, i1} ⊆
                Finset.univ.filter (fun m : Fin n => c.1 m = A) := by
              intro m hm
              rcases Finset.mem_union.mp hm with h1 | h2
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h1).2.2⟩
              · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
                rcases h2 with rfl | rfl
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcs.1⟩
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcs.2.1⟩
            have hdisj : Disjoint (Finset.univ.filter (fun m : Fin n => m < i0 ∧ c.1 m = A)) {i0, i1} := by
              rw [Finset.disjoint_right]
              intro m hm hm1
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              have hlt := (Finset.mem_filter.mp hm1).2.1
              rcases hm with rfl | rfl
              · exact lt_irrefl _ hlt
              · exact lt_asymm h01 hlt
            have hcard := Finset.card_le_card hss
            rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair (ne_of_lt h01), c.2 A] at hcard
            dsimp only at hcard
            omega
          have hQ_le : (Finset.univ.filter (fun m : Fin n => m < j0 ∧ c.1 m = B)).card ≤ L[B.val] - 2 := by
            have hss : (Finset.univ.filter (fun m : Fin n => m < j0 ∧ c.1 m = B)) ∪ {j0, j1} ⊆
                Finset.univ.filter (fun m : Fin n => c.1 m = B) := by
              intro m hm
              rcases Finset.mem_union.mp hm with h1 | h2
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h1).2.2⟩
              · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
                rcases h2 with rfl | rfl
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcs.2.2.1⟩
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcs.2.2.2⟩
            have hdisj : Disjoint (Finset.univ.filter (fun m : Fin n => m < j0 ∧ c.1 m = B)) {j0, j1} := by
              rw [Finset.disjoint_right]
              intro m hm hm1
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              have hlt := (Finset.mem_filter.mp hm1).2.1
              rcases hm with rfl | rfl
              · exact lt_irrefl _ hlt
              · exact lt_asymm h23 hlt
            have hcard := Finset.card_le_card hss
            rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair (ne_of_lt h23), c.2 B] at hcard
            dsimp only at hcard
            omega
          have hne := newton_expansion_2d (blockPairContrast L hsum F A B) hP_le hQ_le
          have hrA : L[A.val] - 2 + 1 = L[A.val] - 1 := by omega
          have hrB : L[B.val] - 2 + 1 = L[B.val] - 1 := by omega
          rwa [hrA, hrB] at hne
        rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
        refine Finset.sum_congr rfl fun p' hp' => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q' hq' => ?_
        have hp'le : p' + 2 ≤ L[A.val] := by have := Finset.mem_range.mp hp'; omega
        have hq'le : q' + 2 ≤ L[B.val] := by have := Finset.mem_range.mp hq'; omega
        have hpull :
            ∑ c ∈ (Finset.univ : Finset (BlockColoring L)).filter
                (fun c => c.1 i0 = A ∧ c.1 i1 = A ∧ c.1 j0 = B ∧ c.1 j1 = B),
              fwdDiff2 p' q' (blockPairContrast L hsum F A B) 0 0 *
                (((Finset.univ.filter (fun m : Fin n => m < i0 ∧ c.1 m = A)).card).choose p' : ℝ) *
                (((Finset.univ.filter (fun m : Fin n => m < j0 ∧ c.1 m = B)).card).choose q' : ℝ) =
            fwdDiff2 p' q' (blockPairContrast L hsum F A B) 0 0 *
              ∑ c ∈ (Finset.univ : Finset (BlockColoring L)).filter
                  (fun c => c.1 i0 = A ∧ c.1 i1 = A ∧ c.1 j0 = B ∧ c.1 j1 = B),
                (((Finset.univ.filter (fun m : Fin n => m < i0 ∧ c.1 m = A)).card).choose p' : ℝ) *
                (((Finset.univ.filter (fun m : Fin n => m < j0 ∧ c.1 m = B)).card).choose q' : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => by ring
        rw [hpull, sum_diff_block_choose hxd L hsum A B hAB p' q' hp'le hq'le]
        ring
      · rw [ite_eq_left hAB, ite_eq_right (fun h => hsz ⟨h.2.1, h.2.2⟩)]
        -- No coloring exists when `L[A] < 2` or `L[B] < 2`
        refine Finset.sum_eq_zero fun c hc => ?_
        have hcs := (Finset.mem_filter.mp hc).2
        exfalso
        have hA2 : 2 ≤ L[A.val] := by
          have hsub : ({i0, i1} : Finset (Fin n)) ⊆ Finset.univ.filter (fun m => c.1 m = A) := by
            intro m hm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcs.1⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcs.2.1⟩
          have := Finset.card_le_card hsub
          rw [Finset.card_pair (ne_of_lt h01), c.2 A] at this
          exact this
        have hB2 : 2 ≤ L[B.val] := by
          have hsub : ({j0, j1} : Finset (Fin n)) ⊆ Finset.univ.filter (fun m => c.1 m = B) := by
            intro m hm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcs.2.2.1⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcs.2.2.2⟩
          have := Finset.card_le_card hsub
          rw [Finset.card_pair (ne_of_lt h23), c.2 B] at this
          exact this
        exact hsz ⟨hA2, hB2⟩
    · rw [ite_eq_right hAB, ite_eq_right (fun h => hAB h.1)]
  · -- Diagonal `A = B`: expand via `newton_expansion_2d` on `(P, R)` + `sum_same_block_choose`.
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases hA4 : 4 ≤ L[A.val]
    · rw [ite_eq_left hA4]
      have hstep : ∀ c ∈ (Finset.univ : Finset (BlockColoring L)).filter
          (fun c => c.1 i0 = A ∧ c.1 i1 = A ∧ c.1 j0 = A ∧ c.1 j1 = A),
          blockPairContrast L hsum F A A
            ((Finset.univ.filter (fun m : Fin n => m < i0 ∧ c.1 m = A)).card)
            ((Finset.univ.filter (fun m : Fin n => m < j0 ∧ c.1 m = A)).card) =
          ∑ p' ∈ Finset.range (L[A.val] - 3), ∑ r' ∈ Finset.range (L[A.val] - 3),
            if p' + r' ≤ L[A.val] - 4 then
              fwdDiff2 p' r' (fun p r => blockPairContrast L hsum F A A p (p + 2 + r)) 0 0 *
                (((Finset.univ.filter (fun m : Fin n => m < i0 ∧ c.1 m = A)).card).choose p' : ℝ) *
                (((Finset.univ.filter (fun m : Fin n => i1 < m ∧ m < j0 ∧ c.1 m = A)).card).choose r' : ℝ)
            else 0 := by
        intro c hc
        have hcs := (Finset.mem_filter.mp hc).2
        let SA_P := Finset.univ.filter (fun m : Fin n => m < i0 ∧ c.1 m = A)
        let SA_R := Finset.univ.filter (fun m : Fin n => i1 < m ∧ m < j0 ∧ c.1 m = A)
        have hQ_eq : (Finset.univ.filter (fun m : Fin n => m < j0 ∧ c.1 m = A)).card =
            SA_P.card + 2 + SA_R.card := by
          have hunion : Finset.univ.filter (fun m : Fin n => m < j0 ∧ c.1 m = A) =
              (SA_P ∪ {i0, i1}) ∪ SA_R := by
            ext m
            simp only [SA_P, SA_R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hlt, hcm⟩
              by_cases h1 : m < i0
              · left; left; exact ⟨h1, hcm⟩
              · by_cases h2 : m = i0
                · left; right; left; exact h2
                · by_cases h3 : m = i1
                  · left; right; right; exact h3
                  · right
                    have hval : i1 < m := by
                      have hm1 : x ≤ m.val := not_lt.mp h1
                      have hm2 : m.val ≠ x := fun hv => h2 (Fin.ext hv)
                      have hm3 : m.val ≠ x + 1 := fun hv => h3 (Fin.ext hv)
                      simp only [Fin.lt_def, i1]; omega
                    exact ⟨hval, hlt, hcm⟩
            · rintro ((⟨h1, hcm⟩ | (rfl | rfl)) | ⟨_, h2, hcm⟩)
              · exact ⟨lt_trans h1 (lt_trans h01 h12), hcm⟩
              · exact ⟨lt_trans h01 h12, hcs.1⟩
              · exact ⟨h12, hcs.2.1⟩
              · exact ⟨h2, hcm⟩
          have hd1 : Disjoint SA_P {i0, i1} := by
            rw [Finset.disjoint_right]
            intro m hm hm1
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            have hlt := (Finset.mem_filter.mp hm1).2.1
            rcases hm with rfl | rfl
            · exact lt_irrefl _ hlt
            · exact lt_asymm h01 hlt
          have hd2 : Disjoint (SA_P ∪ {i0, i1}) SA_R := by
            rw [Finset.disjoint_left]
            intro m hm1 hm2
            have hgt := (Finset.mem_filter.mp hm2).2.1
            rcases Finset.mem_union.mp hm1 with hP | h01m
            · exact lt_asymm (lt_trans (Finset.mem_filter.mp hP).2.1 h01) hgt
            · simp only [Finset.mem_insert, Finset.mem_singleton] at h01m
              rcases h01m with rfl | rfl
              · exact lt_asymm h01 hgt
              · exact lt_irrefl _ hgt
          rw [hunion, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
            Finset.card_pair (ne_of_lt h01)]
        have hPR_le : SA_P.card + SA_R.card ≤ L[A.val] - 4 := by
          have hss : (SA_P ∪ SA_R) ∪ {i0, i1, j0, j1} ⊆ Finset.univ.filter (fun m => c.1 m = A) := by
            intro m hm
            rcases Finset.mem_union.mp hm with h1 | h2
            · rcases Finset.mem_union.mp h1 with hP | hR
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hP).2.2⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hR).2.2.2⟩
            · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
              rcases h2 with rfl | rfl | rfl | rfl
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcs.1⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcs.2.1⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcs.2.2.1⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcs.2.2.2⟩
          have hdPR : Disjoint SA_P SA_R := by
            rw [Finset.disjoint_left]
            intro m hP hR
            exact lt_asymm (lt_trans (Finset.mem_filter.mp hP).2.1 h01) (Finset.mem_filter.mp hR).2.1
          have hdM : Disjoint (SA_P ∪ SA_R) {i0, i1, j0, j1} := by
            rw [Finset.disjoint_right]
            intro m hm hmPR
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases Finset.mem_union.mp hmPR with hP | hR
            · have h := (Finset.mem_filter.mp hP).2.1
              rcases hm with rfl | rfl | rfl | rfl <;> (simp only [Fin.lt_def, i0, i1, j0, j1] at h; omega)
            · have h := (Finset.mem_filter.mp hR).2
              rcases hm with rfl | rfl | rfl | rfl <;> (simp only [Fin.lt_def, i0, i1, j0, j1] at h; omega)
          have hM4 : ({i0, i1, j0, j1} : Finset (Fin n)).card = 4 := by
            have hi01 : i0 ≠ i1 := ne_of_lt h01
            have hi0j0 : i0 ≠ j0 := ne_of_lt (lt_trans h01 h12)
            have hi0j1 : i0 ≠ j1 := ne_of_lt (lt_trans h01 (lt_trans h12 h23))
            have hi1j0 : i1 ≠ j0 := ne_of_lt h12
            have hi1j1 : i1 ≠ j1 := ne_of_lt (lt_trans h12 h23)
            have hj01 : j0 ≠ j1 := ne_of_lt h23
            simp [hi01, hi0j0, hi0j1, hi1j0, hi1j1, hj01]
          have hcard := Finset.card_le_card hss
          rw [Finset.card_union_of_disjoint hdM, Finset.card_union_of_disjoint hdPR, hM4, c.2 A] at hcard
          dsimp only at hcard
          omega
        rw [hQ_eq]
        have hne := newton_expansion_2d (fun p r => blockPairContrast L hsum F A A p (p + 2 + r))
          (P := SA_P.card) (Q := SA_R.card) (A := L[A.val] - 4) (B := L[A.val] - 4)
          (by omega) (by omega)
        have hrg : L[A.val] - 4 + 1 = L[A.val] - 3 := by omega
        rw [hrg] at hne
        rw [hne]
        refine Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun r' _ => ?_
        by_cases hsum_le : p' + r' ≤ L[A.val] - 4
        · rw [ite_eq_left hsum_le]
        · rw [ite_eq_right hsum_le]
          -- If `p' + r' > L[A] - 4 ≥ SA_P.card + SA_R.card`, either `p' > SA_P.card` or `r' > SA_R.card`.
          have hor : SA_P.card < p' ∨ SA_R.card < r' := by omega
          rcases hor with hlt | hlt
          · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero, zero_mul]
          · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]
      rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r' _ => ?_
      by_cases hsum_le : p' + r' ≤ L[A.val] - 4
      · simp only [ite_eq_left hsum_le]
        have hpull :
            ∑ c ∈ (Finset.univ : Finset (BlockColoring L)).filter
                (fun c => c.1 i0 = A ∧ c.1 i1 = A ∧ c.1 j0 = A ∧ c.1 j1 = A),
              fwdDiff2 p' r' (fun p r => blockPairContrast L hsum F A A p (p + 2 + r)) 0 0 *
                (((Finset.univ.filter (fun m : Fin n => m < i0 ∧ c.1 m = A)).card).choose p' : ℝ) *
                (((Finset.univ.filter (fun m : Fin n => i1 < m ∧ m < j0 ∧ c.1 m = A)).card).choose r' : ℝ) =
            fwdDiff2 p' r' (fun p r => blockPairContrast L hsum F A A p (p + 2 + r)) 0 0 *
              ∑ c ∈ (Finset.univ : Finset (BlockColoring L)).filter
                  (fun c => c.1 i0 = A ∧ c.1 i1 = A ∧ c.1 j0 = A ∧ c.1 j1 = A),
                (((Finset.univ.filter (fun m : Fin n => m < i0 ∧ c.1 m = A)).card).choose p' : ℝ) *
                (((Finset.univ.filter (fun m : Fin n => i1 < m ∧ m < j0 ∧ c.1 m = A)).card).choose r' : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        rw [hpull, sum_same_block_choose hxd L hsum A p' r' (by omega)]
        ring
      · simp [hsum_le]
    · rw [ite_eq_right hA4]
      refine Finset.sum_eq_zero fun c hc => ?_
      have hcs := (Finset.mem_filter.mp hc).2
      exfalso
      have hsub : ({i0, i1, j0, j1} : Finset (Fin n)) ⊆ Finset.univ.filter (fun m => c.1 m = A) := by
        intro m hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcs.1⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcs.2.1⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcs.2.2.1⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcs.2.2.2⟩
      have hM4 : ({i0, i1, j0, j1} : Finset (Fin n)).card = 4 := by
        have hi01 : i0 ≠ i1 := ne_of_lt h01
        have hi0j0 : i0 ≠ j0 := ne_of_lt (lt_trans h01 h12)
        have hi0j1 : i0 ≠ j1 := ne_of_lt (lt_trans h01 (lt_trans h12 h23))
        have hi1j0 : i1 ≠ j0 := ne_of_lt h12
        have hi1j1 : i1 ≠ j1 := ne_of_lt (lt_trans h12 h23)
        have hj01 : j0 ≠ j1 := ne_of_lt h23
        simp [hi01, hi0j0, hi0j1, hi1j0, hi1j1, hj01]
      have hcard := Finset.card_le_card hsub
      rw [hM4, c.2 A] at hcard
      exact hA4 hcard

/-! ## Section 5: Forward-Difference Extraction and Degree Bounds on `range (K_op eta)` -/

/-- Exact extraction of `fwdDiff2 p q (H_grid (K_op eta u)) 0 0` whenever `p + q + 4 ≤ n`. -/
theorem fwdDiff2_H_grid_K_op {n : ℕ} {eps : ℝ} (heps : eps * eps = 1)
    (eta : Nat.Partition n) (u : PairVec n) (p q : ℕ) (hpq : p + q + 4 ≤ n) :
    let L := sortedParts eta
    let hsum := sortedParts_sum eta
    let F : Fin n → Fin n → ℝ := fun a b => pairExt eps u a b
    fwdDiff2 p q (H_grid (K_op n eps heps eta u)) 0 0 =
      (∑ A : Fin L.length, ∑ B : Fin L.length,
        if A ≠ B ∧ 2 ≤ L[A.val] ∧ 2 ≤ L[B.val] then
          ∑ p' ∈ Finset.range (L[A.val] - 1), ∑ q' ∈ Finset.range (L[B.val] - 1),
            if p + q = p' + q' ∧ q ≤ q' then
              fwdDiff2 p' q' (blockPairContrast L hsum F A B) 0 0 *
                (diffBlockMult L hsum A B p' q' : ℝ) * (p.choose p' : ℝ)
            else 0
        else 0) +
      (∑ A : Fin L.length,
        if 4 ≤ L[A.val] ∧ p + q + 4 ≤ L[A.val] then
          fwdDiff2 p q (fun a r => blockPairContrast L hsum F A A a (a + 2 + r)) 0 0 *
            (sameBlockMult L hsum A (p + q) : ℝ)
        else 0) := by
  intro L hsum F
  -- Define the exact polynomial expression `G x d` matching `H_grid (K_op eta u) x d` on `x + d + 4 ≤ n`.
  let G : ℕ → ℕ → ℝ := fun x d =>
    (∑ A : Fin L.length, ∑ B : Fin L.length,
      if A ≠ B ∧ 2 ≤ L[A.val] ∧ 2 ≤ L[B.val] then
        ∑ p' ∈ Finset.range (L[A.val] - 1), ∑ q' ∈ Finset.range (L[B.val] - 1),
          (fwdDiff2 p' q' (blockPairContrast L hsum F A B) 0 0 *
            (diffBlockMult L hsum A B p' q' : ℝ)) *
          ((x.choose p' : ℝ) * ((x + d - p').choose q' : ℝ))
      else 0) +
    (∑ A : Fin L.length,
      if 4 ≤ L[A.val] then
        ∑ p' ∈ Finset.range (L[A.val] - 3), ∑ r' ∈ Finset.range (L[A.val] - 3),
          if p' + r' ≤ L[A.val] - 4 then
            (fwdDiff2 p' r' (fun a r => blockPairContrast L hsum F A A a (a + 2 + r)) 0 0 *
              (sameBlockMult L hsum A (p' + r') : ℝ)) *
            ((x.choose p' : ℝ) * (d.choose r' : ℝ))
          else 0
      else 0)
  have hcongr : fwdDiff2 p q (H_grid (K_op n eps heps eta u)) 0 0 = fwdDiff2 p q G 0 0 := by
    refine fwdDiff2_congr fun x d _ hx _ hd => ?_
    have hxd : x + d + 4 ≤ n := by omega
    rw [K_op, H_grid_K_elem_expansion heps L hsum u x d hxd]
    dsimp only [G, F]
    congr 1
    · refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
      split_ifs
      · refine Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun q' _ => by ring
      · rfl
    · refine Finset.sum_congr rfl fun A _ => ?_
      split_ifs
      · refine Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun r' _ => ?_
        split_ifs
        · ring
        · rfl
      · rfl
  rw [hcongr]
  dsimp only [G]
  rw [fwdDiff2_add]
  congr 1
  · rw [fwdDiff2_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [fwdDiff2_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    by_cases hcond : A ≠ B ∧ 2 ≤ L[A.val] ∧ 2 ≤ L[B.val]
    · simp only [ite_eq_left hcond]
      rw [fwdDiff2_sum]
      refine Finset.sum_congr rfl fun p' _ => ?_
      rw [fwdDiff2_sum]
      refine Finset.sum_congr rfl fun q' _ => ?_
      rw [fwdDiff2_const_mul, fwdDiff2_shifted_choose_zero]
      split_ifs <;> ring
    · simp only [ite_eq_right hcond]
      simp [fwdDiff2, fwdDiff_iter_zero]
  · rw [fwdDiff2_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases hA4 : 4 ≤ L[A.val]
    · simp only [ite_eq_left hA4]
      rw [fwdDiff2_sum]
      have hinner :
          ∑ p' ∈ Finset.range (L[A.val] - 3),
            fwdDiff2 p q (fun a b => ∑ r' ∈ Finset.range (L[A.val] - 3),
              if p' + r' ≤ L[A.val] - 4 then
                fwdDiff2 p' r' (fun a r => blockPairContrast L hsum F A A a (a + 2 + r)) 0 0 *
                  (sameBlockMult L hsum A (p' + r') : ℝ) * ((a.choose p' : ℝ) * (b.choose r' : ℝ))
              else 0) 0 0 =
          ∑ p' ∈ Finset.range (L[A.val] - 3), ∑ r' ∈ Finset.range (L[A.val] - 3),
            if p' + r' ≤ L[A.val] - 4 ∧ p = p' ∧ q = r' then
              fwdDiff2 p' r' (fun a r => blockPairContrast L hsum F A A a (a + 2 + r)) 0 0 *
                (sameBlockMult L hsum A (p' + r') : ℝ)
            else 0 := by
        refine Finset.sum_congr rfl fun p' _ => ?_
        rw [fwdDiff2_sum]
        refine Finset.sum_congr rfl fun r' _ => ?_
        by_cases hle : p' + r' ≤ L[A.val] - 4
        · simp only [ite_eq_left hle]
          rw [fwdDiff2_const_mul, fwdDiff2_prod_choose_zero]
          by_cases heq : p = p' ∧ q = r'
          · rw [ite_eq_left heq, ite_eq_left ⟨hle, heq⟩]; ring
          · rw [ite_eq_right heq, ite_eq_right (fun h => heq h.2)]; ring
        · simp only [ite_eq_right hle]
          rw [ite_eq_right (fun h => hle h.1)]
          simp [fwdDiff2, fwdDiff_iter_zero]
      rw [hinner]
      by_cases hpqA : p + q + 4 ≤ L[A.val]
      · rw [ite_eq_left ⟨hA4, hpqA⟩]
        rw [Finset.sum_eq_single p]
        · rw [Finset.sum_eq_single q]
          · rw [ite_eq_left ⟨by omega, rfl, rfl⟩]
          · intro r' _ hrq; rw [ite_eq_right (fun h => hrq h.2.2.symm)]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        · intro p' _ hpp
          refine Finset.sum_eq_zero fun r' _ => ?_
          rw [ite_eq_right (fun h => hpp h.2.1.symm)]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · rw [ite_eq_right (fun h => hpqA h.2)]
        refine Finset.sum_eq_zero fun p' _ => Finset.sum_eq_zero fun r' _ => ?_
        rw [ite_eq_right]
        rintro ⟨h1, rfl, rfl⟩
        exact hpqA (by omega)
    · have hzero : (fun x d : ℕ =>
          if 4 ≤ L[A.val] then
            ∑ p' ∈ Finset.range (L[A.val] - 3), ∑ r' ∈ Finset.range (L[A.val] - 3),
              if p' + r' ≤ L[A.val] - 4 then
                fwdDiff2 p' r' (fun a r => blockPairContrast L hsum F A A a (a + 2 + r)) 0 0 *
                  (sameBlockMult L hsum A (p' + r') : ℝ) * ((x.choose p' : ℝ) * (d.choose r' : ℝ))
              else 0
          else 0) = fun _ _ => 0 := by ext x d; exact ite_eq_right hA4
      rw [hzero, ite_eq_right (fun h => hA4 h.1)]
      simp [fwdDiff2, fwdDiff_iter_zero]

/-- Helper bound on elements of a descending list. -/
lemma list_get_le_getD0 :
    ∀ (L : List ℕ), L.Pairwise (· ≥ ·) → ∀ (A : Fin L.length), L[A.val] ≤ L.getD 0 0
  | [], _, A => absurd A.isLt (by simp)
  | a :: rest, hL, A => by
      simp only [List.getD_cons_zero]
      have hmem : (a :: rest)[A.val] ∈ a :: rest := List.getElem_mem A.isLt
      rcases List.mem_cons.mp hmem with heq | hrest
      · exact le_of_eq heq
      · exact List.rel_of_pairwise_cons hL hrest

/-- Helper bound on elements of `sortedParts eta`. -/
lemma sortedParts_get_le_part1 {n : ℕ} (eta : Nat.Partition n) (A : Fin (sortedParts eta).length) :
    (sortedParts eta)[A.val] ≤ part1 eta :=
  list_get_le_getD0 (sortedParts eta) (sortedParts_pairwise eta) A

/-- Helper bound on the sum of two distinct elements of a descending list. -/
lemma list_distinct_sum_le :
    ∀ (L : List ℕ), L.Pairwise (· ≥ ·) → ∀ (A B : Fin L.length), A ≠ B →
      L[A.val] + L[B.val] ≤ L.getD 0 0 + L.getD 1 0
  | [], _, A, _, _ => absurd A.isLt (by simp)
  | [_], _, A, B, hAB => by
      have hA : A.val < 1 := A.isLt
      have hB : B.val < 1 := B.isLt
      exact absurd (Fin.ext (by omega : A.val = B.val)) hAB
  | a :: b :: tail, hL, A, B, hAB => by
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      have hab : ∀ x ∈ b :: tail, x ≤ a := fun x hx => List.rel_of_pairwise_cons hL hx
      have hbt : ∀ x ∈ tail, x ≤ b := fun x hx =>
        List.rel_of_pairwise_cons (List.pairwise_cons.mp hL).2 hx
      have hbound : ∀ i : Fin (a :: b :: tail).length,
          (i.val = 0 → (a :: b :: tail)[i.val] = a) ∧
          (i.val ≠ 0 → (a :: b :: tail)[i.val] ≤ b) := by
        intro i
        constructor
        · intro hi0; simp [hi0]
        · intro hi0
          rcases Nat.exists_eq_succ_of_ne_zero hi0 with ⟨k, hk⟩
          have hklt : k < (b :: tail).length := by
            have h1 : k + 1 < (a :: b :: tail).length := by have := i.isLt; omega
            simp only [List.length_cons] at h1 ⊢
            omega
          have hval : (a :: b :: tail)[i.val] = (b :: tail)[k] := by simp [hk]
          rw [hval]
          have hmem := List.getElem_mem hklt
          rcases List.mem_cons.mp hmem with heq | htail
          · exact le_of_eq heq
          · exact hbt _ htail
      have ha_ge_b : b ≤ a := hab b (List.mem_cons_self ..)
      by_cases hA0 : A.val = 0
      · have hB0 : B.val ≠ 0 := fun hB => hAB (Fin.ext (hA0.trans hB.symm))
        have := (hbound A).1 hA0
        have := (hbound B).2 hB0
        omega
      · by_cases hB0 : B.val = 0
        · have := (hbound B).1 hB0
          have := (hbound A).2 hA0
          omega
        · have := (hbound A).2 hA0
          have := (hbound B).2 hB0
          omega

/-- Helper bound on the sum of two distinct elements of `sortedParts eta`. -/
lemma sortedParts_distinct_sum_le {n : ℕ} (eta : Nat.Partition n)
    (A B : Fin (sortedParts eta).length) (hAB : A ≠ B) :
    (sortedParts eta)[A.val] + (sortedParts eta)[B.val] ≤ part1 eta + part2 eta :=
  list_distinct_sum_le (sortedParts eta) (sortedParts_pairwise eta) A B hAB

/-- Degree vanishing along `x = 0`: for every `v ∈ range (K_op eta)`,
`fwdDiff^[k] (H_grid v 0) 0 = 0` whenever `part1 eta < k + 2` and `k + 4 ≤ n`. -/
theorem fwdDiff_H_grid_x0_eq_zero_of_mem_range {n : ℕ} {eps : ℝ} (heps : eps * eps = 1)
    (eta : Nat.Partition n) {v : PairVec n} (hv : v ∈ LinearMap.range (K_op n eps heps eta))
    (k : ℕ) (hk_hi : part1 eta < k + 2) (hk_n : k + 4 ≤ n) :
    fwdDiff^[k] (H_grid v 0) 0 = 0 := by
  rcases hv with ⟨u, rfl⟩
  have h0 : fwdDiff^[k] (H_grid (K_op n eps heps eta u) 0) 0 =
      fwdDiff2 0 k (H_grid (K_op n eps heps eta u)) 0 0 := by
    simp [fwdDiff2]
  rw [h0, fwdDiff2_H_grid_K_op heps eta u 0 k (by omega)]
  have h1 :
      ∑ A : Fin (sortedParts eta).length, ∑ B : Fin (sortedParts eta).length,
        (if A ≠ B ∧ 2 ≤ (sortedParts eta)[A.val] ∧ 2 ≤ (sortedParts eta)[B.val] then
          ∑ p' ∈ Finset.range ((sortedParts eta)[A.val] - 1),
            ∑ q' ∈ Finset.range ((sortedParts eta)[B.val] - 1),
              if 0 + k = p' + q' ∧ k ≤ q' then
                fwdDiff2 p' q' (blockPairContrast (sortedParts eta) (sortedParts_sum eta)
                  (fun a b => pairExt eps u a b) A B) 0 0 *
                (diffBlockMult (sortedParts eta) (sortedParts_sum eta) A B p' q' : ℝ) *
                ((0 : ℕ).choose p' : ℝ)
              else 0
        else 0) = 0 := by
    refine Finset.sum_eq_zero fun A _ => Finset.sum_eq_zero fun B _ => ?_
    split_ifs with hcond
    · refine Finset.sum_eq_zero fun p' _ => Finset.sum_eq_zero fun q' hq' => ?_
      have hq'lt : q' < (sortedParts eta)[B.val] - 1 := Finset.mem_range.mp hq'
      have hBle : (sortedParts eta)[B.val] ≤ part1 eta := sortedParts_get_le_part1 eta B
      rw [ite_eq_right]
      rintro ⟨_, hkq⟩
      omega
    · rfl
  have h2 :
      ∑ A : Fin (sortedParts eta).length,
        (if 4 ≤ (sortedParts eta)[A.val] ∧ 0 + k + 4 ≤ (sortedParts eta)[A.val] then
          fwdDiff2 0 k (fun a r => blockPairContrast (sortedParts eta) (sortedParts_sum eta)
            (fun a b => pairExt eps u a b) A A a (a + 2 + r)) 0 0 *
          (sameBlockMult (sortedParts eta) (sortedParts_sum eta) A (0 + k) : ℝ)
        else 0) = 0 := by
    refine Finset.sum_eq_zero fun A _ => ?_
    have hAle : (sortedParts eta)[A.val] ≤ part1 eta := sortedParts_get_le_part1 eta A
    rw [ite_eq_right]
    rintro ⟨_, hle⟩
    omega
  rw [h1, h2, add_zero]

/-- Total-degree vanishing on `Δ_n`: for every `v ∈ range (K_op eta)` (assuming `2 ≤ part2 eta`),
`fwdDiff2 p q (H_grid v) 0 0 = 0` whenever `part1 eta + part2 eta < p + q + 4` and `p + q + 4 ≤ n`. -/
theorem fwdDiff2_H_grid_eq_zero_of_mem_range {n : ℕ} {eps : ℝ} (heps : eps * eps = 1)
    (eta : Nat.Partition n) (h2 : 2 ≤ part2 eta)
    {v : PairVec n} (hv : v ∈ LinearMap.range (K_op n eps heps eta))
    (p q : ℕ) (hpq_hi : part1 eta + part2 eta < p + q + 4) (hpq_n : p + q + 4 ≤ n) :
    fwdDiff2 p q (H_grid v) 0 0 = 0 := by
  rcases hv with ⟨u, rfl⟩
  rw [fwdDiff2_H_grid_K_op heps eta u p q hpq_n]
  have hs1 :
      ∑ A : Fin (sortedParts eta).length, ∑ B : Fin (sortedParts eta).length,
        (if A ≠ B ∧ 2 ≤ (sortedParts eta)[A.val] ∧ 2 ≤ (sortedParts eta)[B.val] then
          ∑ p' ∈ Finset.range ((sortedParts eta)[A.val] - 1),
            ∑ q' ∈ Finset.range ((sortedParts eta)[B.val] - 1),
              if p + q = p' + q' ∧ q ≤ q' then
                fwdDiff2 p' q' (blockPairContrast (sortedParts eta) (sortedParts_sum eta)
                  (fun a b => pairExt eps u a b) A B) 0 0 *
                (diffBlockMult (sortedParts eta) (sortedParts_sum eta) A B p' q' : ℝ) *
                (p.choose p' : ℝ)
              else 0
        else 0) = 0 := by
    refine Finset.sum_eq_zero fun A _ => Finset.sum_eq_zero fun B _ => ?_
    split_ifs with hcond
    · have hsumAB := sortedParts_distinct_sum_le eta A B hcond.1
      refine Finset.sum_eq_zero fun p' hp' => Finset.sum_eq_zero fun q' hq' => ?_
      have hp'lt := Finset.mem_range.mp hp'
      have hq'lt := Finset.mem_range.mp hq'
      rw [ite_eq_right]
      rintro ⟨heq, _⟩
      omega
    · rfl
  have hs2 :
      ∑ A : Fin (sortedParts eta).length,
        (if 4 ≤ (sortedParts eta)[A.val] ∧ p + q + 4 ≤ (sortedParts eta)[A.val] then
          fwdDiff2 p q (fun a r => blockPairContrast (sortedParts eta) (sortedParts_sum eta)
            (fun a b => pairExt eps u a b) A A a (a + 2 + r)) 0 0 *
          (sameBlockMult (sortedParts eta) (sortedParts_sum eta) A (p + q) : ℝ)
        else 0) = 0 := by
    refine Finset.sum_eq_zero fun A _ => ?_
    have hAle := sortedParts_get_le_part1 eta A
    rw [ite_eq_right]
    rintro ⟨_, hle⟩
    omega
  rw [hs1, hs2, add_zero]

/-- Clean formula for `D_gam * fwdDiff^[k] (H_grid (A_op gam z) 0) 0` when same-block contrasts vanish. -/
theorem fwdDiff_H_grid_A_op_x0 {n : ℕ} {eps : ℝ} (heps : eps * eps = 1)
    (gam : Nat.Partition n) (z : PairVec n) (k : ℕ) (hk_n : k + 4 ≤ n)
    (hsame : ∀ (A : Fin (sortedParts gam).length) (p r : ℕ),
      blockPairContrast (sortedParts gam) (sortedParts_sum gam)
        (fun a b => ∑ t : LabeledWord (sortedParts gam) (sortedParts_sum gam), pairExt eps z (t.1 a) (t.1 b))
        A A p (p + 2 + r) = 0) :
    let L := sortedParts gam
    let hsum := sortedParts_sum gam
    let F : Fin n → Fin n → ℝ := fun a b =>
      ∑ t : LabeledWord L hsum, pairExt eps z (t.1 a) (t.1 b)
    (D_factor gam : ℝ) * fwdDiff^[k] (H_grid (A_op n eps heps gam z) 0) 0 =
      ∑ A : Fin L.length, ∑ B : Fin L.length,
        if A ≠ B ∧ 2 ≤ L[A.val] ∧ k + 2 ≤ L[B.val] then
          fwdDiff^[k] (blockPairContrast L hsum F A B 0) 0 *
            (diffBlockMult L hsum A B 0 k : ℝ)
        else 0 := by
  intro L hsum F
  have hD : (D_factor gam : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (D_factor_pos gam))
  have hA : A_op n eps heps gam z = ((D_factor gam : ℝ)⁻¹) • K_op n eps heps gam (K_op_adj n eps heps gam z) := by
    rw [A_op_eq_inv_D_mul_K_comp_K_adj]; rfl
  have hH_smul : ∀ d : ℕ, H_grid (A_op n eps heps gam z) 0 d =
      (D_factor gam : ℝ)⁻¹ * H_grid (K_op n eps heps gam (K_op_adj n eps heps gam z)) 0 d := by
    intro d
    rw [hA]
    unfold H_grid
    split_ifs
    · rw [pairDot_smul_right]
    · ring
  have h1 : (D_factor gam : ℝ) * fwdDiff^[k] (H_grid (A_op n eps heps gam z) 0) 0 =
      fwdDiff2 0 k (H_grid (K_op n eps heps gam (K_op_adj n eps heps gam z))) 0 0 := by
    have hfn : H_grid (A_op n eps heps gam z) 0 =
        fun d => (D_factor gam : ℝ)⁻¹ * H_grid (K_op n eps heps gam (K_op_adj n eps heps gam z)) 0 d :=
      funext hH_smul
    rw [hfn, fwdDiff_iter_const_mul]
    have hmul : (D_factor gam : ℝ) * ((D_factor gam : ℝ)⁻¹ *
        fwdDiff^[k] (H_grid (K_op n eps heps gam (K_op_adj n eps heps gam z)) 0) 0) =
        fwdDiff^[k] (H_grid (K_op n eps heps gam (K_op_adj n eps heps gam z)) 0) 0 := by
      field_simp [hD]
    rw [hmul]; simp [fwdDiff2]
  rw [h1, fwdDiff2_H_grid_K_op heps gam (K_op_adj n eps heps gam z) 0 k (by omega)]
  have hFeq : (fun a b => pairExt eps (K_op_adj n eps heps gam z) a b) = F := by
    ext a b; exact pairExt_evalRep_K_elem_adj heps z a b
  rw [hFeq]
  have hsame_zero :
      ∑ A : Fin L.length,
        (if 4 ≤ L[A.val] ∧ 0 + k + 4 ≤ L[A.val] then
          fwdDiff2 0 k (fun a r => blockPairContrast L hsum F A A a (a + 2 + r)) 0 0 *
            (sameBlockMult L hsum A (0 + k) : ℝ)
        else 0) = 0 := by
    refine Finset.sum_eq_zero fun A _ => ?_
    split_ifs
    · have hz : (fun a r => blockPairContrast L hsum F A A a (a + 2 + r)) = fun _ _ => 0 := by
        ext a r; exact hsame A a r
      rw [hz]; simp [fwdDiff2, fwdDiff_iter_zero]
    · rfl
  rw [hsame_zero, add_zero]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
  dsimp only [L]
  by_cases hcond : A ≠ B ∧ 2 ≤ (sortedParts gam)[A.val] ∧ k + 2 ≤ (sortedParts gam)[B.val]
  · rw [ite_eq_left ⟨hcond.1, hcond.2.1, by omega⟩, ite_eq_left hcond]
    rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single k]
      · simp [fwdDiff2]
      · intro q' _ hqk; rw [ite_eq_right (fun h => hqk (by omega))]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · intro p' _ hp0
      refine Finset.sum_eq_zero fun q' _ => ?_
      rw [ite_eq_right]; rintro ⟨h1, h2⟩; omega
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · by_cases h2 : A ≠ B ∧ 2 ≤ (sortedParts gam)[A.val] ∧ 2 ≤ (sortedParts gam)[B.val]
    · rw [ite_eq_left h2, ite_eq_right hcond]
      refine Finset.sum_eq_zero fun p' _ => Finset.sum_eq_zero fun q' hq' => ?_
      have hq'lt := Finset.mem_range.mp hq'
      rw [ite_eq_right]
      rintro ⟨hsum0, hkq⟩
      exact hcond ⟨h2.1, h2.2.1, by omega⟩
    · rw [ite_eq_right h2, ite_eq_right hcond]

/-- Clean formula for `D_gam * fwdDiff2 (t - 2) (L - 2) (H_grid (A_op gam z)) 0 0` when
`part1 gam = L ≥ t = part2 gam ≥ 3` and same-block contrasts vanish: ONLY pairs `(A, B)` with
`L[A] = t` and `L[B] = L` survive! -/
theorem fwdDiff2_H_grid_A_op_top {n : ℕ} {eps : ℝ} (heps : eps * eps = 1)
    (gam : Nat.Partition n) (z : PairVec n) {Lt t : ℕ}
    (h1 : part1 gam = Lt) (h2 : part2 gam = t) (ht : 3 ≤ t) (htL : t ≤ Lt)
    (hsame : ∀ (A : Fin (sortedParts gam).length) (p r : ℕ),
      blockPairContrast (sortedParts gam) (sortedParts_sum gam)
        (fun a b => ∑ s : LabeledWord (sortedParts gam) (sortedParts_sum gam), pairExt eps z (s.1 a) (s.1 b))
        A A p (p + 2 + r) = 0) :
    let L := sortedParts gam
    let hsum := sortedParts_sum gam
    let F : Fin n → Fin n → ℝ := fun a b =>
      ∑ s : LabeledWord L hsum, pairExt eps z (s.1 a) (s.1 b)
    (D_factor gam : ℝ) * fwdDiff2 (t - 2) (Lt - 2) (H_grid (A_op n eps heps gam z)) 0 0 =
      ∑ A : Fin L.length, ∑ B : Fin L.length,
        if A ≠ B ∧ L[A.val] = t ∧ L[B.val] = Lt then
          fwdDiff2 (t - 2) (Lt - 2) (blockPairContrast L hsum F A B) 0 0 *
            (diffBlockMult L hsum A B (t - 2) (Lt - 2) : ℝ)
        else 0 := by
  intro L hsum F
  -- Show `Lt + t ≤ n` so `(t - 2) + (Lt - 2) + 4 ≤ n`.
  have hLtn : Lt + t ≤ n := by
    have hLsum : L.sum = n := hsum
    have hparts : ∃ tail, L = Lt :: t :: tail := by
      unfold part1 at h1
      unfold part2 at h2
      dsimp only [L]
      cases hL : sortedParts gam with
      | nil => simp [hL] at h2; omega
      | cons a rest =>
          cases rest with
          | nil => simp [hL] at h2; omega
          | cons b tail =>
              simp [hL] at h1 h2
              exact ⟨tail, by rw [h1, h2]⟩
    rcases hparts with ⟨tail, htail⟩
    rw [htail] at hLsum
    simp only [List.sum_cons] at hLsum
    omega
  have hD : (D_factor gam : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (D_factor_pos gam))
  have hA : A_op n eps heps gam z = ((D_factor gam : ℝ)⁻¹) • K_op n eps heps gam (K_op_adj n eps heps gam z) := by
    rw [A_op_eq_inv_D_mul_K_comp_K_adj]; rfl
  have hH_smul : H_grid (A_op n eps heps gam z) =
      fun x d => (D_factor gam : ℝ)⁻¹ * H_grid (K_op n eps heps gam (K_op_adj n eps heps gam z)) x d := by
    ext x d
    rw [hA]
    unfold H_grid
    split_ifs
    · rw [pairDot_smul_right]
    · ring
  have hpull : (D_factor gam : ℝ) * fwdDiff2 (t - 2) (Lt - 2) (H_grid (A_op n eps heps gam z)) 0 0 =
      fwdDiff2 (t - 2) (Lt - 2) (H_grid (K_op n eps heps gam (K_op_adj n eps heps gam z))) 0 0 := by
    rw [hH_smul, fwdDiff2_const_mul]
    field_simp [hD]
  rw [hpull, fwdDiff2_H_grid_K_op heps gam (K_op_adj n eps heps gam z) (t - 2) (Lt - 2) (by omega)]
  have hFeq : (fun a b => pairExt eps (K_op_adj n eps heps gam z) a b) = F := by
    ext a b; exact pairExt_evalRep_K_elem_adj heps z a b
  rw [hFeq]
  have hsame_zero :
      ∑ A : Fin L.length,
        (if 4 ≤ L[A.val] ∧ (t - 2) + (Lt - 2) + 4 ≤ L[A.val] then
          fwdDiff2 (t - 2) (Lt - 2) (fun a r => blockPairContrast L hsum F A A a (a + 2 + r)) 0 0 *
            (sameBlockMult L hsum A ((t - 2) + (Lt - 2)) : ℝ)
        else 0) = 0 := by
    refine Finset.sum_eq_zero fun A _ => ?_
    split_ifs
    · have hz : (fun a r => blockPairContrast L hsum F A A a (a + 2 + r)) = fun _ _ => 0 := by
        ext a r; exact hsame A a r
      rw [hz]; simp [fwdDiff2, fwdDiff_iter_zero]
    · rfl
  rw [hsame_zero, add_zero]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
  dsimp only [L]
  by_cases hAB : A ≠ B
  · have hsumAB : (sortedParts gam)[A.val] + (sortedParts gam)[B.val] ≤ Lt + t := by
      have := sortedParts_distinct_sum_le gam A B hAB
      rwa [h1, h2] at this
    have hBle : (sortedParts gam)[B.val] ≤ Lt := by
      have := sortedParts_get_le_part1 gam B
      rwa [h1] at this
    by_cases hmatch : (sortedParts gam)[A.val] = t ∧ (sortedParts gam)[B.val] = Lt
    · rw [ite_eq_left ⟨hAB, by omega, by omega⟩, ite_eq_left ⟨hAB, hmatch.1, hmatch.2⟩]
      rw [Finset.sum_eq_single (t - 2)]
      · rw [Finset.sum_eq_single (Lt - 2)]
        · simp [Nat.choose_self]
        · intro q' hq' hqne
          have hq'lt := Finset.mem_range.mp hq'
          rw [ite_eq_right]; rintro ⟨_, hle⟩; omega
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · intro p' hp' hpne
        have hp'lt := Finset.mem_range.mp hp'
        refine Finset.sum_eq_zero fun q' hq' => ?_
        have hq'lt := Finset.mem_range.mp hq'
        rw [ite_eq_right]; rintro ⟨heq, hle⟩; omega
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · by_cases hsz : 2 ≤ (sortedParts gam)[A.val] ∧ 2 ≤ (sortedParts gam)[B.val]
      · rw [ite_eq_left ⟨hAB, hsz.1, hsz.2⟩, ite_eq_right (fun h => hmatch ⟨h.2.1, h.2.2⟩)]
        refine Finset.sum_eq_zero fun p' hp' => Finset.sum_eq_zero fun q' hq' => ?_
        have hp'lt := Finset.mem_range.mp hp'
        have hq'lt := Finset.mem_range.mp hq'
        rw [ite_eq_right]
        rintro ⟨heq, hle⟩
        have hBL : (sortedParts gam)[B.val] = Lt := by omega
        have hAt : (sortedParts gam)[A.val] = t := by omega
        exact hmatch ⟨hAt, hBL⟩
      · rw [ite_eq_right (fun h => hsz ⟨h.2.1, h.2.2⟩), ite_eq_right (fun h => hmatch ⟨h.2.1, h.2.2⟩)]
  · rw [ite_eq_right (fun h => hAB h.1), ite_eq_right (fun h => hAB h.1)]

end RSWShuffling
