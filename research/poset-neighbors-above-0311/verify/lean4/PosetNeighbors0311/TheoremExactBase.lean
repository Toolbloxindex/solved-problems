module

public import PosetNeighbors0311.DelayedGap

@[expose] public section

namespace PosetNeighbors0311

open scoped BigOperators

/-!
# Base Theorems for Exact `1/3` Classes (Theorem 2)

Proves the non-census parts of Theorem 2 (`thm_exact_one_third_classes`):
1. Definitions `HasWidthLeTwo` and `HasHeightLeTwo`.
2. Sharpness witness `Poset3` (`a < c` with isolated `b`) and ordinal sum `OrdSum Poset3 (Fin (n - 3))`
   attaining `neighborBalance = 1 / 3` at every `n ≥ 3` (and width `2`, height `2` at `n = 3`).
3. Order-embedding reduction stripping unique minima (and unique maxima via duality), preserving
   `HasWidthLeTwo`, `HasHeightLeTwo`, and `Fintype.card`.
4. Exact `q = 1/3` spacing bound `incomp_gap_ge_two_thirds` (`h_y - h_x ≥ 2/3` whenever `p ≤ 1/3`)
   and `consec_gap_ge_two_thirds`.
5. Width-two theorem `thm_width_two_ge_third`.
6. Height-at-most-two reduction `thm_height_le_two_reduces_to_le_eight` (reducing height `≤ 2`
   with `neighborBalance < 1/3` to a finite nonchain of size `≤ 8`).
-/

/-- A poset has width at most `2` if no three elements are pairwise incomparable. -/
def HasWidthLeTwo (P : Type*) [PartialOrder P] : Prop :=
  ∀ x y z : P, x ≤ y ∨ y ≤ x ∨ x ≤ z ∨ z ≤ x ∨ y ≤ z ∨ z ≤ y

/-- A poset has height at most `2` if it contains no `3`-element chain `x < y < z`. -/
def HasHeightLeTwo (P : Type*) [PartialOrder P] : Prop :=
  ∀ x y z : P, ¬ (x < y ∧ y < z)

lemma hasWidthLeTwo_of_orderEmbedding {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : Q ↪o P) (h : HasWidthLeTwo P) : HasWidthLeTwo Q := by
  intro x y z
  rcases h (e x) (e y) (e z) with h1 | h1 | h1 | h1 | h1 | h1
  · exact Or.inl (e.map_rel_iff.mp h1)
  · exact Or.inr (Or.inl (e.map_rel_iff.mp h1))
  · exact Or.inr (Or.inr (Or.inl (e.map_rel_iff.mp h1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (e.map_rel_iff.mp h1))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (e.map_rel_iff.mp h1)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (e.map_rel_iff.mp h1)))))

lemma hasHeightLeTwo_of_orderEmbedding {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : Q ↪o P) (h : HasHeightLeTwo P) : HasHeightLeTwo Q := by
  intro x y z ⟨hxy, hyz⟩
  exact h (e x) (e y) (e z) ⟨e.lt_iff_lt.mpr hxy, e.lt_iff_lt.mpr hyz⟩

/-!
## 1. Sharpness Witness Attaining `neighborBalance = 1 / 3`
-/

/-- Three-element poset `a < c` with isolated `b`, attaining `neighborBalance = 1 / 3`. -/
inductive Poset3 : Type
  | a
  | b
  | c
  deriving DecidableEq, Repr

instance : Fintype Poset3 where
  elems := {.a, .b, .c}
  complete := fun x => by cases x <;> simp

lemma card_poset3 : Fintype.card Poset3 = 3 := rfl

instance : PartialOrder Poset3 where
  le x y := x = y ∨ (x = .a ∧ y = .c)
  le_refl x := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | ⟨rfl, rfl⟩
    · exact hyz
    · rcases hyz with rfl | ⟨h, _⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · cases h
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | ⟨rfl, rfl⟩
    · rfl
    · rcases hyx with h | ⟨h, _⟩ <;> cases h

lemma poset3_isNonchain : IsNonchain Poset3 :=
  ⟨.a, .b,
    (fun h => by rcases h with h | ⟨_, h⟩ <;> cases h),
    (fun h => by rcases h with h | ⟨h, _⟩ <;> cases h)⟩

lemma poset3_width_le_two : HasWidthLeTwo Poset3 := by
  intro x y z
  cases x <;> cases y <;> cases z <;> simp [LE.le]

lemma poset3_height_le_two : HasHeightLeTwo Poset3 := by
  intro x y z ⟨hxy, hyz⟩
  have h1 : x ≤ y ∧ x ≠ y := ⟨le_of_lt hxy, ne_of_lt hxy⟩
  have h2 : y ≤ z ∧ y ≠ z := ⟨le_of_lt hyz, ne_of_lt hyz⟩
  cases x <;> cases y <;> cases z <;> simp [LE.le] at h1 h2

def poset3Order : Fin (Fintype.card Poset3) ≃ Poset3 where
  toFun := fun i => match i.val with | 0 => .a | 1 => .b | _ => .c
  invFun := fun x => match x with | .a => ⟨0, by decide⟩ | .b => ⟨1, by decide⟩ | .c => ⟨2, by decide⟩
  left_inv := fun i => by fin_cases i <;> rfl
  right_inv := fun x => by cases x <;> rfl

private def p3Ext1 : LinExt Poset3 :=
  ⟨{ toFun := fun x => match x with | .a => ⟨0, by decide⟩ | .b => ⟨1, by decide⟩ | .c => ⟨2, by decide⟩
     invFun := fun i => match i.val with | 0 => .a | 1 => .b | _ => .c
     left_inv := fun x => by cases x <;> rfl
     right_inv := fun i => by fin_cases i <;> rfl },
   fun x y hxy => by
     have h1 : x ≤ y ∧ x ≠ y := ⟨le_of_lt hxy, ne_of_lt hxy⟩
     cases x <;> cases y <;> simp [LE.le] at h1; decide⟩

private def p3Ext2 : LinExt Poset3 :=
  ⟨{ toFun := fun x => match x with | .a => ⟨0, by decide⟩ | .c => ⟨1, by decide⟩ | .b => ⟨2, by decide⟩
     invFun := fun i => match i.val with | 0 => .a | 1 => .c | _ => .b
     left_inv := fun x => by cases x <;> rfl
     right_inv := fun i => by fin_cases i <;> rfl },
   fun x y hxy => by
     have h1 : x ≤ y ∧ x ≠ y := ⟨le_of_lt hxy, ne_of_lt hxy⟩
     cases x <;> cases y <;> simp [LE.le] at h1; decide⟩

private def p3Ext3 : LinExt Poset3 :=
  ⟨{ toFun := fun x => match x with | .b => ⟨0, by decide⟩ | .a => ⟨1, by decide⟩ | .c => ⟨2, by decide⟩
     invFun := fun i => match i.val with | 0 => .b | 1 => .a | _ => .c
     left_inv := fun x => by cases x <;> rfl
     right_inv := fun i => by fin_cases i <;> rfl },
   fun x y hxy => by
     have h1 : x ≤ y ∧ x ≠ y := ⟨le_of_lt hxy, ne_of_lt hxy⟩
     cases x <;> cases y <;> simp [LE.le] at h1; decide⟩

private lemma poset3_linExt_univ :
    (Finset.univ : Finset (LinExt Poset3)) = {p3Ext1, p3Ext2, p3Ext3} := by
  ext f
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hac : f.1 .a < f.1 .c := f.2 (lt_of_le_of_ne (Or.inr ⟨rfl, rfl⟩) (by decide))
  have ha := (f.1 .a).val; have hb := (f.1 .b).val; have hc := (f.1 .c).val
  have ha_lt : (f.1 .a).val < 3 := (f.1 .a).isLt
  have hb_lt : (f.1 .b).val < 3 := (f.1 .b).isLt
  have hc_lt : (f.1 .c).val < 3 := (f.1 .c).isLt
  have hab_ne : (f.1 .a).val ≠ (f.1 .b).val := fun h => by
    have : Poset3.a = Poset3.b := f.1.injective (Fin.ext h); cases this
  have hbc_ne : (f.1 .b).val ≠ (f.1 .c).val := fun h => by
    have : Poset3.b = Poset3.c := f.1.injective (Fin.ext h); cases this
  have hac_lt : (f.1 .a).val < (f.1 .c).val := Fin.lt_def.mp hac
  interval_cases ha0 : (f.1 .a).val <;> interval_cases hb0 : (f.1 .b).val <;>
    interval_cases hc0 : (f.1 .c).val <;>
    first
    | omega
    | (left; apply Subtype.ext; apply Equiv.ext; intro x; cases x <;> apply Fin.ext <;> simp [p3Ext1, ha0, hb0, hc0]; done)
    | (right; left; apply Subtype.ext; apply Equiv.ext; intro x; cases x <;> apply Fin.ext <;> simp [p3Ext2, ha0, hb0, hc0]; done)
    | (right; right; apply Subtype.ext; apply Equiv.ext; intro x; cases x <;> apply Fin.ext <;> simp [p3Ext3, ha0, hb0, hc0])

private lemma p3Ext_ne12 : p3Ext1 ≠ p3Ext2 := fun h => by
  have := congrArg (fun f : LinExt Poset3 => (f.1 .b).val) h; simp [p3Ext1, p3Ext2] at this

private lemma p3Ext_ne13 : p3Ext1 ≠ p3Ext3 := fun h => by
  have := congrArg (fun f : LinExt Poset3 => (f.1 .a).val) h; simp [p3Ext1, p3Ext3] at this

private lemma p3Ext_ne23 : p3Ext2 ≠ p3Ext3 := fun h => by
  have := congrArg (fun f : LinExt Poset3 => (f.1 .a).val) h; simp [p3Ext2, p3Ext3] at this

private lemma poset3_linExtCard : linExtCard Poset3 = 3 := by
  unfold linExtCard
  rw [show Fintype.card (LinExt Poset3) = (Finset.univ : Finset (LinExt Poset3)).card from rfl,
    poset3_linExt_univ]
  simp [p3Ext_ne12, p3Ext_ne13, p3Ext_ne23]

private lemma poset3_expect (g : LinExt Poset3 → ℝ) :
    expect Poset3 g = (g p3Ext1 + g p3Ext2 + g p3Ext3) / 3 := by
  unfold expect
  rw [poset3_linExtCard, poset3_linExt_univ]
  rw [Finset.sum_insert (by simp [p3Ext_ne12, p3Ext_ne13]),
    Finset.sum_insert (by simp [p3Ext_ne23]), Finset.sum_singleton]
  push_cast; ring

lemma poset3_expRanks :
    expRank Poset3 .a = 4 / 3 ∧ expRank Poset3 .b = 2 ∧ expRank Poset3 .c = 8 / 3 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · unfold expRank; rw [poset3_expect]
    simp [rank, p3Ext1, p3Ext2, p3Ext3]
    norm_num

lemma poset3_isExpectedRankOrder : IsExpectedRankOrder Poset3 poset3Order := by
  intro i j hij
  have hr := poset3_expRanks
  fin_cases i <;> fin_cases j <;> simp [poset3Order, Fin.le_def] at hij ⊢ <;> linarith

lemma poset3_neighborBalance : neighborBalance Poset3 poset3Order = 1 / 3 := by
  have hba : probLt Poset3 .b .a = 1 / 3 := by
    unfold probLt; rw [prob_eq_expect, poset3_expect]
    simp [p3Ext1, p3Ext2, p3Ext3]
  have hab : probLt Poset3 .a .b = 2 / 3 := by
    have := probLt_add_probLt_symm (P := Poset3) (show Poset3.a ≠ Poset3.b by decide)
    linarith
  have hcb : probLt Poset3 .c .b = 1 / 3 := by
    unfold probLt; rw [prob_eq_expect, poset3_expect]
    simp [p3Ext1, p3Ext2, p3Ext3]
  have hbc : probLt Poset3 .b .c = 2 / 3 := by
    have := probLt_add_probLt_symm (P := Poset3) (show Poset3.b ≠ Poset3.c by decide)
    linarith
  have hpb0 : pairBalance Poset3 .a .b = 1 / 3 := by
    unfold pairBalance; rw [hab, hba]; norm_num
  have hpb1 : pairBalance Poset3 .b .c = 1 / 3 := by
    unfold pairBalance; rw [hbc, hcb]; norm_num
  unfold neighborBalance
  have hgt : 1 < Fintype.card Poset3 := by decide
  simp only [hgt, ↓reduceDIte]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i _ => ?_
    have hi : i.val < 2 := lt_of_lt_of_eq i.isLt (by rw [card_poset3])
    have hi_cases : i.val = 0 ∨ i.val = 1 := by omega
    rcases hi_cases with h | h
    · have h0 : (⟨i.val, by omega⟩ : Fin (Fintype.card Poset3)) = ⟨0, by rw [card_poset3]; omega⟩ := Fin.ext h
      have h1 : (⟨i.val + 1, by omega⟩ : Fin (Fintype.card Poset3)) = ⟨1, by rw [card_poset3]; omega⟩ := Fin.ext (by dsimp only; omega)
      rw [h0, h1]; exact le_of_eq hpb0
    · have h0 : (⟨i.val, by omega⟩ : Fin (Fintype.card Poset3)) = ⟨1, by rw [card_poset3]; omega⟩ := Fin.ext h
      have h1 : (⟨i.val + 1, by omega⟩ : Fin (Fintype.card Poset3)) = ⟨2, by rw [card_poset3]; omega⟩ := Fin.ext (by dsimp only; omega)
      rw [h0, h1]; exact le_of_eq hpb1
  · let i0 : Fin (Fintype.card Poset3 - 1) := ⟨0, by rw [card_poset3]; omega⟩
    have hle := Finset.le_sup' (f := fun i : Fin (Fintype.card Poset3 - 1) =>
      pairBalance Poset3 (poset3Order ⟨i.val, by omega⟩) (poset3Order ⟨i.val + 1, by omega⟩))
      (Finset.mem_univ i0)
    have hval : pairBalance Poset3 (poset3Order ⟨i0.val, by omega⟩) (poset3Order ⟨i0.val + 1, by omega⟩) = 1 / 3 := hpb0
    linarith

/-- **Sharpness witness at every `n ≥ 3`**: `OrdSum Poset3 (Fin (n - 3))` is a finite nonchain
    of cardinality `n` admitting an expected-rank ordering with `neighborBalance = 1 / 3`
    (and at `n = 3`, `Poset3` has width `2` and height `2`). -/
theorem thm_sharpness_one_third (n : ℕ) (hn : 3 ≤ n) :
    ∃ (P : Type) (_ : Fintype P) (_ : PartialOrder P) (σ : Fin (Fintype.card P) ≃ P),
      Fintype.card P = n ∧
      IsNonchain P ∧
      HasWidthLeTwo P ∧
      (n = 3 → HasHeightLeTwo P) ∧
      IsExpectedRankOrder P σ ∧
      neighborBalance P σ = 1 / 3 := by
  by_cases hn3 : n = 3
  · subst hn3
    exact ⟨Poset3, inferInstance, inferInstance, poset3Order, card_poset3,
      poset3_isNonchain, poset3_width_le_two, fun _ => poset3_height_le_two,
      poset3_isExpectedRankOrder, poset3_neighborBalance⟩
  · let k := n - 3
    let R := OrdSum Poset3 (Fin k)
    have hcardR : Fintype.card R = n := by
      rw [card_ordSum, card_poset3, Fintype.card_fin]; omega
    obtain ⟨σR, hordR, hnbR⟩ := append_top_chain Poset3 k poset3Order poset3_isExpectedRankOrder
    have hncR : IsNonchain R := by
      rcases poset3_isNonchain with ⟨x, y, hxy, hyx⟩
      exact ⟨⟨Sum.inl x⟩, ⟨Sum.inl y⟩, fun h => hxy h, fun h => hyx h⟩
    have hwR : HasWidthLeTwo R := by
      intro x y z
      rcases x with ⟨x | x⟩ <;> rcases y with ⟨y | y⟩ <;> rcases z with ⟨z | z⟩
      · rcases poset3_width_le_two x y z with h | h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
      · exact Or.inr (Or.inr (Or.inl trivial))
      · exact Or.inl trivial
      · exact Or.inl trivial
      · exact Or.inr (Or.inl trivial)
      · exact Or.inr (Or.inl trivial)
      · exact Or.inr (Or.inr (Or.inr (Or.inl trivial)))
      · rcases le_total x y with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
    refine ⟨R, inferInstance, inferInstance, σR, hcardR, hncR, hwR,
      fun h => (hn3 h).elim, hordR, ?_⟩
    rw [hnbR, poset3_neighborBalance]

/-!
## 2. Order-Embedding Reductions (Stripping Unique Minima and Maxima)
-/

/-- Repeatedly stripping unique minima produces an order-embedded reduced nonchain `Q ↪o P`
    with at least two distinct minimal elements and identical neighbor balance. -/
lemma reduce_no_unique_min_embed.{u} :
    ∀ (n : ℕ) (P : Type u) [Fintype P] [PartialOrder P],
      Fintype.card P = n →
      IsNonchain P →
      ∀ (σ : Fin (Fintype.card P) ≃ P), IsExpectedRankOrder P σ →
      ∃ (Q : Type) (_ : Fintype Q) (_ : PartialOrder Q)
        (_e : Q ↪o P) (τ : Fin (Fintype.card Q) ≃ Q),
        Fintype.card Q ≤ n ∧
        IsNonchain Q ∧
        (∀ m : Q, ¬ ∀ x : Q, m ≤ x) ∧
        IsExpectedRankOrder Q τ ∧
        neighborBalance Q τ = neighborBalance P σ := by
  intro n
  induction n with
  | zero =>
    intro P _ _ hcard hnc
    rcases hnc with ⟨x, _⟩
    have := Fintype.card_pos_iff.mpr ⟨x⟩
    omega
  | succ k ih =>
    intro P _ _ hcard hnc σ hσ
    classical
    by_cases hmin : ∃ m : P, ∀ x : P, m ≤ x
    · obtain ⟨m, hm⟩ := hmin
      obtain ⟨σ', hσ', hnb'⟩ := strip_unique_min m hm σ hσ
      have hcard' : Fintype.card { x : P // x ≠ m } = k := by
        have h1 := card_subtype_ne m; omega
      have hnc' : IsNonchain { x : P // x ≠ m } := by
        rcases hnc with ⟨x, y, hxy, hyx⟩
        have hxm : x ≠ m := fun h => hxy (h ▸ hm y)
        have hym : y ≠ m := fun h => hyx (h ▸ hm x)
        exact ⟨⟨x, hxm⟩, ⟨y, hym⟩, hxy, hyx⟩
      obtain ⟨Q, hFQ, hPQ, eQ, τ, hle, hncQ, hno, hτ, hnbQ⟩ :=
        ih { x : P // x ≠ m } hcard' hnc' σ' hσ'
      let eSub : { x : P // x ≠ m } ↪o P := OrderEmbedding.subtype _
      exact ⟨Q, hFQ, hPQ, eQ.trans eSub, τ, Nat.le_succ_of_le hle, hncQ, hno, hτ, hnbQ.trans hnb'⟩
    · let eWrap : P ≃ PosetWrap (Fintype.card P) :=
        (Fintype.equivFin P).trans ⟨PosetWrap.mk, PosetWrap.val, fun _ => rfl, fun _ => rfl⟩
      let hPO : PartialOrder (PosetWrap (Fintype.card P)) :=
        PartialOrder.lift eWrap.symm eWrap.symm.injective
      let eIso : @OrderIso P (PosetWrap (Fintype.card P)) _ hPO.toLE :=
        { toEquiv := eWrap
          map_rel_iff' := by
            intro a b
            show eWrap.symm (eWrap a) ≤ eWrap.symm (eWrap b) ↔ a ≤ b; simp }
      let hcardQ : Fintype.card P = Fintype.card (PosetWrap (Fintype.card P)) :=
        (card_posetWrap (Fintype.card P)).symm
      let τ : Fin (Fintype.card (PosetWrap (Fintype.card P))) ≃ PosetWrap (Fintype.card P) :=
        (finCongr hcardQ.symm).trans (σ.trans eWrap)
      refine ⟨PosetWrap (Fintype.card P), inferInstance, hPO, eIso.symm.toOrderEmbedding, τ,
        by rw [card_posetWrap, hcard], ?_, ?_, ?_, ?_⟩
      · rcases hnc with ⟨x, y, hxy, hyx⟩
        exact ⟨eIso x, eIso y, fun h => hxy (eIso.map_rel_iff.mp h),
          fun h => hyx (eIso.map_rel_iff.mp h)⟩
      · intro m hm
        exact hmin ⟨eIso.symm m, fun x => by
          have := hm (eIso x)
          simpa using eIso.symm.map_rel_iff.mpr this⟩
      · intro i j hij
        show @expRank (PosetWrap (Fintype.card P)) _ hPO (τ i) ≤
             @expRank (PosetWrap (Fintype.card P)) _ hPO (τ j)
        simp only [τ, Equiv.trans_apply]
        change @expRank (PosetWrap (Fintype.card P)) _ hPO (eIso (σ (finCongr hcardQ.symm i))) ≤
               @expRank (PosetWrap (Fintype.card P)) _ hPO (eIso (σ (finCongr hcardQ.symm j)))
        rw [@expRank_of_orderIso P (PosetWrap (Fintype.card P)) _ _ _ hPO eIso,
            @expRank_of_orderIso P (PosetWrap (Fintype.card P)) _ _ _ hPO eIso]
        exact hσ (Fin.le_def.mpr hij)
      · exact @neighborBalance_of_orderIso P (PosetWrap (Fintype.card P)) _ _ _ hPO eIso σ

/-- Repeatedly stripping both unique minima and unique maxima (via duality) yields a reduced
    nonchain `Q` of cardinality `≤ |P|` with no unique minimum and no unique maximum, preserving
    `HasWidthLeTwo`, `HasHeightLeTwo`, and `neighborBalance`. -/
lemma reduce_no_unique_min_max_embed.{u} :
    ∀ (n : ℕ) (P : Type u) [Fintype P] [PartialOrder P],
      Fintype.card P = n →
      IsNonchain P →
      ∀ (σ : Fin (Fintype.card P) ≃ P), IsExpectedRankOrder P σ →
      ∃ (Q : Type) (_ : Fintype Q) (_ : PartialOrder Q)
        (_e : Q ↪o P) (τ : Fin (Fintype.card Q) ≃ Q),
        Fintype.card Q ≤ n ∧
        IsNonchain Q ∧
        (∀ m : Q, ¬ ∀ x : Q, m ≤ x) ∧
        (∀ m : Q, ¬ ∀ x : Q, x ≤ m) ∧
        IsExpectedRankOrder Q τ ∧
        neighborBalance Q τ = neighborBalance P σ := by
  intro n
  induction n with
  | zero =>
    intro P _ _ hcard hnc
    rcases hnc with ⟨x, _⟩
    have := Fintype.card_pos_iff.mpr ⟨x⟩
    omega
  | succ k ih =>
    intro P _ _ hcard hnc σ hσ
    classical
    by_cases hmin : ∃ m : P, ∀ x : P, m ≤ x
    · obtain ⟨m, hm⟩ := hmin
      obtain ⟨σ', hσ', hnb'⟩ := strip_unique_min m hm σ hσ
      have hcard' : Fintype.card { x : P // x ≠ m } = k := by
        have h1 := card_subtype_ne m; omega
      have hnc' : IsNonchain { x : P // x ≠ m } := by
        rcases hnc with ⟨x, y, hxy, hyx⟩
        have hxm : x ≠ m := fun h => hxy (h ▸ hm y)
        have hym : y ≠ m := fun h => hyx (h ▸ hm x)
        exact ⟨⟨x, hxm⟩, ⟨y, hym⟩, hxy, hyx⟩
      obtain ⟨Q, hFQ, hPQ, eQ, τ, hle, hncQ, hnoMin, hnoMax, hτ, hnbQ⟩ :=
        ih { x : P // x ≠ m } hcard' hnc' σ' hσ'
      let eSub : { x : P // x ≠ m } ↪o P := OrderEmbedding.subtype _
      exact ⟨Q, hFQ, hPQ, eQ.trans eSub, τ, Nat.le_succ_of_le hle, hncQ, hnoMin, hnoMax, hτ,
        hnbQ.trans hnb'⟩
    · by_cases hmax : ∃ m : P, ∀ x : P, x ≤ m
      · obtain ⟨m, hm⟩ := hmax
        -- Strip unique minimum `OrderDual.toDual m` from `Pᵒᵈ`, then dualize back to `{x : P // x ≠ m}`!
        have hmd : ∀ x : Pᵒᵈ, OrderDual.toDual m ≤ x := fun x => hm (OrderDual.ofDual x)
        obtain ⟨σd', hσd', hnbd'⟩ :=
          strip_unique_min (P := Pᵒᵈ) (OrderDual.toDual m) hmd (dualOrder σ)
            (isExpectedRankOrder_dual hσ)
        let eSubD : { x : Pᵒᵈ // x ≠ OrderDual.toDual m }ᵒᵈ ≃o { x : P // x ≠ m } :=
          { toFun := fun x => ⟨OrderDual.ofDual (OrderDual.ofDual x).1, fun h =>
              (OrderDual.ofDual x).2 (by simpa using congrArg OrderDual.toDual h)⟩
            invFun := fun x => OrderDual.toDual ⟨OrderDual.toDual x.1, fun h =>
              x.2 (by simpa using congrArg OrderDual.ofDual h)⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_rel_iff' := fun {x y} => Iff.rfl }
        have hcard_eq : Fintype.card { x : Pᵒᵈ // x ≠ OrderDual.toDual m }ᵒᵈ =
            Fintype.card { x : P // x ≠ m } := Fintype.card_congr eSubD.toEquiv
        let σ' : Fin (Fintype.card { x : P // x ≠ m }) ≃ { x : P // x ≠ m } :=
          (finCongr hcard_eq.symm).trans ((dualOrder σd').trans eSubD.toEquiv)
        have hσ' : IsExpectedRankOrder { x : P // x ≠ m } σ' := by
          intro i j hij
          show expRank { x : P // x ≠ m } (σ' i) ≤ expRank { x : P // x ≠ m } (σ' j)
          simp only [σ', Equiv.trans_apply, OrderIso.coe_toEquiv, expRank_of_orderIso]
          exact isExpectedRankOrder_dual hσd' (Fin.le_def.mpr hij)
        have hnb' : neighborBalance { x : P // x ≠ m } σ' = neighborBalance P σ := by
          have h1 : neighborBalance { x : P // x ≠ m } σ' =
              neighborBalance { x : Pᵒᵈ // x ≠ OrderDual.toDual m }ᵒᵈ (dualOrder σd') :=
            neighborBalance_of_orderIso eSubD (dualOrder σd')
          rw [h1, neighborBalance_dual, hnbd', neighborBalance_dual]
        have hcard' : Fintype.card { x : P // x ≠ m } = k := by
          have h1 := card_subtype_ne m; omega
        have hnc' : IsNonchain { x : P // x ≠ m } := by
          rcases hnc with ⟨x, y, hxy, hyx⟩
          have hxm : x ≠ m := fun h => hyx (h ▸ hm y)
          have hym : y ≠ m := fun h => hxy (h ▸ hm x)
          exact ⟨⟨x, hxm⟩, ⟨y, hym⟩, hxy, hyx⟩
        obtain ⟨Q, hFQ, hPQ, eQ, τ, hle, hncQ, hnoMin, hnoMax, hτ, hnbQ⟩ :=
          ih { x : P // x ≠ m } hcard' hnc' σ' hσ'
        let eSub : { x : P // x ≠ m } ↪o P := OrderEmbedding.subtype _
        exact ⟨Q, hFQ, hPQ, eQ.trans eSub, τ, Nat.le_succ_of_le hle, hncQ, hnoMin, hnoMax, hτ,
          hnbQ.trans hnb'⟩
      · let eWrap : P ≃ PosetWrap (Fintype.card P) :=
          (Fintype.equivFin P).trans ⟨PosetWrap.mk, PosetWrap.val, fun _ => rfl, fun _ => rfl⟩
        let hPO : PartialOrder (PosetWrap (Fintype.card P)) :=
          PartialOrder.lift eWrap.symm eWrap.symm.injective
        let eIso : @OrderIso P (PosetWrap (Fintype.card P)) _ hPO.toLE :=
          { toEquiv := eWrap
            map_rel_iff' := by
              intro a b
              show eWrap.symm (eWrap a) ≤ eWrap.symm (eWrap b) ↔ a ≤ b; simp }
        let hcardQ : Fintype.card P = Fintype.card (PosetWrap (Fintype.card P)) :=
          (card_posetWrap (Fintype.card P)).symm
        let τ : Fin (Fintype.card (PosetWrap (Fintype.card P))) ≃ PosetWrap (Fintype.card P) :=
          (finCongr hcardQ.symm).trans (σ.trans eWrap)
        refine ⟨PosetWrap (Fintype.card P), inferInstance, hPO, eIso.symm.toOrderEmbedding, τ,
          by rw [card_posetWrap, hcard], ?_, ?_, ?_, ?_, ?_⟩
        · rcases hnc with ⟨x, y, hxy, hyx⟩
          exact ⟨eIso x, eIso y, fun h => hxy (eIso.map_rel_iff.mp h),
            fun h => hyx (eIso.map_rel_iff.mp h)⟩
        · intro m hm
          exact hmin ⟨eIso.symm m, fun x => by
            have := hm (eIso x)
            simpa using eIso.symm.map_rel_iff.mpr this⟩
        · intro m hm
          exact hmax ⟨eIso.symm m, fun x => by
            have := hm (eIso x)
            simpa using eIso.symm.map_rel_iff.mpr this⟩
        · intro i j hij
          show @expRank (PosetWrap (Fintype.card P)) _ hPO (τ i) ≤
               @expRank (PosetWrap (Fintype.card P)) _ hPO (τ j)
          simp only [τ, Equiv.trans_apply]
          change @expRank (PosetWrap (Fintype.card P)) _ hPO (eIso (σ (finCongr hcardQ.symm i))) ≤
                 @expRank (PosetWrap (Fintype.card P)) _ hPO (eIso (σ (finCongr hcardQ.symm j)))
          rw [@expRank_of_orderIso P (PosetWrap (Fintype.card P)) _ _ _ hPO eIso,
              @expRank_of_orderIso P (PosetWrap (Fintype.card P)) _ _ _ hPO eIso]
          exact hσ (Fin.le_def.mpr hij)
        · exact @neighborBalance_of_orderIso P (PosetWrap (Fintype.card P)) _ _ _ hPO eIso σ

/-!
## 3. Exact `q = 1/3` Spacing Bound (`h_y - h_x ≥ 2/3`)
-/

/-- Helper: `u * (1 + 1 / u) ^ k ≤ c` on `[a, b]` (`0 < a`) follows from checking endpoints `a, b`. -/
private lemma mul_one_add_inv_pow_le_on_Icc {k : ℕ} {a b c u : ℝ}
    (ha : 0 < a) (hab : a ≤ u) (hub : u ≤ b)
    (hfa : a * (1 + 1 / a) ^ k ≤ c) (hfb : b * (1 + 1 / b) ^ k ≤ c) :
    u * (1 + 1 / u) ^ k ≤ c := by
  by_cases heq : a = b
  · have hu : u = a := by linarith
    rw [hu]; exact hfa
  · have hlt : a < b := lt_of_le_of_ne (le_trans hab hub) heq
    have hba : 0 < b - a := sub_pos.mpr hlt
    let t : ℝ := (b - u) / (b - a)
    let s : ℝ := (u - a) / (b - a)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hba.le
    have hs0 : 0 ≤ s := div_nonneg (by linarith) hba.le
    have hts : t + s = 1 := by dsimp only [t, s]; field_simp [hba.ne']; ring
    have hu_eq : t * a + s * b = u := by dsimp only [t, s]; field_simp [hba.ne']; ring
    have hconv := (convexOn_mul_one_add_inv_pow k).2
      (show a ∈ Set.Ioi (0 : ℝ) from ha) (show b ∈ Set.Ioi (0 : ℝ) from lt_trans ha hlt)
      ht0 hs0 hts
    simp only [smul_eq_mul] at hconv
    rw [hu_eq] at hconv
    change u * (1 + 1 / u) ^ k ≤ t * (a * (1 + 1 / a) ^ k) + s * (b * (1 + 1 / b) ^ k) at hconv
    have h1 : t * (a * (1 + 1 / a) ^ k) ≤ t * c := mul_le_mul_of_nonneg_left hfa ht0
    have h2 : s * (b * (1 + 1 / b) ^ k) ≤ s * c := mul_le_mul_of_nonneg_left hfb hs0
    have h3 : t * c + s * c = c := by rw [← add_mul, hts, one_mul]
    linarith

/-- Under `probLt P y x ≤ 1 / 3` for incomparable `x, y`, `expRank P y - expRank P x ≥ 2 / 3`. -/
theorem incomp_gap_ge_two_thirds {P : Type*} [Fintype P] [PartialOrder P] {x y : P}
    (h1 : ¬ x ≤ y) (h2 : ¬ y ≤ x) (hp : probLt P y x ≤ 1 / 3) :
    (2 / 3 : ℝ) ≤ expRank P y - expRank P x := by
  set p := probLt P y x
  set b := prob P (fun f : LinExt P => rank f y = rank f x + 1)
  set ℓ := p / b
  have hp_pos : 0 < p := probLt_pos_of_incomp h2 h1
  have hℓ1 : 1 ≤ ℓ := one_le_ell_of_incomp h1 h2
  have hℓ_pos : 0 < ℓ := lt_of_lt_of_le zero_lt_one hℓ1
  have hLj : ∀ k : ℕ, (k : ℝ) - (1 / 3 : ℝ) * (ℓ * (1 + 1 / ℓ) ^ k) ≤ expRank P y - expRank P x := by
    intro k
    have hraw := expRank_sub_ge_Lj_raw h1 h2 k
    change (k : ℝ) - p * ℓ * (1 + 1 / ℓ) ^ k ≤ expRank P y - expRank P x at hraw
    rw [mul_assoc] at hraw
    have hnn : 0 ≤ ℓ * (1 + 1 / ℓ) ^ k := by positivity
    have hmon : p * (ℓ * (1 + 1 / ℓ) ^ k) ≤ (1 / 3 : ℝ) * (ℓ * (1 + 1 / ℓ) ^ k) :=
      mul_le_mul_of_nonneg_right hp hnn
    linarith
  by_cases h2' : ℓ ≤ 2
  · have hraw := expRank_sub_ge_L0_raw h1 h2
    change 5 / 2 - p * (ℓ + 5 / 2 + 2 / ℓ) ≤ expRank P y - expRank P x at hraw
    have hnn : 0 ≤ ℓ + 5 / 2 + 2 / ℓ := by positivity
    have hmon : p * (ℓ + 5 / 2 + 2 / ℓ) ≤ (1 / 3 : ℝ) * (ℓ + 5 / 2 + 2 / ℓ) :=
      mul_le_mul_of_nonneg_right hp hnn
    have hquad : (2 / 3 : ℝ) ≤ 5 / 2 - (1 / 3 : ℝ) * (ℓ + 5 / 2 + 2 / ℓ) := by
      have hdiff : (5 / 2 - (1 / 3 : ℝ) * (ℓ + 5 / 2 + 2 / ℓ)) - 2 / 3 =
          (ℓ - 1) * (2 - ℓ) / (3 * ℓ) := by field_simp [hℓ_pos.ne']; ring
      have hge0 : 0 ≤ (ℓ - 1) * (2 - ℓ) / (3 * ℓ) :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
      linarith
    linarith
  · push Not at h2'
    by_cases h25 : ℓ ≤ 5 / 2
    · have hbd : ℓ * (1 + 1 / ℓ) ^ 3 ≤ 7 :=
        mul_one_add_inv_pow_le_on_Icc (by norm_num) h2'.le h25 (by norm_num) (by norm_num)
      linarith [hLj 3]
    · push Not at h25
      by_cases h4 : ℓ ≤ 4
      · have hbd : ℓ * (1 + 1 / ℓ) ^ 4 ≤ 10 :=
          mul_one_add_inv_pow_le_on_Icc (by norm_num) h25.le h4 (by norm_num) (by norm_num)
        linarith [hLj 4]
      · push Not at h4
        by_cases h6 : ℓ ≤ 6
        · have hbd : ℓ * (1 + 1 / ℓ) ^ 5 ≤ 13 :=
            mul_one_add_inv_pow_le_on_Icc (by norm_num) h4.le h6 (by norm_num) (by norm_num)
          linarith [hLj 5]
        · push Not at h6
          by_cases h8 : ℓ ≤ 8
          · have hbd : ℓ * (1 + 1 / ℓ) ^ 7 ≤ 19 :=
              mul_one_add_inv_pow_le_on_Icc (by norm_num) h6.le h8 (by norm_num) (by norm_num)
            linarith [hLj 7]
          · push Not at h8
            have hexp : Real.exp (1 + 9 / 100 : ℝ) < 3 := by
              rw [Real.exp_add]
              have he1 := Real.exp_one_lt_d9
              have he09 : Real.exp (9 / 100 : ℝ) ≤ 10943 / 10000 := by
                have hb := Real.exp_bound' (x := (9 / 100 : ℝ)) (by norm_num) (by norm_num)
                  (n := 3) (by omega)
                simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
                  Nat.factorial] at hb
                norm_num at hb; linarith
              nlinarith [Real.exp_pos (9 / 100 : ℝ)]
            have hge3 : (3 : ℝ) ≤ 1 / p := by rw [le_div_iff₀ hp_pos]; linarith
            have hlog : 1 + 9 / 100 < Real.log (1 / p) := by
              have := Real.log_lt_log (Real.exp_pos _) (lt_of_lt_of_le hexp hge3)
              rwa [Real.log_exp] at this
            have hgap := expRank_sub_ge_ell_log h1 h2
            nlinarith

/-- Consecutive gap under `neighborBalance P σ ≤ 1 / 3`:
    always `h_{i+1} - h_i ≥ 2 / 3` (and `≥ 1` when `σ i < σ (i + 1)`). -/
theorem consec_gap_ge_two_thirds {P : Type*} [Fintype P] [PartialOrder P]
    {σ : Fin (Fintype.card P) ≃ P} (hord : IsExpectedRankOrder P σ)
    (hnb : neighborBalance P σ ≤ 1 / 3) {i : ℕ} (hi : i + 1 < Fintype.card P) :
    (2 / 3 : ℝ) ≤ expRank P (σ ⟨i + 1, hi⟩) - expRank P (σ ⟨i, by omega⟩) := by
  have hlin := isLinExt_symm_of_le_third hord hnb
  have hcon := consec_probLt_and_strict_of_le_third hord hnb hi
  by_cases hlt : σ ⟨i, by omega⟩ < σ ⟨i + 1, hi⟩
  · have h1 := expRank_sub_ge_max_wait hlt
    have hw := waitTime_ge_one (σ ⟨i, by omega⟩)
    linarith [le_max_left (waitTime P (σ ⟨i, by omega⟩)) (waitTime P (σ ⟨i + 1, hi⟩))]
  · have h1 : ¬ σ ⟨i, by omega⟩ ≤ σ ⟨i + 1, hi⟩ := by
      intro hle
      rcases lt_or_eq_of_le hle with hlt' | heq
      · exact hlt hlt'
      · have := congrArg Fin.val (σ.injective heq); simp at this
    have h2 : ¬ σ ⟨i + 1, hi⟩ ≤ σ ⟨i, by omega⟩ := by
      intro hle
      rcases lt_or_eq_of_le hle with hlt' | heq
      · have := Fin.lt_def.mp (hlin hlt'); simp at this
      · have := congrArg Fin.val (σ.injective heq); simp at this
    exact incomp_gap_ge_two_thirds h1 h2 (le_trans hcon.1 hnb)

/-- Elementary lower bound `h_x ≥ 2` for any minimal `x` with `Pr(rank f x = 1) ≤ 1 / 3`. -/
lemma expRank_ge_two_of_min_firstSlot_le_third {P : Type*} [Fintype P] [PartialOrder P]
    {x : P} (hmin : ∀ u : P, ¬ u < x) (hp1 : prob P (fun f : LinExt P => rank f x = 1) ≤ 1 / 3) :
    (2 : ℝ) ≤ expRank P x := by
  have hfa : firstSlotProb P x ≤ 1 / 3 := by rwa [firstSlotProb_minimal hmin]
  have hp2 : prob P (fun f : LinExt P => rank f x = 2) ≤ 1 / 3 :=
    le_trans (prob_rank_eq_le_firstSlotProb x 2) hfa
  have hlb : 3 - 2 * prob P (fun f : LinExt P => rank f x = 1) -
      prob P (fun f : LinExt P => rank f x = 2) ≤ expRank P x := by
    rw [prob_eq_expect, prob_eq_expect]
    unfold expRank
    rw [← expect_const (P := P) (3 : ℝ), ← expect_mul_left, ← expect_sub, ← expect_sub]
    refine expect_mono fun f => ?_
    have hr := rank_pos f x
    by_cases h1 : rank f x = 1
    · simp only [h1, ↓reduceIte, show ¬ (1 = 2) by omega, Nat.cast_one]; norm_num
    · by_cases h2 : rank f x = 2
      · simp only [h2, show ¬ (2 = 1) by omega, ↓reduceIte, Nat.cast_ofNat]; norm_num
      · have h3 : (3 : ℝ) ≤ (rank f x : ℝ) := by exact_mod_cast (show 3 ≤ rank f x by omega)
        simp only [h1, h2, ↓reduceIte]; linarith
  linarith

/-!
## 4. Theorem 2: Width Two (`thm_width_two_ge_third`)
-/

private lemma width_two_reduced_ge_third {P : Type*} [Fintype P] [PartialOrder P]
    (hnc : IsNonchain P) (hw : HasWidthLeTwo P) (hno : ∀ m : P, ¬ ∀ x : P, m ≤ x)
    {σ : Fin (Fintype.card P) ≃ P} (hord : IsExpectedRankOrder P σ) :
    (1 / 3 : ℝ) ≤ neighborBalance P σ := by
  classical
  by_contra hlt
  push Not at hlt
  have hnb3 : neighborBalance P σ ≤ 1 / 3 := le_of_lt hlt
  have hlin : IsLinExt σ.symm := isLinExt_symm_of_le_third hord hnb3
  have hcon_lt : ∀ i : ℕ, (hi : i + 1 < Fintype.card P) →
      probLt P (σ ⟨i + 1, hi⟩) (σ ⟨i, by omega⟩) < 1 / 3 := fun i hi =>
    lt_of_le_of_lt (consec_probLt_and_strict_of_le_third hord hnb3 hi).1 hlt
  have hn_pos : 0 < Fintype.card P := by
    rcases hnc with ⟨x, _⟩; exact Fintype.card_pos_iff.mpr ⟨x⟩
  let x0 : P := σ ⟨0, hn_pos⟩
  have hx0_min : ∀ u : P, ¬ u < x0 := fun u hu => by
    have := Fin.lt_def.mp (hlin hu); simp [x0] at this
  -- Since `x0` is not a unique minimum, there exists another minimal element `b ≠ x0`.
  have hex_b : ∃ b : P, b ≠ x0 ∧ ∀ u : P, ¬ u < b := by
    have hex_not : ∃ y : P, ¬ x0 ≤ y := by
      by_contra hall; push Not at hall; exact hno x0 hall
    let S := Finset.univ.filter (fun y : P => ¬ x0 ≤ y)
    have hSne : S.Nonempty := by
      obtain ⟨y, hy⟩ := hex_not; exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
    obtain ⟨b, hbS, hbmin⟩ := S.exists_minimal hSne
    have hnot_le : ¬ x0 ≤ b := (Finset.mem_filter.mp hbS).2
    refine ⟨b, fun h => hnot_le (h ▸ le_rfl), fun u hu => ?_⟩
    by_cases hxu : x0 ≤ u
    · exact hnot_le (le_trans hxu (le_of_lt hu))
    · exact ne_of_lt hu (le_antisymm (le_of_lt hu)
        (hbmin (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxu⟩) (le_of_lt hu)))
  obtain ⟨b, hbx0, hb_min⟩ := hex_b
  let k : Fin (Fintype.card P) := σ.symm b
  have hk_pos : 0 < k.val := by
    by_contra h0
    have hkeq : k = ⟨0, hn_pos⟩ := Fin.ext (by dsimp only; omega)
    exact hbx0 (by rw [← σ.apply_symm_apply b]; exact congrArg σ hkeq)
  let a : P := σ ⟨k.val - 1, by omega⟩
  have hba_eq : σ ⟨(k.val - 1) + 1, by omega⟩ = b := by
    have : (⟨(k.val - 1) + 1, by omega⟩ : Fin (Fintype.card P)) = k := Fin.ext (by dsimp only; omega)
    rw [this]; exact σ.apply_symm_apply b
  have hnab : ¬ a ≤ b := fun h => by
    rcases lt_or_eq_of_le h with hlt' | heq
    · exact hb_min a hlt'
    · have := congrArg (fun x => (σ.symm x).val) heq
      simp only [a, Equiv.symm_apply_apply] at this; change k.val - 1 = k.val at this; omega
  have hnba : ¬ b ≤ a := fun h => by
    rcases lt_or_eq_of_le h with hlt' | heq
    · have := Fin.lt_def.mp (hlin hlt')
      simp only [a, Equiv.symm_apply_apply] at this; change k.val < k.val - 1 at this; omega
    · have := congrArg (fun x => (σ.symm x).val) heq
      simp only [a, Equiv.symm_apply_apply] at this; change k.val = k.val - 1 at this; omega
  -- Every element `u` with `¬ b ≤ u` is incomparable with `b`; by width `≤ 2`, such elements form a chain!
  have hchain : ∀ u v : P, ¬ b ≤ u → ¬ b ≤ v → u ≤ v ∨ v ≤ u := by
    intro u v hbu hbv
    have hub : ¬ u ≤ b := fun h => by
      rcases lt_or_eq_of_le h with hlt' | rfl
      · exact hb_min u hlt'
      · exact hbu le_rfl
    have hvb : ¬ v ≤ b := fun h => by
      rcases lt_or_eq_of_le h with hlt' | rfl
      · exact hb_min v hlt'
      · exact hbv le_rfl
    rcases hw u v b with h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hub h).elim
    · exact (hbu h).elim
    · exact (hvb h).elim
    · exact (hbv h).elim
  -- Every `j < k` satisfies `σ j ≤ a`!
  have hinit_le_a : ∀ j : Fin (Fintype.card P), j.val < k.val → σ j ≤ a := by
    intro j hjk
    have hbj : ¬ b ≤ σ j := fun h => by
      rcases lt_or_eq_of_le h with hlt' | heq
      · have := Fin.lt_def.mp (hlin hlt'); simp only [Equiv.symm_apply_apply] at this
        change k.val < j.val at this; omega
      · have := congrArg (fun x => (σ.symm x).val) heq
        simp only [Equiv.symm_apply_apply] at this; change k.val = j.val at this; omega
    rcases hchain (σ j) a hbj hnba with hle | hge
    · exact hle
    · rcases lt_or_eq_of_le hge with hlt' | heq
      · have := Fin.lt_def.mp (hlin hlt')
        simp only [a, Equiv.symm_apply_apply] at this; omega
      · exact heq ▸ le_rfl
  -- Event 1: `b ◁ a`.
  have hpE1 : prob P (fun f : LinExt P => f.1 b < f.1 a) < 1 / 3 := by
    have := hcon_lt (k.val - 1) (by omega)
    rwa [hba_eq] at this
  -- Event 2: `a ◁ b ∧ rank f b = k.val + 1`.
  -- On this event, `{σ j | j < k}` (size `k.val`) all precede `b`, and `a` is the max among them,
  -- so `rank f a = k.val` and `rank f b = rank f a + 1`!
  have hpE2 : prob P (fun f : LinExt P => f.1 a < f.1 b ∧ rank f b = k.val + 1) < 1 / 3 := by
    have hsub : prob P (fun f : LinExt P => f.1 a < f.1 b ∧ rank f b = k.val + 1) ≤
        prob P (fun f : LinExt P => rank f b = rank f a + 1) := by
      refine prob_mono fun f ⟨hab, hrb⟩ => ?_
      -- Every `j < k` has `f.1 (σ j) ≤ f.1 a < f.1 b`, hence `rank f (σ j) ≤ rank f a < rank f b = k.val + 1`.
      -- Therefore `rank f a ≥ k.val` (since all `k.val` elements `{σ j | j < k}` have `rank ≤ rank f a`).
      have hra_lt : rank f a < rank f b := (rank_lt_rank_iff f a b).mpr hab
      have hcard_le : k.val ≤ rank f a := by
        let A := Finset.univ.filter (fun j : Fin (Fintype.card P) => j.val < k.val)
        let B := Finset.univ.filter (fun x : P => f.1 x ≤ f.1 a)
        have hAcard : A.card = k.val := by
          have hbij : A.card = (Finset.range k.val).card := by
            refine Finset.card_bij (fun j _ => j.val)
              (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
              (fun j1 _ j2 _ h => Fin.ext h)
              (fun m hm => ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
          rw [hbij, Finset.card_range]
        have hBcard : B.card = rank f a := by
          unfold rank
          have hbij : B.card = (Finset.range ((f.1 a).val + 1)).card := by
            refine Finset.card_bij (fun x _ => (f.1 x).val)
              (fun x hx => Finset.mem_range.mpr (Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_filter.mp hx).2)))
              (fun x1 _ x2 _ h => f.1.injective (Fin.ext h))
              (fun m hm => ⟨f.1.symm ⟨m, by have := Finset.mem_range.mp hm; have := (f.1 a).isLt; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  simp only [Equiv.apply_symm_apply, Fin.le_def]
                  have := Finset.mem_range.mp hm; omega⟩,
                by simp⟩)
          rw [hbij, Finset.card_range]
        rw [← hAcard, ← hBcard]
        refine Finset.card_le_card_of_injOn (fun j => σ j) (fun j hj => ?_)
          (fun j1 _ j2 _ h => σ.injective h)
        simp only [B, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        have hle := hinit_le_a j (Finset.mem_filter.mp hj).2
        rcases lt_or_eq_of_le hle with hlt' | heq
        · exact le_of_lt (f.2 hlt')
        · rw [heq]
      omega
    have hsymm : prob P (fun f : LinExt P => rank f b = rank f a + 1) =
        prob P (fun f : LinExt P => rank f a = rank f b + 1) := prob_adj_symm hnab hnba
    have hle1 : prob P (fun f : LinExt P => rank f a = rank f b + 1) ≤
        prob P (fun f : LinExt P => f.1 b < f.1 a) := by
      refine prob_mono fun f hf => ?_
      rw [← rank_lt_rank_iff]; omega
    linarith
  -- Event 3: `a ◁ b ∧ k.val + 1 < rank f b`.
  have hpE3 : prob P (fun f : LinExt P => f.1 a < f.1 b ∧ k.val + 1 < rank f b) < 1 / 3 := by
    let C' := Finset.univ.filter (fun j : Fin (Fintype.card P) => k.val < j.val ∧ ¬ b ≤ σ j)
    by_cases hCne : C'.Nonempty
    · let m := C'.min' hCne
      have hm_mem := Finset.mem_filter.mp (Finset.min'_mem C' hCne)
      have hm_gt : k.val < m.val := hm_mem.2.1
      have hbm : ¬ b ≤ σ m := hm_mem.2.2
      let w : P := σ ⟨m.val - 1, by omega⟩
      have hbw : b ≤ w := by
        by_cases hmk : m.val - 1 = k.val
        · have : w = b := by
            have : (⟨m.val - 1, by omega⟩ : Fin (Fintype.card P)) = k := Fin.ext hmk
            dsimp only [w]; rw [this]; exact σ.apply_symm_apply b
          rw [this]
        · by_contra hnot
          have hw_in : (⟨m.val - 1, by omega⟩ : Fin (Fintype.card P)) ∈ C' :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, hnot⟩
          have hle := Fin.le_def.mp (Finset.min'_le C' _ hw_in)
          simp at hle; omega
      have hsub : prob P (fun f : LinExt P => f.1 a < f.1 b ∧ k.val + 1 < rank f b) ≤
          probLt P (σ m) w := by
        refine prob_mono fun f ⟨_, hrb⟩ => ?_
        -- There are `rank f b - 1 ≥ k.val + 1` elements `u` with `f.1 u < f.1 b`,
        -- so at least one has `(σ.symm u).val ≥ k.val` (and `≠ k.val` since `u ≠ b`).
        let Slt := Finset.univ.filter (fun u : P => f.1 u < f.1 b)
        let Sinit := Finset.univ.filter (fun u : P => (σ.symm u).val < k.val)
        have hSlt_card : Slt.card = rank f b - 1 := by
          unfold rank
          have hbij : Slt.card = (Finset.range (f.1 b).val).card := by
            refine Finset.card_bij (fun u _ => (f.1 u).val)
              (fun u hu => Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_filter.mp hu).2))
              (fun u1 _ u2 _ h => f.1.injective (Fin.ext h))
              (fun r hr => ⟨f.1.symm ⟨r, by have := Finset.mem_range.mp hr; have := (f.1 b).isLt; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  simp only [Equiv.apply_symm_apply, Fin.lt_def]; exact Finset.mem_range.mp hr⟩,
                by simp⟩)
          rw [hbij, Finset.card_range]; omega
        have hSinit_card : Sinit.card = k.val := by
          have hbij : Sinit.card = (Finset.range k.val).card := by
            refine Finset.card_bij (fun u _ => (σ.symm u).val)
              (fun u hu => Finset.mem_range.mpr (Finset.mem_filter.mp hu).2)
              (fun u1 _ u2 _ h => σ.symm.injective (Fin.ext h))
              (fun r hr => ⟨σ ⟨r, by have := Finset.mem_range.mp hr; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; exact Finset.mem_range.mp hr⟩,
                by simp⟩)
          rw [hbij, Finset.card_range]
        have hex_u : ∃ u ∈ Slt, u ∉ Sinit := by
          by_contra hall; push Not at hall
          have hle := Finset.card_le_card (show Slt ⊆ Sinit from hall)
          omega
        obtain ⟨u, huSlt, huNot⟩ := hex_u
        have hfu : f.1 u < f.1 b := (Finset.mem_filter.mp huSlt).2
        have hu_ge : k.val ≤ (σ.symm u).val := by
          by_contra hlt'; exact huNot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
        have hbu : ¬ b ≤ u := fun h => by
          rcases lt_or_eq_of_le h with hlt' | rfl
          · exact lt_asymm hfu (f.2 hlt')
          · exact lt_irrefl _ hfu
        have hu_gt : k.val < (σ.symm u).val := by
          by_contra hle; have heq : σ.symm u = k := Fin.ext (by omega)
          exact hbu (by rw [← σ.apply_symm_apply u, heq, σ.apply_symm_apply])
        have hu_in : σ.symm u ∈ C' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_gt, by simpa using hbu⟩
        have hm_le_u : m ≤ σ.symm u := Finset.min'_le C' _ hu_in
        have hmu : σ m ≤ u := by
          rcases hchain (σ m) u hbm hbu with hle | hge
          · exact hle
          · rcases lt_or_eq_of_le hge with hlt' | heq
            · have := Fin.lt_def.mp (hlin hlt'); simp only [Equiv.symm_apply_apply] at this
              have := Fin.le_def.mp hm_le_u; omega
            · exact heq ▸ le_rfl
        have hfm_lt_b : f.1 (σ m) < f.1 b := by
          rcases lt_or_eq_of_le hmu with hlt' | rfl
          · exact lt_trans (f.2 hlt') hfu
          · exact hfu
        rcases lt_or_eq_of_le hbw with hlt' | heq_bw
        · exact lt_trans hfm_lt_b (f.2 hlt')
        · exact heq_bw ▸ hfm_lt_b
      have hmw : probLt P (σ m) w < 1 / 3 := by
        have hmeq : σ ⟨(m.val - 1) + 1, by omega⟩ = σ m := congrArg σ (Fin.ext (by dsimp only; omega))
        have := hcon_lt (m.val - 1) (by omega)
        rwa [hmeq] at this
      exact lt_of_le_of_lt hsub hmw
    · -- `C'` is empty, so Event 3 has probability `0 < 1 / 3`!
      have hemp : prob P (fun f : LinExt P => f.1 a < f.1 b ∧ k.val + 1 < rank f b) = 0 := by
        rw [prob_eq_expect]
        have hz : (fun f : LinExt P => if f.1 a < f.1 b ∧ k.val + 1 < rank f b then (1 : ℝ) else 0) =
            fun _ => 0 := by
          funext f; simp only [ite_eq_right_iff, one_ne_zero, imp_false, not_and]
          intro _ hrb
          let Slt := Finset.univ.filter (fun u : P => f.1 u < f.1 b)
          let Sinit := Finset.univ.filter (fun u : P => (σ.symm u).val < k.val)
          have hSlt_card : Slt.card = rank f b - 1 := by
            unfold rank
            have hbij : Slt.card = (Finset.range (f.1 b).val).card := by
              refine Finset.card_bij (fun u _ => (f.1 u).val)
                (fun u hu => Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_filter.mp hu).2))
                (fun u1 _ u2 _ h => f.1.injective (Fin.ext h))
                (fun r hr => ⟨f.1.symm ⟨r, by have := Finset.mem_range.mp hr; have := (f.1 b).isLt; omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                    simp only [Equiv.apply_symm_apply, Fin.lt_def]; exact Finset.mem_range.mp hr⟩,
                  by simp⟩)
            rw [hbij, Finset.card_range]; omega
          have hSinit_card : Sinit.card = k.val := by
            have hbij : Sinit.card = (Finset.range k.val).card := by
              refine Finset.card_bij (fun u _ => (σ.symm u).val)
                (fun u hu => Finset.mem_range.mpr (Finset.mem_filter.mp hu).2)
                (fun u1 _ u2 _ h => σ.symm.injective (Fin.ext h))
                (fun r hr => ⟨σ ⟨r, by have := Finset.mem_range.mp hr; omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; exact Finset.mem_range.mp hr⟩,
                  by simp⟩)
            rw [hbij, Finset.card_range]
          have hsub : Slt ⊆ Sinit := by
            intro u hu
            have hfu : f.1 u < f.1 b := (Finset.mem_filter.mp hu).2
            have hbu : ¬ b ≤ u := fun h => by
              rcases lt_or_eq_of_le h with hlt' | rfl
              · exact lt_asymm hfu (f.2 hlt')
              · exact lt_irrefl _ hfu
            by_contra huNot
            have hu_ge : k.val ≤ (σ.symm u).val := by
              by_contra hlt'; exact huNot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
            have hu_gt : k.val < (σ.symm u).val := by
              by_contra hle; have heq : σ.symm u = k := Fin.ext (by omega)
              exact hbu (by rw [← σ.apply_symm_apply u, heq, σ.apply_symm_apply])
            exact hCne ⟨σ.symm u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_gt, by simpa using hbu⟩⟩
          have hle := Finset.card_le_card hsub; omega
        rw [hz, expect_const]
      linarith
  -- The three events cover `LinExt P`!
  have hcover : (1 : ℝ) ≤ prob P (fun f : LinExt P => f.1 b < f.1 a) +
      prob P (fun f : LinExt P => f.1 a < f.1 b ∧ rank f b = k.val + 1) +
      prob P (fun f : LinExt P => f.1 a < f.1 b ∧ k.val + 1 < rank f b) := by
    rw [prob_eq_expect, prob_eq_expect, prob_eq_expect, ← expect_add, ← expect_add]
    conv_lhs => rw [← expect_const (P := P) (1 : ℝ)]
    refine expect_mono fun f => ?_
    by_cases hba : f.1 b < f.1 a
    · simp only [hba, ↓reduceIte]
      have hnot : ¬ f.1 a < f.1 b := not_lt_of_gt hba
      simp [hnot]
    · have hab : f.1 a < f.1 b := by
        have hne : f.1 a ≠ f.1 b := fun h => hnab (le_of_eq (f.1.injective h))
        exact lt_of_le_of_ne (not_lt.mp hba) hne
      -- Since all `k.val` elements `{σ j | j < k}` satisfy `f.1 (σ j) ≤ f.1 a < f.1 b`, `k.val + 1 ≤ rank f b`.
      have hrb_ge : k.val + 1 ≤ rank f b := by
        let A := Finset.univ.filter (fun j : Fin (Fintype.card P) => j.val < k.val)
        let Slt := Finset.univ.filter (fun u : P => f.1 u < f.1 b)
        have hAcard : A.card = k.val := by
          have hbij : A.card = (Finset.range k.val).card := by
            refine Finset.card_bij (fun j _ => j.val)
              (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
              (fun j1 _ j2 _ h => Fin.ext h)
              (fun r hr => ⟨⟨r, by have := Finset.mem_range.mp hr; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩)
          rw [hbij, Finset.card_range]
        have hSlt_card : Slt.card = rank f b - 1 := by
          unfold rank
          have hbij : Slt.card = (Finset.range (f.1 b).val).card := by
            refine Finset.card_bij (fun u _ => (f.1 u).val)
              (fun u hu => Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_filter.mp hu).2))
              (fun u1 _ u2 _ h => f.1.injective (Fin.ext h))
              (fun r hr => ⟨f.1.symm ⟨r, by have := Finset.mem_range.mp hr; have := (f.1 b).isLt; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  simp only [Equiv.apply_symm_apply, Fin.lt_def]; exact Finset.mem_range.mp hr⟩,
                by simp⟩)
          rw [hbij, Finset.card_range]; omega
        have hle := Finset.card_le_card_of_injOn (f := fun j => σ j) (s := A) (t := Slt)
          (fun j hj => by
            simp only [Slt, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
            rcases lt_or_eq_of_le (hinit_le_a j (Finset.mem_filter.mp hj).2) with hlt' | heq
            · exact lt_trans (f.2 hlt') hab
            · rw [heq]; exact hab)
          (fun j1 _ j2 _ h => σ.injective h)
        have hrp := rank_pos f b; omega
      by_cases heq : rank f b = k.val + 1
      · simp [hba, hab, heq]
      · have hgt : k.val + 1 < rank f b := by omega
        simp [hba, hab, heq, hgt]
  linarith

/-- **Theorem 2 (Width two)**: Every finite nonchain poset of width at most `2` satisfies
    `neighborBalance P σ ≥ 1 / 3`. -/
theorem thm_width_two_ge_third {P : Type*} [Fintype P] [PartialOrder P]
    (hnc : IsNonchain P) (hw : HasWidthLeTwo P)
    {σ : Fin (Fintype.card P) ≃ P} (hord : IsExpectedRankOrder P σ) :
    (1 / 3 : ℝ) ≤ neighborBalance P σ := by
  obtain ⟨Q, hFQ, hPQ, e, τ, _, hncQ, hnoQ, hτ, hnbQ⟩ :=
    reduce_no_unique_min_embed (Fintype.card P) P rfl hnc σ hord
  rw [← hnbQ]
  exact width_two_reduced_ge_third hncQ (hasWidthLeTwo_of_orderEmbedding e hw) hnoQ hτ

/-!
## 5. Theorem 2: Height at Most Two Reduction to `|P| ≤ 8`
-/

open scoped Classical in
/-- Under height `≤ 2` and `neighborBalance P σ < 1 / 3`, dualizing if necessary yields
    an expected-rank ordered nonchain of cardinality `≤ 8` with the same neighbor balance. -/
private lemma height_le_two_main (Q : Type*) [Fintype Q] [PartialOrder Q]
    (τ : Fin (Fintype.card Q) ≃ Q)
    (hQh : HasHeightLeTwo Q) (hQord : IsExpectedRankOrder Q τ)
    (hQlt : neighborBalance Q τ < 1 / 3)
    (hge : (Finset.univ.filter fun x : Q => (∀ u : Q, ¬ u < x) ∧ ∃ v : Q, x < v).card ≥
      (Finset.univ.filter fun x : Q => (∀ u : Q, ¬ x < u) ∧ ∃ v : Q, v < x).card) :
    Fintype.card Q ≤ 8 := by
  let n := Fintype.card Q
  have hQnb3 : neighborBalance Q τ ≤ 1 / 3 := le_of_lt hQlt
  have hstrict := expRank_strictMono_of_le_third hQord hQnb3
  have hlin := isLinExt_symm_of_le_third hQord hQnb3
  -- Classify every element of `Q`:
  -- (1) non-isolated minimal: `2 * h_x ≤ n`
  -- (2) isolated (both min and max): `2 * h_x = n + 1`
  -- (3) non-minimal (hence non-isolated maximal by height `≤ 2`): `2 * h_x ≥ n + 2`
  have hnoniso_min : ∀ x : Q, (∀ u : Q, ¬ u < x) → (∃ v : Q, x < v) →
      2 * expRank Q x ≤ (n : ℝ) := by
    intro x hmin ⟨v, hxv⟩
    have h1 := two_mul_expRank_minimal_le hmin
    have hcard : 1 ≤ (succSet x).card :=
      Finset.one_le_card.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv⟩⟩
    have hcast : (1 : ℝ) ≤ ((succSet x).card : ℝ) := by exact_mod_cast hcard
    linarith
  have hnonmin_ge : ∀ y : Q, (∃ u : Q, u < y) → (n : ℝ) + 2 ≤ 2 * expRank Q y := by
    intro y ⟨u, huy⟩
    have hymax : ∀ w : Q, ¬ y < w := fun w hyw => hQh u y w ⟨huy, hyw⟩
    -- Apply `two_mul_expRank_minimal_le` to `OrderDual.toDual y : Qᵒᵈ`!
    have hmin_d : ∀ w : Qᵒᵈ, ¬ w < OrderDual.toDual y := fun w hw => hymax (OrderDual.ofDual w) hw
    have h1 := two_mul_expRank_minimal_le (P := Qᵒᵈ) hmin_d
    have hcard : 1 ≤ (succSet (P := Qᵒᵈ) (OrderDual.toDual y)).card :=
      Finset.one_le_card.mpr ⟨OrderDual.toDual u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huy⟩⟩
    have hcast : (1 : ℝ) ≤ ((succSet (P := Qᵒᵈ) (OrderDual.toDual y)).card : ℝ) := by
      exact_mod_cast hcard
    have hd := expRank_dual Q y
    have hcd : Fintype.card Qᵒᵈ = n := Fintype.card_orderDual Q
    rw [hcd] at h1
    linarith
  have hmin_le : ∀ x : Q, (∀ u : Q, ¬ u < x) → 2 * expRank Q x ≤ (n : ℝ) + 1 := by
    intro x hmin
    have h1 := two_mul_expRank_minimal_le hmin
    have hnn : (0 : ℝ) ≤ ((succSet x).card : ℝ) := Nat.cast_nonneg _
    linarith
  -- Every minimal element precedes every nonminimal element in `τ`!
  let Mins := Finset.univ.filter (fun x : Q => ∀ u : Q, ¬ u < x)
  let k := Mins.card
  have hmin_before_nonmin : ∀ i j : Fin n,
      (∀ u : Q, ¬ u < τ i) → (∃ u : Q, u < τ j) → i < j := by
    intro i j hi hj
    by_contra hnot
    have hji : j ≤ i := not_lt.mp hnot
    have hle : expRank Q (τ j) ≤ expRank Q (τ i) := hQord hji
    have h1 := hmin_le (τ i) hi
    have h2 := hnonmin_ge (τ j) hj
    linarith
  -- Therefore `{τ i | i.val < k} = Mins`!
  have hinit_min : ∀ i : Fin n, i.val < k → ∀ u : Q, ¬ u < τ i := by
    intro i hik
    by_contra hnot; push Not at hnot
    -- Then every `x ∈ Mins` has `(τ.symm x).val < i.val`, giving `k = Mins.card ≤ i.val`, contradiction!
    have hsub : Mins.image τ.symm ⊆ Finset.univ.filter (fun j : Fin n => j.val < i.val) := by
      intro j hj
      obtain ⟨x, hxM, rfl⟩ := Finset.mem_image.mp hj
      have hxm : ∀ u : Q, ¬ u < x := (Finset.mem_filter.mp hxM).2
      have hlt_ij := hmin_before_nonmin (τ.symm x) i (by simpa using hxm) hnot
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mp hlt_ij⟩
    have hcard_l : (Mins.image τ.symm).card = k := Finset.card_image_of_injective _ τ.symm.injective
    have hcard_r : (Finset.univ.filter (fun j : Fin n => j.val < i.val)).card = i.val := by
      have hbij : (Finset.univ.filter (fun j : Fin n => j.val < i.val)).card =
          (Finset.range i.val).card := by
        refine Finset.card_bij (fun j _ => j.val)
          (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
          (fun j1 _ j2 _ h => Fin.ext h)
          (fun r hr => ⟨⟨r, by have := Finset.mem_range.mp hr; have := i.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩)
      rw [hbij, Finset.card_range]
    have hle := Finset.card_le_card hsub
    omega
  -- Also show `n ≤ 2 * k` and if `k > 0`, `expRank Q (τ ⟨k - 1, _⟩) ≤ k`!
  let A := Finset.univ.filter fun x : Q => (∀ u : Q, ¬ u < x) ∧ ∃ v : Q, x < v
  let B := Finset.univ.filter fun x : Q => (∀ u : Q, ¬ x < u) ∧ ∃ v : Q, v < x
  let Iso := Finset.univ.filter fun x : Q => (∀ u : Q, ¬ u < x) ∧ ∀ v : Q, ¬ x < v
  -- At most one isolated element (since any two isolated elements have equal expected rank `(n+1)/2`)!
  have hiso_le1 : Iso.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun x hx y hy => ?_
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    have hxi : ∀ u : Q, u ≠ x → ¬ u ≤ x ∧ ¬ x ≤ u := fun u hne =>
      ⟨fun h => hx'.1 u (lt_of_le_of_ne h hne), fun h => hx'.2 u (lt_of_le_of_ne h hne.symm)⟩
    have hyi : ∀ u : Q, u ≠ y → ¬ u ≤ y ∧ ¬ y ≤ u := fun u hne =>
      ⟨fun h => hy'.1 u (lt_of_le_of_ne h hne), fun h => hy'.2 u (lt_of_le_of_ne h hne.symm)⟩
    have heq : expRank Q x = expRank Q y := by
      rw [(isolated_expRank_and_probLt hxi).1, (isolated_expRank_and_probLt hyi).1]
    by_contra hne
    have hne_i : τ.symm x ≠ τ.symm y := fun h => hne (τ.symm.injective h)
    rcases lt_or_gt_of_ne hne_i with hlt' | hgt'
    · have := hstrict hlt'; simp only [Equiv.apply_symm_apply] at this; linarith
    · have := hstrict hgt'; simp only [Equiv.apply_symm_apply] at this; linarith
  -- Partition `Finset.univ = A ∪ Iso ∪ B` and `Mins = A ∪ Iso`!
  have hMins_eq : k = A.card + Iso.card := by
    have hdisj : Disjoint A Iso := Finset.disjoint_filter.mpr fun x _ hA hI => by
      obtain ⟨v, hxv⟩ := hA.2; exact hI.2 v hxv
    have hunion : Mins = A ∪ Iso := by
      ext x; simp only [Mins, A, Iso, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hex : ∃ v : Q, x < v
      · simp [hex]
      · push Not at hex; simp [hex]
    change Mins.card = A.card + Iso.card
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hcard_part : n = A.card + Iso.card + B.card := by
    have hdisj1 : Disjoint Mins B := Finset.disjoint_filter.mpr fun x _ hM hB => by
      obtain ⟨v, hvx⟩ := hB.2; exact hM v hvx
    have hunion : (Finset.univ : Finset Q) = Mins ∪ B := by
      ext x; simp only [Mins, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
      by_cases hmin : ∀ u : Q, ¬ u < x
      · exact Or.inl hmin
      · push Not at hmin; obtain ⟨u, hux⟩ := hmin
        exact Or.inr ⟨fun w hxw => hQh u x w ⟨hux, hxw⟩, ⟨u, hux⟩⟩
    have htot : n = Mins.card + B.card := by
      change (Finset.univ : Finset Q).card = Mins.card + B.card
      rw [hunion, Finset.card_union_of_disjoint hdisj1]
    omega
  have hge' : B.card ≤ A.card := hge
  have hn_le_2k : n ≤ 2 * k := by omega
  -- Show `k ≤ 4`!
  have hk_le4 : k ≤ 4 := by
    by_contra hk5; push Not at hk5
    have hk_le_n : k ≤ n := Finset.card_le_univ _
    -- `h_{k-1} ≤ k`:
    have hhk_le : expRank Q (τ ⟨k - 1, by omega⟩) ≤ (k : ℝ) := by
      have hmin_last := hinit_min ⟨k - 1, by omega⟩ (by dsimp only; omega)
      by_cases hiso0 : Iso.card = 0
      · have hhas_succ : ∃ v : Q, τ ⟨k - 1, by omega⟩ < v := by
          by_contra hno; push Not at hno
          have : τ ⟨k - 1, by omega⟩ ∈ Iso :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmin_last, hno⟩
          have := Finset.card_pos.mpr ⟨_, this⟩; omega
        have h1 := hnoniso_min (τ ⟨k - 1, by omega⟩) hmin_last hhas_succ
        have hcast : (n : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hn_le_2k
        linarith
      · have hle2 : n + 1 ≤ 2 * k := by omega
        have h1 := hmin_le (τ ⟨k - 1, by omega⟩) hmin_last
        have hcast : (n : ℝ) + 1 ≤ 2 * (k : ℝ) := by exact_mod_cast hle2
        linarith
    -- Now iterate `lem_min_jump_third` from `h_1 ≥ 2` (0-indexed `τ 1`)!
    have hh1_ge2 : (2 : ℝ) ≤ expRank Q (τ ⟨1, by omega⟩) := by
      apply expRank_ge_two_of_min_firstSlot_le_third (hinit_min ⟨1, by omega⟩ (by dsimp only; omega))
      have hle_p : prob Q (fun f : LinExt Q => rank f (τ ⟨1, by omega⟩) = 1) ≤
          probLt Q (τ ⟨1, by omega⟩) (τ ⟨0, by omega⟩) := by
        refine prob_mono fun f hr1 => ?_
        have hpos := rank_pos f (τ ⟨0, by omega⟩)
        have hne : rank f (τ ⟨1, by omega⟩) ≠ rank f (τ ⟨0, by omega⟩) := fun h => by
          have := (rank_eq_rank_iff f _ _).mp h
          have := congrArg Fin.val (τ.injective this); simp at this
        rw [← rank_lt_rank_iff]; omega
      have hcon := (consec_probLt_and_strict_of_le_third hQord hQnb3 (show 0 + 1 < n by omega)).1
      linarith
    have hstep : ∀ j : ℕ, (hj : j + 1 < k) →
        (5 / 4 : ℝ) * expRank Q (τ ⟨j, by omega⟩) + 1 / 3 ≤ expRank Q (τ ⟨j + 1, by omega⟩) := by
      intro j hj
      have hmj1 := hinit_min ⟨j + 1, by omega⟩ hj
      have hmj := hinit_min ⟨j, by omega⟩ (by dsimp only; omega)
      have h1 : ¬ τ ⟨j, by omega⟩ ≤ τ ⟨j + 1, by omega⟩ := fun h => by
        rcases lt_or_eq_of_le h with hlt' | heq
        · exact hmj1 _ hlt'
        · have := congrArg Fin.val (τ.injective heq); simp at this
      have h2 : ¬ τ ⟨j + 1, by omega⟩ ≤ τ ⟨j, by omega⟩ := fun h => by
        rcases lt_or_eq_of_le h with hlt' | heq
        · exact hmj _ hlt'
        · have := congrArg Fin.val (τ.injective heq); simp at this
      have hcon := (consec_probLt_and_strict_of_le_third hQord hQnb3 (show j + 1 < n by omega)).1
      have hjump := lem_min_jump_third h1 h2 hmj1 (le_trans hcon hQnb3)
      linarith
    have hh2 := hstep 1 (by omega)
    have hh3 := hstep 2 (by omega)
    have hh4 := hstep 3 (by omega)
    -- At 0-indexed `4` (= 5th minimum), `expRank Q (τ 4) ≥ 497 / 96 > 5`!
    -- By induction on `d = j - 4`, `expRank Q (τ ⟨4 + d, _⟩) > 5 + d` for all `4 + d < k`!
    have hind : ∀ d : ℕ, (hd : 4 + d < k) →
        (5 : ℝ) + (d : ℝ) < expRank Q (τ ⟨4 + d, by omega⟩) := by
      intro d
      induction d with
      | zero => intro _; push_cast; linarith
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        have hst := hstep (4 + d) (by omega)
        have heq_idx : (⟨4 + (d + 1), by omega⟩ : Fin n) = ⟨4 + d + 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [heq_idx]; push_cast
        have hnn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
        linarith
    have hcontr := hind (k - 5) (by omega)
    have hidx : (⟨4 + (k - 5), by omega⟩ : Fin n) = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hidx] at hcontr
    have hcast : (5 : ℝ) + ((k - 5 : ℕ) : ℝ) = (k : ℝ) := by
      have : 5 + (k - 5) = k := by omega
      exact_mod_cast this
    linarith
  omega

/-- Under height `≤ 2` and `neighborBalance P σ < 1 / 3`, dualizing if necessary yields
    an expected-rank ordered nonchain of cardinality `≤ 8` with the same neighbor balance. -/
theorem thm_height_le_two_reduces_to_le_eight {P : Type*} [Fintype P] [PartialOrder P]
    (_hnc : IsNonchain P) (hh : HasHeightLeTwo P)
    {σ : Fin (Fintype.card P) ≃ P} (hord : IsExpectedRankOrder P σ)
    (hlt : neighborBalance P σ < 1 / 3) :
    Fintype.card P ≤ 8 := by
  classical
  -- Now compare `#non-iso-min` vs `#non-iso-max` and apply `height_le_two_main` to `P` or `Pᵒᵈ`!
  let A := Finset.univ.filter fun x : P => (∀ u : P, ¬ u < x) ∧ ∃ v : P, x < v
  let B := Finset.univ.filter fun x : P => (∀ u : P, ¬ x < u) ∧ ∃ v : P, v < x
  by_cases hAB : B.card ≤ A.card
  · exact height_le_two_main P σ hh hord hlt hAB
  · push Not at hAB
    have hhd : HasHeightLeTwo Pᵒᵈ := fun x y z ⟨hxy, hyz⟩ =>
      hh (OrderDual.ofDual z) (OrderDual.ofDual y) (OrderDual.ofDual x) ⟨hyz, hxy⟩
    have hordd : IsExpectedRankOrder Pᵒᵈ (dualOrder σ) := isExpectedRankOrder_dual hord
    have hltd : neighborBalance Pᵒᵈ (dualOrder σ) < 1 / 3 := by
      rwa [neighborBalance_dual σ]
    have hcard_A : (Finset.univ.filter fun x : Pᵒᵈ => (∀ u : Pᵒᵈ, ¬ u < x) ∧ ∃ v : Pᵒᵈ, x < v).card =
        B.card := by
      refine Finset.card_bij (fun x _ => OrderDual.ofDual x)
        (fun x hx => by
          have hx' := (Finset.mem_filter.mp hx).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun u hu => hx'.1 (OrderDual.toDual u) hu,
            by obtain ⟨v, hxv⟩ := hx'.2; exact ⟨OrderDual.ofDual v, hxv⟩⟩)
        (fun _ _ _ _ h => OrderDual.ofDual.injective h)
        (fun y hy => ⟨OrderDual.toDual y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun u hu => (Finset.mem_filter.mp hy).2.1 (OrderDual.ofDual u) hu,
          by obtain ⟨v, hvy⟩ := (Finset.mem_filter.mp hy).2.2; exact ⟨OrderDual.toDual v, hvy⟩⟩, rfl⟩)
    have hcard_B : (Finset.univ.filter fun x : Pᵒᵈ => (∀ u : Pᵒᵈ, ¬ x < u) ∧ ∃ v : Pᵒᵈ, v < x).card =
        A.card := by
      refine Finset.card_bij (fun x _ => OrderDual.ofDual x)
        (fun x hx => by
          have hx' := (Finset.mem_filter.mp hx).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun u hu => hx'.1 (OrderDual.toDual u) hu,
            by obtain ⟨v, hxv⟩ := hx'.2; exact ⟨OrderDual.ofDual v, hxv⟩⟩)
        (fun _ _ _ _ h => OrderDual.ofDual.injective h)
        (fun y hy => ⟨OrderDual.toDual y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun u hu => (Finset.mem_filter.mp hy).2.1 (OrderDual.ofDual u) hu,
          by obtain ⟨v, hvy⟩ := (Finset.mem_filter.mp hy).2.2; exact ⟨OrderDual.toDual v, hvy⟩⟩, rfl⟩)
    have hres := height_le_two_main Pᵒᵈ (dualOrder σ) hhd hordd hltd (by rw [hcard_A, hcard_B]; omega)
    rwa [Fintype.card_orderDual] at hres

end PosetNeighbors0311
