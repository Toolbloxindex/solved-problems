module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.List
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Sublists
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Tactic

/-!
# Basic Definitions: The Deletion Channel and Channel Symmetry Groups

This file defines the i.i.d. deletion channel over an arbitrary alphabet `α` directly from
Bernoulli deletion masks (matching Pernice 2022, Definition II.3), proves its closed-form
subsequence-count transition law, normalization to a probability distribution, exact support
characterization for `d ∈ (0, 1)`, and defines:
- Pernice's all-length channel group `ChannelGroup d` (Definition II.6),
- Polyanskiy's unrestricted all-length channel group `UnrestrictedChannelGroup d`,
- Fixed-blocklength channel groups `FixedLengthChannelGroup d n` and `FixedLengthLeChannelGroup d n`,
- Support-only symmetry predicates, and
- Canonical symmetries (letterwise permutations, word reversal, and the binary Klein four-group).
-/

@[expose] public section

namespace PerniceBDC

open scoped BigOperators

/-- Fixed-length words of length `n` over an alphabet `α`. -/
abbrev Word (α : Type*) (n : ℕ) := {x : List α // x.length = n}

/-- Words of length at most `n` over an alphabet `α`. -/
abbrev WordLe (α : Type*) (n : ℕ) := {x : List α // x.length ≤ n}

/-- Convert `Word α n` into `WordLe α n`. -/
def Word.toLe {α : Type*} {n : ℕ} (x : Word α n) : WordLe α n :=
  ⟨x.1, le_of_eq x.2⟩

/-- Apply a deletion mask `ω` to `x`: coordinate `i` is deleted when `ω i = true` and
retained when `ω i = false` (matching Pernice 2022, Definition II.3). -/
def deleteBy {α : Type*} (x : List α) (ω : Fin x.length → Bool) : List α :=
  ((List.finRange x.length).filter (fun i => !ω i)).map (fun i => x.get i)

/-- Hamming weight of a deletion mask (number of deleted positions). -/
def maskWeight {n : ℕ} (ω : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => ω i = true)).card

/-- Number of retained positions of a deletion mask. -/
def maskRetained {n : ℕ} (ω : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => ω i = false)).card

/-- Bernoulli(`d`) probability of a deletion mask `ω : Fin n → Bool`. -/
def maskProb (d : ℝ) {n : ℕ} (ω : Fin n → Bool) : ℝ :=
  d ^ maskWeight ω * (1 - d) ^ maskRetained ω

/-- Exact output transition probability `Pr(DC_d(x) = y)` of the i.i.d. deletion channel
with deletion probability `d` on input `x` and output `y`. -/
noncomputable def dcProb {α : Type*} [DecidableEq α] (d : ℝ) (x y : List α) : ℝ :=
  ∑ ω : Fin x.length → Bool, if deleteBy x ω = y then maskProb d ω else 0

/-- Exact binomial coefficient of words: number of occurrences of `y` as a subsequence of `x`. -/
def subseqCount {α : Type*} [DecidableEq α] : List α → List α → ℕ
  | [], [] => 1
  | [], _ :: _ => 0
  | _ :: _, [] => 1
  | a :: xs, b :: ys =>
      subseqCount xs (b :: ys) + if a = b then subseqCount xs ys else 0

lemma maskWeight_add_maskRetained {n : ℕ} (ω : Fin n → Bool) :
    maskWeight ω + maskRetained ω = n := by
  unfold maskWeight maskRetained
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin n => ω i = true))
      (Finset.univ.filter (fun i : Fin n => ω i = false)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    rw [hi1] at hi2
    cases hi2
  rw [← Finset.card_union_of_disjoint hdisj]
  have hunion : Finset.univ.filter (fun i : Fin n => ω i = true) ∪
      Finset.univ.filter (fun i : Fin n => ω i = false) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases ω i <;> simp
  rw [hunion, Finset.card_univ, Fintype.card_fin]

lemma deleteBy_nil {α : Type*} (ω : Fin ([] : List α).length → Bool) :
    deleteBy [] ω = [] := rfl

lemma deleteBy_cons {α : Type*} (a : α) (xs : List α)
    (ω : Fin (a :: xs).length → Bool) :
    deleteBy (a :: xs) ω =
      if ω 0 then deleteBy xs (fun i => ω i.succ)
      else a :: deleteBy xs (fun i => ω i.succ) := by
  unfold deleteBy
  change ((List.finRange (xs.length + 1)).filter (fun i => !ω i)).map (fun i => (a :: xs).get i) = _
  rw [List.finRange_succ, List.filter_cons]
  cases h0 : ω 0 with
  | true =>
    simp [List.filter_map, List.map_map, Function.comp_def]
  | false =>
    simp [List.filter_map, List.map_map, Function.comp_def]

lemma deleteBy_length {α : Type*} (x : List α) (ω : Fin x.length → Bool) :
    (deleteBy x ω).length = maskRetained ω := by
  induction x with
  | nil =>
    simp [deleteBy, maskRetained]
  | cons a xs ih =>
    rw [deleteBy_cons]
    have hsplit : maskRetained ω =
        (if ω 0 = false then 1 else 0) + maskRetained (fun i : Fin xs.length => ω i.succ) := by
      unfold maskRetained
      rw [Finset.card_filter, Finset.card_filter]
      exact Fin.sum_univ_succ (fun i : Fin (xs.length + 1) => if ω i = false then 1 else 0)
    rw [hsplit]
    cases h0 : ω 0 with
    | true =>
      simp [ih]
    | false =>
      simp [ih, Nat.add_comm]

lemma deleteBy_sublist {α : Type*} (x : List α) (ω : Fin x.length → Bool) :
    List.Sublist (deleteBy x ω) x := by
  induction x with
  | nil =>
    simp [deleteBy]
  | cons a xs ih =>
    rw [deleteBy_cons]
    cases h0 : ω 0 with
    | true =>
      simp only [ite_true]
      exact List.Sublist.cons a (ih _)
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact List.Sublist.cons_cons a (ih _)

lemma exists_deleteBy_of_sublist {α : Type*} {x y : List α} (h : List.Sublist y x) :
    ∃ ω : Fin x.length → Bool, deleteBy x ω = y := by
  induction h with
  | slnil =>
    exact ⟨Fin.elim0, rfl⟩
  | @cons l₁ l₂ a _ ih =>
    rcases ih with ⟨ω, hω⟩
    refine ⟨Fin.cons true ω, ?_⟩
    rw [deleteBy_cons]
    simpa using hω
  | @cons_cons l₁ l₂ a _ ih =>
    rcases ih with ⟨ω, hω⟩
    refine ⟨Fin.cons false ω, ?_⟩
    rw [deleteBy_cons]
    simpa using hω

lemma maskProb_eq_of_deleteBy {α : Type*} (d : ℝ) (x : List α) (ω : Fin x.length → Bool) :
    maskProb d ω = d ^ (x.length - (deleteBy x ω).length) * (1 - d) ^ (deleteBy x ω).length := by
  unfold maskProb
  have hlen := deleteBy_length x ω
  have hsum := maskWeight_add_maskRetained ω
  have hw : maskWeight ω = x.length - (deleteBy x ω).length := by omega
  rw [hw, hlen]

lemma card_deleteBy_eq_subseqCount {α : Type*} [DecidableEq α] (x y : List α) :
    (Finset.univ.filter (fun ω : Fin x.length → Bool => deleteBy x ω = y)).card =
      subseqCount x y := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil =>
      simp [deleteBy, subseqCount]
    | cons b ys =>
      simp [deleteBy, subseqCount]
  | cons a xs ih =>
    -- Split `ω : Fin (xs.length + 1) → Bool` via `Fin.consEquiv`
    let e : Bool × (Fin xs.length → Bool) ≃ (Fin (a :: xs).length → Bool) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun ω => (ω 0, fun i => ω i.succ)
        left_inv := fun ⟨b, f⟩ => by
          ext
          · simp
          · simp
        right_inv := fun ω => by
          ext i
          cases i using Fin.cases with
          | zero => simp
          | succ j => simp }
    have hcard :
        (Finset.univ.filter (fun ω : Fin (a :: xs).length → Bool => deleteBy (a :: xs) ω = y)).card =
        (Finset.univ.filter (fun p : Bool × (Fin xs.length → Bool) =>
          deleteBy (a :: xs) (e p) = y)).card := by
      refine Finset.card_bij (fun ω _ => e.symm ω) ?_ ?_ ?_
      · intro ω hω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
        simpa [e.apply_symm_apply] using hω
      · intro ω₁ _ ω₂ _ h
        exact e.symm.injective h
      · intro p hp
        refine ⟨e p, ?_, e.symm_apply_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
    rw [hcard]
    -- Compute the filtered card on `Bool × (Fin xs.length → Bool)` by summing over `b : Bool`
    have hsplit :
        (Finset.univ.filter (fun p : Bool × (Fin xs.length → Bool) =>
          deleteBy (a :: xs) (e p) = y)).card =
        (Finset.univ.filter (fun f : Fin xs.length → Bool =>
          deleteBy xs f = y)).card +
        (Finset.univ.filter (fun f : Fin xs.length → Bool =>
          a :: deleteBy xs f = y)).card := by
      have hsum : ∀ (P : Bool × (Fin xs.length → Bool) → Prop) [DecidablePred P],
          (Finset.univ.filter P).card =
            (Finset.univ.filter (fun f => P (true, f))).card +
            (Finset.univ.filter (fun f => P (false, f))).card := by
        intro P _
        simp only [Finset.card_filter]
        rw [Fintype.sum_prod_type, Fintype.sum_bool]
      rw [hsum]
      congr 1
      · congr 1; ext f
        simp [e, deleteBy_cons]
      · congr 1; ext f
        simp [e, deleteBy_cons]
    rw [hsplit]
    cases y with
    | nil =>
      simp only [subseqCount, ih []]
      have hzero : (Finset.univ.filter (fun f : Fin xs.length → Bool =>
          a :: deleteBy xs f = [])).card = 0 := by
        simp
      rw [hzero, Nat.add_zero]
      cases xs <;> simp [subseqCount]
    | cons b ys =>
      simp only [subseqCount, ih (b :: ys)]
      by_cases hab : a = b
      · subst hab
        simp [ih ys]
      · simp [hab]

lemma dcProb_eq_subseqCount_mul {α : Type*} [DecidableEq α] (d : ℝ) (x y : List α) :
    dcProb d x y =
      (subseqCount x y : ℝ) * d ^ (x.length - y.length) * (1 - d) ^ y.length := by
  unfold dcProb
  have hrew : ∀ ω : Fin x.length → Bool,
      (if deleteBy x ω = y then maskProb d ω else 0) =
      (if deleteBy x ω = y then d ^ (x.length - y.length) * (1 - d) ^ y.length else 0) := by
    intro ω
    split_ifs with h
    · rw [maskProb_eq_of_deleteBy, h]
    · rfl
  simp_rw [hrew]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_deleteBy_eq_subseqCount]
  ring

lemma subseqCount_pos_iff_sublist {α : Type*} [DecidableEq α] (x y : List α) :
    0 < subseqCount x y ↔ List.Sublist y x := by
  rw [← card_deleteBy_eq_subseqCount, Finset.card_pos]
  constructor
  · rintro ⟨ω, hω⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
    rw [← hω]
    exact deleteBy_sublist x ω
  · intro h
    rcases exists_deleteBy_of_sublist h with ⟨ω, hω⟩
    exact ⟨ω, by simp [hω]⟩

lemma dcProb_pos_iff_sublist {α : Type*} [DecidableEq α] {d : ℝ}
    (hd0 : 0 < d) (hd1 : d < 1) (x y : List α) :
    0 < dcProb d x y ↔ List.Sublist y x := by
  rw [dcProb_eq_subseqCount_mul]
  have h1 : 0 < d ^ (x.length - y.length) := pow_pos hd0 _
  have h2 : 0 < (1 - d) ^ y.length := pow_pos (sub_pos.mpr hd1) _
  have h12 : 0 < d ^ (x.length - y.length) * (1 - d) ^ y.length := mul_pos h1 h2
  rw [mul_assoc]
  constructor
  · intro h
    have hc : 0 < (subseqCount x y : ℝ) := by nlinarith
    exact (subseqCount_pos_iff_sublist x y).mp (Nat.cast_pos.mp hc)
  · intro h
    have hc : 0 < (subseqCount x y : ℝ) :=
      Nat.cast_pos.mpr ((subseqCount_pos_iff_sublist x y).mpr h)
    exact mul_pos hc h12

lemma dcProb_eq_zero_of_not_sublist {α : Type*} [DecidableEq α] (d : ℝ)
    {x y : List α} (h : ¬ List.Sublist y x) : dcProb d x y = 0 := by
  rw [dcProb_eq_subseqCount_mul]
  have hc : subseqCount x y = 0 := by
    by_contra hne
    exact h ((subseqCount_pos_iff_sublist x y).mp (Nat.pos_of_ne_zero hne))
  simp [hc]

lemma dcProb_nonneg {α : Type*} [DecidableEq α] {d : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (x y : List α) : 0 ≤ dcProb d x y := by
  rw [dcProb_eq_subseqCount_mul]
  have h1 : 0 ≤ (subseqCount x y : ℝ) := Nat.cast_nonneg _
  have h2 : 0 ≤ d ^ (x.length - y.length) := pow_nonneg hd0 _
  have h3 : 0 ≤ (1 - d) ^ y.length := pow_nonneg (sub_nonneg.mpr hd1) _
  exact mul_nonneg (mul_nonneg h1 h2) h3

lemma sum_maskProb_eq_one (d : ℝ) (n : ℕ) :
    ∑ ω : Fin n → Bool, maskProb d ω = 1 := by
  have hprod : ∀ ω : Fin n → Bool,
      maskProb d ω = ∏ i : Fin n, if ω i then d else (1 - d) := by
    intro ω
    unfold maskProb maskWeight maskRetained
    have hsplit : (∏ i : Fin n, if ω i then d else (1 - d)) =
        (∏ i ∈ Finset.univ.filter (fun i : Fin n => ω i = true), d) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin n => ω i = false), (1 - d)) := by
      have hdisj : Disjoint (Finset.univ.filter (fun i : Fin n => ω i = true))
          (Finset.univ.filter (fun i : Fin n => ω i = false)) := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        rw [h1] at h2; cases h2
      have hunion : Finset.univ.filter (fun i : Fin n => ω i = true) ∪
          Finset.univ.filter (fun i : Fin n => ω i = false) = Finset.univ := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases ω i <;> simp
      conv_lhs => rw [← hunion, Finset.prod_union hdisj]
      congr 1
      · refine Finset.prod_congr rfl (fun i hi => ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp [hi]
      · refine Finset.prod_congr rfl (fun i hi => ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp [hi]
    rw [hsplit, Finset.prod_const, Finset.prod_const]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => if b then d else (1 - d))]
  simp

lemma dcProb_sum_eq_one {α : Type*} [Fintype α] [DecidableEq α] (d : ℝ) (x : List α)
    [Fintype (WordLe α x.length)] :
    ∑ y : WordLe α x.length, dcProb d x y.1 = 1 := by
  unfold dcProb
  rw [Finset.sum_comm]
  have hinner : ∀ ω : Fin x.length → Bool,
      (∑ y : WordLe α x.length, if deleteBy x ω = y.1 then maskProb d ω else 0) = maskProb d ω := by
    intro ω
    have hlen : (deleteBy x ω).length ≤ x.length := (deleteBy_sublist x ω).length_le
    let y0 : WordLe α x.length := ⟨deleteBy x ω, hlen⟩
    rw [Finset.sum_eq_single y0]
    · simp [y0]
    · intro y _ hy
      have hne : deleteBy x ω ≠ y.1 := fun h => hy (Subtype.ext h.symm)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ y0) h
  simp_rw [hinner]
  exact sum_maskProb_eq_one d x.length

/-! ### Invariance of `subseqCount` and `dcProb` under letterwise permutations and reversal -/

lemma subseqCount_map_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (x y : List α) :
    subseqCount (x.map f) (y.map f) = subseqCount x y := by
  induction x generalizing y with
  | nil =>
    cases y <;> simp [subseqCount]
  | cons a xs ih =>
    cases y with
    | nil =>
      simp [subseqCount]
    | cons b ys =>
      simp only [List.map_cons, subseqCount]
      have h1 := ih (b :: ys)
      rw [List.map_cons] at h1
      rw [h1, ih ys]
      by_cases hab : a = b
      · subst hab; simp
      · have hne : f a ≠ f b := fun h => hab (hf h)
        simp [hab, hne]

lemma dcProb_map_perm {α : Type*} [DecidableEq α] (d : ℝ) (σ : Equiv.Perm α) (x y : List α) :
    dcProb d (x.map σ) (y.map σ) = dcProb d x y := by
  rw [dcProb_eq_subseqCount_mul, dcProb_eq_subseqCount_mul,
    subseqCount_map_injective σ.injective, List.length_map, List.length_map]

lemma subseqCount_nil_right {α : Type*} [DecidableEq α] (x : List α) :
    subseqCount x [] = 1 := by
  cases x <;> rfl

lemma subseqCount_nil_left_cons {α : Type*} [DecidableEq α] (b : α) (ys : List α) :
    subseqCount [] (b :: ys) = 0 := rfl

lemma subseqCount_append_singleton {α : Type*} [DecidableEq α]
    (x y : List α) (a b : α) :
    subseqCount (x ++ [a]) (y ++ [b]) =
      subseqCount x (y ++ [b]) + if a = b then subseqCount x y else 0 := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil =>
      simp [subseqCount]
    | cons c ys =>
      have hne : ys ++ [b] ≠ [] := List.append_ne_nil_of_right_ne_nil ys (List.cons_ne_nil b [])
      cases hys : ys ++ [b] with
      | nil => exact absurd hys hne
      | cons d zs =>
        simp [subseqCount, hys]
  | cons c xs ih =>
    cases y with
    | nil =>
      simp only [List.cons_append, List.nil_append, subseqCount, subseqCount_nil_right]
      have hih := ih []
      simp only [List.nil_append, subseqCount_nil_right] at hih
      rw [hih]
      omega
    | cons d ys =>
      simp only [List.cons_append, subseqCount]
      have h1 := ih (d :: ys)
      simp only [List.cons_append] at h1
      rw [h1, ih ys]
      split_ifs <;> omega

lemma subseqCount_reverse {α : Type*} [DecidableEq α] (x y : List α) :
    subseqCount x.reverse y.reverse = subseqCount x y := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => rfl
    | cons b ys =>
      simp only [List.reverse_nil, List.reverse_cons]
      cases h : ys.reverse ++ [b] with
      | nil => exact absurd h (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
      | cons _ _ => rfl
  | cons a xs ih =>
    cases y with
    | nil =>
      simp [subseqCount_nil_right]
    | cons b ys =>
      simp only [List.reverse_cons, subseqCount]
      have h1 := ih (b :: ys)
      rw [List.reverse_cons] at h1
      rw [subseqCount_append_singleton, h1, ih ys]

lemma dcProb_reverse {α : Type*} [DecidableEq α] (d : ℝ) (x y : List α) :
    dcProb d x.reverse y.reverse = dcProb d x y := by
  rw [dcProb_eq_subseqCount_mul, dcProb_eq_subseqCount_mul,
    subseqCount_reverse, List.length_reverse, List.length_reverse]

/-! ### Channel Symmetry Definitions (Pernice 2022, Definitions II.6 and II.8, plus Fixed-Length) -/

/-- Pernice (2022) Definition II.6: the all-length channel group predicate for `DC_d`,
requiring `g ∈ Aut(α*)` to preserve string lengths and possess `h ∈ Aut(α*)` with
`(h ∘ DC_d ∘ g)(x) =^d DC_d(x)` for all `x ∈ α*`. -/
def IsChannelSymmetry {α : Type*} [DecidableEq α] (d : ℝ)
    (g : Equiv.Perm (List α)) : Prop :=
  (∀ x : List α, (g x).length = x.length) ∧
  ∃ h : Equiv.Perm (List α), ∀ x y : List α, dcProb d (g x) (h.symm y) = dcProb d x y

/-- Polyanskiy's unrestricted all-length channel symmetry predicate for `DC_d`:
same as `IsChannelSymmetry`, without assuming length preservation on `g`. -/
def IsUnrestrictedChannelSymmetry {α : Type*} [DecidableEq α] (d : ℝ)
    (g : Equiv.Perm (List α)) : Prop :=
  ∃ h : Equiv.Perm (List α), ∀ x y : List α, dcProb d (g x) (h.symm y) = dcProb d x y

/-- Fixed-blocklength channel symmetry predicate at blocklength `n` with output automorphism
`h ∈ Aut(α*)` (not assumed to preserve output lengths). -/
def IsFixedLengthChannelSymmetry {α : Type*} [DecidableEq α] (d : ℝ) (n : ℕ)
    (g : Equiv.Perm (Word α n)) : Prop :=
  ∃ h : Equiv.Perm (List α), ∀ (x : Word α n) (y : List α),
    dcProb d (g x).1 (h.symm y) = dcProb d x.1 y

/-- Fixed-blocklength channel symmetry predicate at blocklength `n` with output automorphism
`h ∈ Aut(α^{≤ n})` (not assumed to preserve output lengths). -/
def IsFixedLengthLeChannelSymmetry {α : Type*} [DecidableEq α] (d : ℝ) (n : ℕ)
    (g : Equiv.Perm (Word α n)) : Prop :=
  ∃ h : Equiv.Perm (WordLe α n), ∀ (x : Word α n) (y : WordLe α n),
    dcProb d (g x).1 (h.symm y).1 = dcProb d x.1 y.1

/-- Support-only all-length symmetry: `g ∈ Aut(α*)` admitting `h ∈ Aut(α*)` such that
`h(supp(DC_d(g(x)))) = supp(DC_d(x))` for every `x ∈ α*`. -/
def IsSupportSymmetry {α : Type*} (g : Equiv.Perm (List α)) : Prop :=
  ∃ h : Equiv.Perm (List α), ∀ x y : List α, List.Sublist y x ↔ List.Sublist (h.symm y) (g x)

/-- Support-only fixed-blocklength symmetry at length `n`: `g ∈ Aut(α^n)` admitting
`h ∈ Aut(α*)` with `h(supp(DC_d(g(x)))) = supp(DC_d(x))` for every `x ∈ α^n`. -/
def IsFixedLengthSupportSymmetry {α : Type*} (n : ℕ)
    (g : Equiv.Perm (Word α n)) : Prop :=
  ∃ h : Equiv.Perm (List α), ∀ (x : Word α n) (y : List α),
    List.Sublist y x.1 ↔ List.Sublist (h.symm y) (g x).1

/-- Pernice (2022) Lemma II.9: the all-length channel group `G_{DC_d}` as a subgroup of
`Equiv.Perm (List α)`. -/
def ChannelGroup {α : Type*} [DecidableEq α] (d : ℝ) :
    Subgroup (Equiv.Perm (List α)) where
  carrier := {g | IsChannelSymmetry d g}
  one_mem' := ⟨fun _ => rfl, ⟨1, fun _ _ => rfl⟩⟩
  mul_mem' {_g₁ g₂} := fun ⟨hlen₁, h₁, hh₁⟩ ⟨hlen₂, h₂, hh₂⟩ =>
    ⟨fun x => (hlen₁ (g₂ x)).trans (hlen₂ x),
      ⟨h₂ * h₁, fun x y => (hh₁ (g₂ x) (h₂.symm y)).trans (hh₂ x y)⟩⟩
  inv_mem' {g} := fun ⟨hlen, h, hh⟩ =>
    ⟨fun x => (hlen (g.symm x)).symm.trans (congrArg List.length (g.apply_symm_apply x)),
      ⟨h.symm, fun x y =>
        (hh (g.symm x) (h y)).symm.trans
          (congr (congrArg (dcProb d) (g.apply_symm_apply x)) (h.symm_apply_apply y))⟩⟩

/-- Polyanskiy's unrestricted all-length channel group `G^{Poly}_{DC_d}` as a subgroup of
`Equiv.Perm (List α)`. -/
def UnrestrictedChannelGroup {α : Type*} [DecidableEq α] (d : ℝ) :
    Subgroup (Equiv.Perm (List α)) where
  carrier := {g | IsUnrestrictedChannelSymmetry d g}
  one_mem' := ⟨1, fun _ _ => rfl⟩
  mul_mem' {_g₁ g₂} := fun ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ =>
    ⟨h₂ * h₁, fun x y => (hh₁ (g₂ x) (h₂.symm y)).trans (hh₂ x y)⟩
  inv_mem' {g} := fun ⟨h, hh⟩ =>
    ⟨h.symm, fun x y =>
      (hh (g.symm x) (h y)).symm.trans
        (congr (congrArg (dcProb d) (g.apply_symm_apply x)) (h.symm_apply_apply y))⟩

/-- Fixed-blocklength channel group `G_{DC_d, n}` as a subgroup of `Equiv.Perm (Word α n)`. -/
def FixedLengthChannelGroup {α : Type*} [DecidableEq α] (d : ℝ) (n : ℕ) :
    Subgroup (Equiv.Perm (Word α n)) where
  carrier := {g | IsFixedLengthChannelSymmetry d n g}
  one_mem' := ⟨1, fun _ _ => rfl⟩
  mul_mem' {_g₁ g₂} := fun ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ =>
    ⟨h₂ * h₁, fun x y => (hh₁ (g₂ x) (h₂.symm y)).trans (hh₂ x y)⟩
  inv_mem' {g} := fun ⟨h, hh⟩ =>
    ⟨h.symm, fun x y =>
      (hh (g.symm x) (h y)).symm.trans
        (congr (congrArg (fun z : Word α n => dcProb d z.1) (g.apply_symm_apply x))
          (h.symm_apply_apply y))⟩

/-- Fixed-blocklength channel group with output automorphisms on `WordLe α n`. -/
def FixedLengthLeChannelGroup {α : Type*} [DecidableEq α] (d : ℝ) (n : ℕ) :
    Subgroup (Equiv.Perm (Word α n)) where
  carrier := {g | IsFixedLengthLeChannelSymmetry d n g}
  one_mem' := ⟨1, fun _ _ => rfl⟩
  mul_mem' := by
    rintro g₁ g₂ ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩
    refine ⟨h₂ * h₁, fun x y => ?_⟩
    change dcProb d (g₁ (g₂ x)).1 (h₁.symm (h₂.symm y)).1 = dcProb d x.1 y.1
    rw [hh₁ (g₂ x) (h₂.symm y), hh₂ x y]
  inv_mem' := by
    rintro g ⟨h, hh⟩
    refine ⟨h.symm, fun x y => ?_⟩
    have := hh (g.symm x) (h y)
    simpa using this.symm

/-- Restriction of a length-preserving permutation `g ∈ Equiv.Perm (List α)` to `Word α n`
(Pernice 2022, Definition II.8). -/
def restrictPerm {α : Type*} (n : ℕ) (g : Equiv.Perm (List α))
    (hlen : ∀ x, (g x).length = x.length) : Equiv.Perm (Word α n) where
  toFun x := ⟨g x.1, (hlen x.1).trans x.2⟩
  invFun x := ⟨g.symm x.1,
    (hlen (g.symm x.1)).symm.trans ((congrArg List.length (g.apply_symm_apply x.1)).trans x.2)⟩
  left_inv x := Subtype.ext (g.symm_apply_apply x.1)
  right_inv x := Subtype.ext (g.apply_symm_apply x.1)

/-! ### Canonical Symmetries: Letterwise Permutations, Reversal, and Binary `V_4` -/

/-- Letterwise permutation `x ↦ x.map σ` on `List α`. -/
def mapWordPerm {α : Type*} (σ : Equiv.Perm α) : Equiv.Perm (List α) where
  toFun x := x.map σ
  invFun x := x.map σ.symm
  left_inv x := (List.map_map).trans
    ((List.map_congr_left fun a _ => σ.symm_apply_apply a).trans (List.map_id x))
  right_inv x := (List.map_map).trans
    ((List.map_congr_left fun a _ => σ.apply_symm_apply a).trans (List.map_id x))

/-- Word reversal `x ↦ x.reverse` on `List α`. -/
def revWordPerm {α : Type*} : Equiv.Perm (List α) where
  toFun := List.reverse
  invFun := List.reverse
  left_inv := List.reverse_reverse
  right_inv := List.reverse_reverse

/-- Canonical `q`-ary symmetry indexed by `(σ, r) ∈ Equiv.Perm α × Bool`:
letterwise `σ`, optionally followed by reversal when `r = true`. -/
def qaryCanonical {α : Type*} (σ : Equiv.Perm α) (r : Bool) : Equiv.Perm (List α) :=
  if r then revWordPerm * mapWordPerm σ else mapWordPerm σ

lemma qaryCanonical_apply {α : Type*} (σ : Equiv.Perm α) (r : Bool) (x : List α) :
    qaryCanonical σ r x = if r then (x.map σ).reverse else x.map σ := by
  cases r <;> rfl

lemma qaryCanonical_length {α : Type*} (σ : Equiv.Perm α) (r : Bool) (x : List α) :
    (qaryCanonical σ r x).length = x.length :=
  Bool.casesOn (motive := fun r => (qaryCanonical σ r x).length = x.length) r
    (List.length_map _)
    ((List.length_reverse).trans (List.length_map _))

/-- Restriction of `qaryCanonical σ r` to fixed blocklength `Word α n`. -/
def qaryCanonicalRestrict {α : Type*} (n : ℕ) (σ : Equiv.Perm α) (r : Bool) :
    Equiv.Perm (Word α n) :=
  restrictPerm n (qaryCanonical σ r) (qaryCanonical_length σ r)

/-- Bit flip permutation on `Bool`. -/
def boolFlip : Equiv.Perm Bool where
  toFun := (!·)
  invFun := (!·)
  left_inv := Bool.not_not
  right_inv := Bool.not_not

/-- Canonical binary symmetry indexed by `(f, r) ∈ Bool × Bool` (Klein four-group `V_4`):
bit-flip if `f = true`, reversal if `r = true`. -/
def bdcCanonical (f r : Bool) : Equiv.Perm (List Bool) :=
  qaryCanonical (if f then boolFlip else 1) r

lemma bdcCanonical_length (f r : Bool) (x : List Bool) :
    (bdcCanonical f r x).length = x.length :=
  qaryCanonical_length _ r x

/-- Restriction of `bdcCanonical f r` to `Word Bool n`. -/
def bdcCanonicalRestrict (n : ℕ) (f r : Bool) : Equiv.Perm (Word Bool n) :=
  restrictPerm n (bdcCanonical f r) (bdcCanonical_length f r)

lemma mapWordPerm_mem_channelGroup {α : Type*} [DecidableEq α] (d : ℝ) (σ : Equiv.Perm α) :
    mapWordPerm σ ∈ ChannelGroup d := by
  refine ⟨fun x => List.length_map _, ⟨(mapWordPerm σ).symm, fun x y => ?_⟩⟩
  change dcProb d (x.map σ) (y.map σ) = dcProb d x y
  exact dcProb_map_perm d σ x y

lemma revWordPerm_mem_channelGroup {α : Type*} [DecidableEq α] (d : ℝ) :
    (revWordPerm : Equiv.Perm (List α)) ∈ ChannelGroup d := by
  refine ⟨fun x => List.length_reverse, ⟨revWordPerm, fun x y => ?_⟩⟩
  change dcProb d x.reverse y.reverse = dcProb d x y
  exact dcProb_reverse d x y

lemma qaryCanonical_mem_channelGroup {α : Type*} [DecidableEq α] (d : ℝ)
    (σ : Equiv.Perm α) (r : Bool) :
    qaryCanonical σ r ∈ ChannelGroup d := by
  unfold qaryCanonical
  cases r
  · exact mapWordPerm_mem_channelGroup d σ
  · exact (ChannelGroup (α := α) d).mul_mem (revWordPerm_mem_channelGroup d)
      (mapWordPerm_mem_channelGroup d σ)

lemma bdcCanonical_mem_channelGroup (d : ℝ) (f r : Bool) :
    bdcCanonical f r ∈ ChannelGroup d :=
  qaryCanonical_mem_channelGroup d _ r

lemma channelGroup_le_unrestricted {α : Type*} [DecidableEq α] (d : ℝ) :
    ChannelGroup (α := α) d ≤ UnrestrictedChannelGroup (α := α) d :=
  fun _ hg => hg.2

lemma restrictPerm_mem_fixedLengthChannelGroup {α : Type*} [DecidableEq α]
    (d : ℝ) (n : ℕ) {g : Equiv.Perm (List α)} (hg : g ∈ ChannelGroup d) :
    restrictPerm n g hg.1 ∈ FixedLengthChannelGroup d n := by
  rcases hg with ⟨hlen, h, hh⟩
  exact ⟨h, fun x y => hh x.1 y⟩

lemma qaryCanonicalRestrict_mem_fixedLengthChannelGroup {α : Type*} [DecidableEq α]
    (d : ℝ) (n : ℕ) (σ : Equiv.Perm α) (r : Bool) :
    qaryCanonicalRestrict n σ r ∈ FixedLengthChannelGroup d n :=
  restrictPerm_mem_fixedLengthChannelGroup d n (qaryCanonical_mem_channelGroup d σ r)

lemma bdcCanonicalRestrict_mem_fixedLengthChannelGroup (d : ℝ) (n : ℕ) (f r : Bool) :
    bdcCanonicalRestrict n f r ∈ FixedLengthChannelGroup d n :=
  qaryCanonicalRestrict_mem_fixedLengthChannelGroup d n _ r

end PerniceBDC
