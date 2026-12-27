module

public import DAdderioDyck.PermStats
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Inversion-Set-Preserving Sign-Reversing Involution on Unimodal Permutations

This module formalizes Proposition 3.2 and the main cancellation step in the proof of Theorem 1
(Conjecture 11.4):
- Elementary cyclic-shift permutations `cycleLeft` and `cycleRight` on `Fin m` and their embedding
  into `Equiv.Perm (Fin n)` inside a single block of a composition `α`;
- The single-block involution `phiSegPerm` / `phiSeg` on `G`-unimodal words for any naturally
  labelled co-comparability graph `G = Inc(P)` (`IsCoComp G`), proving:
  (i) fixed points equal `IsAdmissibleSeg G`,
  (ii) descent count changes by `±1` on non-fixed points,
  (iii) exact preservation of the `G`-inversion set `invSetTilde`;
- The lifted involution `PhiPerm G α` acting on the first non-admissible segment of `σ`;
- Theorem `sum_unimodal_sign_eq_card_N`:
  `∑ σ ∈ A_{G, S, α}, (-1)^|(desTilde G σ) \ cset α| = #{σ ∈ N_{G, α} | CoInv_G(σ⁻¹) = S}`.
-/

@[expose] public section

namespace DAdderioDyck

/-! ## Elementary Block-Shift Cycles on `Fin m` -/

/-- Helper forward map for `cycleLeft`. -/
def cycleLeftFn {m : ℕ} (k r : ℕ) (hr : r < m) (i : Fin m) : Fin m :=
  if i.val < k then i
  else if i.val = k then ⟨r, hr⟩
  else if i.val ≤ r then ⟨i.val - 1, by have := i.isLt; omega⟩
  else i

/-- Helper inverse map for `cycleLeft`. -/
def cycleRightFn {m : ℕ} (k r : ℕ) (hkr : k < r) (hr : r < m) (i : Fin m) : Fin m :=
  if i.val < k then i
  else if h : i.val < r then ⟨i.val + 1, by omega⟩
  else if i.val = r then ⟨k, lt_trans hkr hr⟩
  else i

lemma cycleLeftFn_val {m : ℕ} (k r : ℕ) (hr : r < m) (i : Fin m) :
    (cycleLeftFn k r hr i).val =
      if i.val < k then i.val
      else if i.val = k then r
      else if i.val ≤ r then i.val - 1
      else i.val := by
  unfold cycleLeftFn
  split_ifs <;> rfl

lemma cycleRightFn_val {m : ℕ} (k r : ℕ) (hkr : k < r) (hr : r < m) (i : Fin m) :
    (cycleRightFn k r hkr hr i).val =
      if i.val < k then i.val
      else if i.val < r then i.val + 1
      else if i.val = r then k
      else i.val := by
  unfold cycleRightFn
  split_ifs <;> rfl

/-- Clean cyclic permutation on `Fin m` pulling position `r` left to position `k` (`k < r < m`). -/
def cycleLeft {m : ℕ} (k r : ℕ) (hkr : k < r) (hr : r < m) : Equiv.Perm (Fin m) where
  toFun := cycleLeftFn k r hr
  invFun := cycleRightFn k r hkr hr
  left_inv i := by
    ext
    rw [cycleRightFn_val, cycleLeftFn_val]
    split_ifs <;> omega
  right_inv i := by
    ext
    rw [cycleLeftFn_val, cycleRightFn_val]
    split_ifs <;> omega

/-- Cyclic permutation pushing position `k` right to position `r` (`k < r < m`):
literally the inverse of `cycleLeft k r hkr hr`. -/
def cycleRight {m : ℕ} (k r : ℕ) (hkr : k < r) (hr : r < m) : Equiv.Perm (Fin m) :=
  (cycleLeft k r hkr hr).symm

lemma cycleLeft_apply_val {m : ℕ} (k r : ℕ) (hkr : k < r) (hr : r < m) (i : Fin m) :
    (cycleLeft k r hkr hr i).val =
      if i.val < k then i.val
      else if i.val = k then r
      else if i.val ≤ r then i.val - 1
      else i.val :=
  cycleLeftFn_val k r hr i

lemma cycleRight_apply_val {m : ℕ} (k r : ℕ) (hkr : k < r) (hr : r < m) (i : Fin m) :
    (cycleRight k r hkr hr i).val =
      if i.val < k then i.val
      else if i.val < r then i.val + 1
      else if i.val = r then k
      else i.val :=
  cycleRightFn_val k r hkr hr i

@[simp]
lemma cycleRight_mul_cycleLeft {m : ℕ} (k r : ℕ) (hkr : k < r) (hr : r < m) :
    cycleLeft k r hkr hr * cycleRight k r hkr hr = 1 :=
  mul_inv_cancel _

@[simp]
lemma cycleLeft_mul_cycleRight {m : ℕ} (k r : ℕ) (hkr : k < r) (hr : r < m) :
    cycleRight k r hkr hr * cycleLeft k r hkr hr = 1 :=
  inv_mul_cancel _

/-- Apply a permutation `τ : Equiv.Perm (Fin w.length)` to rearrange the entries of a list `w`. -/
def permuteList {α : Type*} (w : List α) (τ : Equiv.Perm (Fin w.length)) : List α :=
  List.ofFn (fun i : Fin w.length => w[(τ i).val])

@[simp]
lemma permuteList_length {α : Type*} (w : List α) (τ : Equiv.Perm (Fin w.length)) :
    (permuteList w τ).length = w.length := by
  simp [permuteList]

lemma permuteList_getElem {α : Type*} (w : List α) (τ : Equiv.Perm (Fin w.length))
    (i : ℕ) (hi : i < (permuteList w τ).length) :
    (permuteList w τ)[i] = w[(τ ⟨i, by simpa using hi⟩).val] := by
  simp [permuteList]

lemma permuteList_one {α : Type*} (w : List α) : permuteList w 1 = w := by
  refine List.ext_getElem (by simp) (fun i hi1 hi2 => ?_)
  simp [permuteList]

lemma permuteList_comp {α : Type*} (w : List α)
    (τ₁ : Equiv.Perm (Fin w.length))
    (τ₂ : Equiv.Perm (Fin (permuteList w τ₁).length))
    (τ : Equiv.Perm (Fin w.length))
    (h : ∀ i : Fin w.length, (τ₁ ⟨(τ₂ ⟨i.val, by simp [i.isLt]⟩).val,
      by have := (τ₂ ⟨i.val, by simp [i.isLt]⟩).isLt; simp_all⟩).val = (τ i).val) :
    permuteList (permuteList w τ₁) τ₂ = permuteList w τ := by
  refine List.ext_getElem (by simp) (fun i hi1 hi2 => ?_)
  simp only [permuteList, List.getElem_ofFn]
  congr 1
  exact h ⟨i, by simpa using hi2⟩

/-! ## Single-Block Descent Count, Candidate Set `L(w)`, and Involution (Proposition 3.2) -/

/-- The `G`-descent index set of a segment `w`. -/
def desTildeSeg {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj] (w : List (Fin n)) :
    Finset ℕ :=
  (Finset.range (w.length - 1)).filter (fun i =>
    if hi : i + 1 < w.length then ltP G w[i + 1] w[i] else False)

lemma mem_desTildeSeg_iff {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj]
    (w : List (Fin n)) (i : ℕ) :
    i ∈ desTildeSeg G w ↔ ∃ hi : i + 1 < w.length, ltP G w[i + 1] w[i] := by
  unfold desTildeSeg
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hlt, hd⟩
    have hi : i + 1 < w.length := by omega
    rw [dite_eq_left hi] at hd
    exact ⟨hi, hd⟩
  · rintro ⟨hi, hd⟩
    refine ⟨by omega, ?_⟩
    rw [dite_eq_left hi]
    exact hd

/-- The valley index `k := |desTildeSeg G w|` of a unimodal segment `w`. -/
def valleyIdx {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj] (w : List (Fin n)) : ℕ :=
  (desTildeSeg G w).card

/-- For a unimodal word `w`, `desTildeSeg G w = Finset.range (valleyIdx G w)`. -/
lemma desTildeSeg_eq_range_valleyIdx {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj]
    {w : List (Fin n)} (hu : IsUnimodalSeg G w) :
    desTildeSeg G w = Finset.range (valleyIdx G w) := by
  -- A downward-closed subset `S` of `ℕ` equals `Finset.range S.card`.
  have hdown : ∀ a b : ℕ, a < b → b ∈ desTildeSeg G w → a ∈ desTildeSeg G w := by
    intro a b hab hb
    obtain ⟨hb_lt, hdes⟩ := (mem_desTildeSeg_iff G w b).mp hb
    rw [mem_desTildeSeg_iff]
    exact ⟨by omega, hu a b hab hb_lt hdes⟩
  -- General finite-set fact: downward-closed finset `S` equals `range S.card`.
  suffices ∀ S : Finset ℕ, (∀ a b, a < b → b ∈ S → a ∈ S) → S = Finset.range S.card by
    exact this (desTildeSeg G w) hdown
  intro S hS
  by_cases hne : S.Nonempty
  · set M := S.max' hne
    have hsub : S = Finset.range (M + 1) := by
      ext x
      simp only [Finset.mem_range]
      constructor
      · intro hx
        exact Nat.lt_succ_of_le (Finset.le_max' S x hx)
      · intro hx
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hx) with rfl | hlt
        · exact Finset.max'_mem S hne
        · exact hS x M hlt (Finset.max'_mem S hne)
    rw [hsub, Finset.card_range]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [hne]

lemma valleyIdx_lt_length {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj]
    {w : List (Fin n)} (hne : 0 < w.length) :
    valleyIdx G w < w.length := by
  unfold valleyIdx
  have hsub : desTildeSeg G w ⊆ Finset.range (w.length - 1) := Finset.filter_subset _ _
  have hle : (desTildeSeg G w).card ≤ (Finset.range (w.length - 1)).card :=
    Finset.card_le_card hsub
  rw [Finset.card_range] at hle
  omega

lemma ltP_descent_iff_lt_valleyIdx {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj]
    {w : List (Fin n)} (hu : IsUnimodalSeg G w) {i : ℕ} (hi : i + 1 < w.length) :
    ltP G w[i + 1] w[i] ↔ i < valleyIdx G w := by
  conv_rhs => rw [← Finset.mem_range, ← desTildeSeg_eq_range_valleyIdx G hu, mem_desTildeSeg_iff]
  exact ⟨fun h => ⟨hi, h⟩, fun ⟨_, h⟩ => h⟩

/-- Candidate index set `L(w)` from the proof of Proposition 3.2 (0-indexed). -/
def candL {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj] (w : List (Fin n)) : Finset ℕ :=
  let k := valleyIdx G w
  (Finset.Ico (k + 1) w.length).filter (fun r =>
    if hr : r < w.length then
      (∀ s : Fin w.length, k ≤ s.val → s.val < r → ltP G w[s.val] w[r]) ∧
      (k = 0 ∨ if hk : k - 1 < w.length then ltP G w[r] w[k - 1] else False)
    else False)

lemma mem_candL_iff {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj]
    (w : List (Fin n)) (r : ℕ) :
    r ∈ candL G w ↔
      ∃ hkr : valleyIdx G w < r, ∃ hr : r < w.length,
        (∀ s : ℕ, valleyIdx G w ≤ s → (hs : s < r) → ltP G (w[s]'(by omega)) w[r]) ∧
        (valleyIdx G w = 0 ∨ ltP G w[r] (w[valleyIdx G w - 1]'(by omega))) := by
  unfold candL
  simp only [Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨hkr, hrm⟩, hcond⟩
    rw [dite_eq_left hrm] at hcond
    refine ⟨by omega, hrm, fun s hks hsr => hcond.1 ⟨s, by omega⟩ hks hsr, ?_⟩
    rcases hcond.2 with hk0 | hlt
    · exact Or.inl hk0
    · have hklt : valleyIdx G w - 1 < w.length := by omega
      rw [dite_eq_left hklt] at hlt
      exact Or.inr hlt
  · rintro ⟨hkr, hrm, hall, hbound⟩
    refine ⟨⟨by omega, hrm⟩, ?_⟩
    rw [dite_eq_left hrm]
    refine ⟨fun s hks hsr => hall s.val hks hsr, ?_⟩
    rcases hbound with hk0 | hlt
    · exact Or.inl hk0
    · right
      have hklt : valleyIdx G w - 1 < w.length := by omega
      rw [dite_eq_left hklt]
      exact hlt

/-- Valid right-move targets in Case 2 (`k ≥ 1` and `L(w) = ∅`). -/
def validRight {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj] (w : List (Fin n)) : Finset ℕ :=
  let k := valleyIdx G w
  (Finset.Ico k w.length).filter (fun r =>
    ∀ s : Fin w.length, k ≤ s.val → s.val ≤ r →
      if hk : k - 1 < w.length then ltP G w[s.val] w[k - 1] else False)

lemma valleyIdx_mem_validRight {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj]
    {w : List (Fin n)} (hu : IsUnimodalSeg G w) (hk : 1 ≤ valleyIdx G w) :
    valleyIdx G w ∈ validRight G w := by
  have hk_lt : valleyIdx G w < w.length := valleyIdx_lt_length G (by
    by_contra h0
    have hlen : w.length = 0 := by omega
    unfold valleyIdx desTildeSeg at hk
    simp [hlen] at hk)
  unfold validRight
  simp only [Finset.mem_filter, Finset.mem_Ico]
  refine ⟨⟨le_rfl, hk_lt⟩, fun s hs1 hs2 => ?_⟩
  have hkm : valleyIdx G w - 1 < w.length := by omega
  rw [dite_eq_left hkm]
  have hseq : s.val = valleyIdx G w := by omega
  have hdes := (ltP_descent_iff_lt_valleyIdx G hu (i := valleyIdx G w - 1) (by omega)).mpr (by omega)
  have hidx : valleyIdx G w - 1 + 1 = s.val := by omega
  simpa [hidx] using hdes

/-- The explicit single-block permutation `phiSegPerm G w : Equiv.Perm (Fin w.length)`
defining Proposition 3.2 in all three cases (returning `1` outside the unimodal domain or in Case 3). -/
def phiSegPerm {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj] (w : List (Fin n)) :
    Equiv.Perm (Fin w.length) :=
  if hL : (candL G w).Nonempty then
    let r := (candL G w).min' hL
    have hr_mem : r ∈ candL G w := Finset.min'_mem _ hL
    have hr_spec := (mem_candL_iff G w r).mp hr_mem
    cycleLeft (valleyIdx G w) r hr_spec.1 hr_spec.2.1
  else if hV : 1 ≤ valleyIdx G w ∧ (validRight G w).Nonempty then
    let r := (validRight G w).max' hV.2
    have hr_mem : r ∈ validRight G w := Finset.max'_mem _ hV.2
    have hr_ico : valleyIdx G w ≤ r ∧ r < w.length := by
      unfold validRight at hr_mem
      exact Finset.mem_Ico.mp (Finset.mem_filter.mp hr_mem).1
    cycleRight (valleyIdx G w - 1) r (by omega) hr_ico.2
  else
    1

/-- The single-block map `φ(w) := permuteList w (phiSegPerm G w)` of Proposition 3.2. -/
def phiSeg {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj] (w : List (Fin n)) : List (Fin n) :=
  permuteList w (phiSegPerm G w)

@[simp]
lemma phiSeg_length {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj] (w : List (Fin n)) :
    (phiSeg G w).length = w.length :=
  permuteList_length w _

/-- Helper: every pair of indices inverted by `cycleLeft k r` is `(s, r)` with `k ≤ s < r`. -/
lemma cycleLeft_inversions {m : ℕ} (k r : ℕ) (hkr : k < r) (hr : r < m)
    {a b : Fin m} (hab : a < b) (hinv : cycleLeft k r hkr hr b < cycleLeft k r hkr hr a) :
    a.val = k ∧ k < b.val ∧ b.val ≤ r := by
  have ha := cycleLeft_apply_val k r hkr hr a
  have hb := cycleLeft_apply_val k r hkr hr b
  have hab' : a.val < b.val := hab
  have hinv' : (cycleLeft k r hkr hr b).val < (cycleLeft k r hkr hr a).val := hinv
  rw [ha, hb] at hinv'
  split_ifs at hinv' <;> omega

/-- Helper: every pair of indices inverted by `cycleRight k r` is `(a, r)` with `k ≤ a < r`. -/
lemma cycleRight_inversions {m : ℕ} (k r : ℕ) (hkr : k < r) (hr : r < m)
    {a b : Fin m} (hab : a < b) (hinv : cycleRight k r hkr hr b < cycleRight k r hkr hr a) :
    k ≤ a.val ∧ a.val < r ∧ b.val = r := by
  have ha := cycleRight_apply_val k r hkr hr a
  have hb := cycleRight_apply_val k r hkr hr b
  have hab' : a.val < b.val := hab
  have hinv' : (cycleRight k r hkr hr b).val < (cycleRight k r hkr hr a).val := hinv
  rw [ha, hb] at hinv'
  split_ifs at hinv' <;> omega

/-- Core non-adjacency property of `phiSegPerm`: every pair of positions whose relative order is
reversed by `phiSegPerm G w` consists of non-adjacent vertices in `G`. -/
lemma phiSegPerm_inversions_nonadj {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj]
    (w : List (Fin n)) {a b : Fin w.length} (hab : a < b)
    (hinv : phiSegPerm G w b < phiSegPerm G w a) :
    ¬ G.Adj w[(phiSegPerm G w a).val] w[(phiSegPerm G w b).val] := by
  by_cases hL : (candL G w).Nonempty
  · set r := (candL G w).min' hL
    have hr_spec := (mem_candL_iff G w r).mp (Finset.min'_mem _ hL)
    set τ := cycleLeft (valleyIdx G w) r hr_spec.1 hr_spec.2.1
    have hphi : phiSegPerm G w = τ := by unfold phiSegPerm; rw [dite_eq_left hL]
    have hinv' : τ b < τ a := by simpa [hphi] using hinv
    obtain ⟨ha_eq, hb_gt, hb_le⟩ :=
      cycleLeft_inversions (valleyIdx G w) r hr_spec.1 hr_spec.2.1 hab hinv'
    have hfa : (phiSegPerm G w a).val = r := by
      rw [hphi, cycleLeft_apply_val]; split_ifs <;> omega
    have hfb : (phiSegPerm G w b).val = b.val - 1 := by
      rw [hphi, cycleLeft_apply_val]; split_ifs <;> omega
    have hwa : w[(phiSegPerm G w a).val] = w[r]'(hr_spec.2.1) := by congr 1
    have hwb : w[(phiSegPerm G w b).val] = w[b.val - 1]'(by have := b.isLt; omega) := by congr 1
    rw [hwa, hwb]
    have hlt := hr_spec.2.2.1 (b.val - 1) (by omega) (by omega)
    exact fun hadj => hlt.2 (G.symm.symm _ _ hadj)
  · by_cases hV : 1 ≤ valleyIdx G w ∧ (validRight G w).Nonempty
    · set r := (validRight G w).max' hV.2
      have hr_mem : r ∈ validRight G w := Finset.max'_mem _ hV.2
      have hr_ico : valleyIdx G w ≤ r ∧ r < w.length :=
        Finset.mem_Ico.mp (Finset.mem_filter.mp hr_mem).1
      have hr_all := (Finset.mem_filter.mp hr_mem).2
      set τ := cycleRight (valleyIdx G w - 1) r (by omega) hr_ico.2
      have hphi : phiSegPerm G w = τ := by
        unfold phiSegPerm; rw [dite_eq_right hL, dite_eq_left hV]
      have hinv' : τ b < τ a := by simpa [hphi] using hinv
      obtain ⟨ha_ge, ha_lt, hb_eq⟩ :=
        cycleRight_inversions (valleyIdx G w - 1) r (by omega) hr_ico.2 hab hinv'
      have hfa : (phiSegPerm G w a).val = a.val + 1 := by
        rw [hphi, cycleRight_apply_val]; split_ifs <;> omega
      have hfb : (phiSegPerm G w b).val = valleyIdx G w - 1 := by
        rw [hphi, cycleRight_apply_val]; split_ifs <;> omega
      have hwa : w[(phiSegPerm G w a).val] = w[a.val + 1]'(by omega) := by congr 1
      have hwb : w[(phiSegPerm G w b).val] = w[valleyIdx G w - 1]'(by omega) := by congr 1
      rw [hwa, hwb]
      have hlt := hr_all ⟨a.val + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
      have hkm : valleyIdx G w - 1 < w.length := by omega
      rw [dite_eq_left hkm] at hlt
      exact hlt.2
    · have hphi : phiSegPerm G w = 1 := by
        unfold phiSegPerm; rw [dite_eq_right hL, dite_eq_right hV]
      rw [hphi, Equiv.Perm.one_apply, Equiv.Perm.one_apply] at hinv
      exact absurd hinv (not_lt_of_gt hab)

/-- Case 3 characterization: `L(w) = ∅ ∧ valleyIdx G w = 0 ↔ IsAdmissibleSeg G w`
(for any unimodal word `w`). -/
lemma case3_iff_isAdmissibleSeg {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj]
    {w : List (Fin n)} (hu : IsUnimodalSeg G w) :
    (¬ (candL G w).Nonempty ∧ valleyIdx G w = 0) ↔ IsAdmissibleSeg G w := by
  constructor
  · rintro ⟨hL, hk0⟩
    refine ⟨?_, ?_⟩
    · intro i hi hdes
      have := (ltP_descent_iff_lt_valleyIdx G hu hi).mp hdes
      omega
    · intro r hrpos hrm hall
      have hrmem : r ∈ candL G w := by
        rw [mem_candL_iff]
        refine ⟨by omega, hrm, fun s _ hsr => hall s hsr, Or.inl hk0⟩
      exact hL ⟨r, hrmem⟩
  · rintro ⟨hnodes, hnomax⟩
    have hk0 : valleyIdx G w = 0 := by
      unfold valleyIdx
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro i hi
      obtain ⟨hii, hdes⟩ := (mem_desTildeSeg_iff G w i).mp hi
      exact hnodes i hii hdes
    refine ⟨?_, hk0⟩
    rintro ⟨r, hr⟩
    obtain ⟨hkr, hrm, hall, _⟩ := (mem_candL_iff G w r).mp hr
    exact hnomax r (by omega) hrm (fun s hsr => hall s (by omega) hsr)

/-- Case 1 analysis of Proposition 3.2:
if `L(w)` is nonempty with `r = min' L(w)`, then `w' := phiSeg G w` is unimodal with
`valleyIdx G w' = valleyIdx G w + 1`, `candL G w' = ∅`, and `validRight G w'` has max `r`,
so `phiSeg G w' = w`. -/
lemma phiSeg_case1 {n : ℕ} {G : LabelledGraph n} [DecidableRel G.Adj] (hG : IsCoComp G)
    {w : List (Fin n)} (hu : IsUnimodalSeg G w) (hL : (candL G w).Nonempty) :
    let w' := phiSeg G w
    IsUnimodalSeg G w' ∧
    valleyIdx G w' = valleyIdx G w + 1 ∧
    ¬ (candL G w').Nonempty ∧
    phiSeg G w' = w := by
  set k := valleyIdx G w
  set r := (candL G w).min' hL
  have hr_mem : r ∈ candL G w := Finset.min'_mem _ hL
  obtain ⟨hkr, hrm, hr_all, hr_bound⟩ := (mem_candL_iff G w r).mp hr_mem
  set τ := cycleLeft k r hkr hrm
  have hphi_eq : phiSegPerm G w = τ := by
    unfold phiSegPerm
    rw [dite_eq_left hL]
  set w' := phiSeg G w
  have hw'_len : w'.length = w.length := phiSeg_length G w
  have hw'_get : ∀ i : ℕ, (hi : i < w'.length) →
      w'[i] = w[(τ ⟨i, hw'_len ▸ hi⟩).val] := by
    intro i hi
    simp only [w', phiSeg, hphi_eq, permuteList_getElem]
  -- Exact descent characterization of `w'`: `ltP G w'[i+1] w'[i] ↔ i < k + 1`
  have hdes' : ∀ i : ℕ, (hi : i + 1 < w'.length) →
      (ltP G w'[i + 1] w'[i] ↔ i < k + 1) := by
    intro i hi
    have hi_w : i + 1 < w.length := hw'_len ▸ hi
    rw [hw'_get (i + 1) hi, hw'_get i (by omega)]
    have hτ1 := cycleLeft_apply_val k r hkr hrm ⟨i + 1, hi_w⟩
    have hτ0 := cycleLeft_apply_val k r hkr hrm ⟨i, by omega⟩
    dsimp only at hτ1 hτ0
    by_cases h1 : i + 1 < k
    · -- `i + 1 < k`: unchanged prefix descent
      have e0 : (τ ⟨i, by omega⟩).val = i := by rw [hτ0]; split_ifs <;> omega
      have e1 : (τ ⟨i + 1, hi_w⟩).val = i + 1 := by rw [hτ1]; split_ifs; omega
      simp only [e0, e1, ltP_descent_iff_lt_valleyIdx G hu hi_w]
      omega
    · by_cases h2 : i + 1 = k
      · -- `i = k - 1`, pair is `(w[k - 1], w[r])`
        have e0 : (τ ⟨i, by omega⟩).val = k - 1 := by rw [hτ0]; split_ifs <;> omega
        have e1 : (τ ⟨i + 1, hi_w⟩).val = r := by rw [hτ1]; split_ifs; omega
        simp only [e0, e1]
        constructor
        · intro _; omega
        · intro _
          rcases hr_bound with hk0 | hlt
          · omega
          · exact hlt
      · by_cases h3 : i = k
        · -- `i = k`, pair is `(w[r], w[k])`
          have e0 : (τ ⟨i, by omega⟩).val = r := by rw [hτ0]; split_ifs <;> omega
          have e1 : (τ ⟨i + 1, hi_w⟩).val = k := by rw [hτ1]; split_ifs <;> omega
          simp only [e0, e1]
          constructor
          · intro _; omega
          · intro _
            exact hr_all k le_rfl hkr
        · by_cases h4 : i + 1 ≤ r
          · -- `k < i < i + 1 ≤ r`: pair is `(w[i - 1], w[i])` with `k ≤ i - 1`
            have e0 : (τ ⟨i, by omega⟩).val = i - 1 := by rw [hτ0]; split_ifs <;> omega
            have e1 : (τ ⟨i + 1, hi_w⟩).val = i := by rw [hτ1]; split_ifs; omega
            simp only [e0, e1]
            have hnot : ¬ ltP G w[i] (w[i - 1]'(by omega)) := by
              have := (ltP_descent_iff_lt_valleyIdx G hu (i := i - 1) (by omega)).not
              have hidx : i - 1 + 1 = i := by omega
              simp only [hidx] at this
              exact this.mpr (by omega)
            constructor
            · intro hd; exact absurd hd hnot
            · intro hlt; omega
          · by_cases h5 : i = r
            · -- `i = r < m - 1`: newly adjacent pair `(w[r - 1], w[r + 1])`
              have e0 : (τ ⟨i, by omega⟩).val = r - 1 := by rw [hτ0]; split_ifs <;> omega
              have e1 : (τ ⟨i + 1, hi_w⟩).val = r + 1 := by rw [hτ1]; split_ifs; omega
              simp only [e0, e1]
              have hnot : ¬ ltP G w[r + 1] (w[r - 1]'(by omega)) := by
                intro hbad
                have h1' : ltP G (w[r - 1]'(by omega)) w[r] := hr_all (r - 1) (by omega) (by omega)
                have htrans : ltP G w[r + 1] w[r] := ltP_trans hG hbad h1'
                have hno_r := (ltP_descent_iff_lt_valleyIdx G hu (i := r) (by omega)).mp htrans
                omega
              constructor
              · intro hd; exact absurd hd hnot
              · intro hlt; omega
            · -- `i > r`: unchanged suffix non-descent
              have e0 : (τ ⟨i, by omega⟩).val = i := by rw [hτ0]; split_ifs <;> omega
              have e1 : (τ ⟨i + 1, hi_w⟩).val = i + 1 := by rw [hτ1]; split_ifs; omega
              simp only [e0, e1, ltP_descent_iff_lt_valleyIdx G hu hi_w]
              omega
  -- Deduce `IsUnimodalSeg G w'` and `valleyIdx G w' = k + 1`
  have hu' : IsUnimodalSeg G w' := by
    intro i j hij hj hdes
    have hj_lt := (hdes' j hj).mp hdes
    exact (hdes' i (by omega)).mpr (by omega)
  have hval' : valleyIdx G w' = k + 1 := by
    unfold valleyIdx
    have hset : desTildeSeg G w' = Finset.range (k + 1) := by
      ext i
      rw [mem_desTildeSeg_iff, Finset.mem_range]
      constructor
      · rintro ⟨hi, hd⟩; exact (hdes' i hi).mp hd
      · intro hi
        have hii : i + 1 < w'.length := by omega
        exact ⟨hii, (hdes' i hii).mpr hi⟩
    rw [hset, Finset.card_range]
  -- Show `candL G w'` is empty
  have hL' : ¬ (candL G w').Nonempty := by
    rintro ⟨t, ht⟩
    obtain ⟨hkt, htm, ht_all, ht_bound⟩ := (mem_candL_iff G w' t).mp ht
    have hkt' : k + 1 < t := by omega
    have htr_lt : ltP G w'[t] (w'[k]'(by omega)) := by
      rcases ht_bound with h0 | hlt
      · omega
      · have hidx : valleyIdx G w' - 1 = k := by omega
        simpa [hidx] using hlt
    have hw'_k : w'[k]'(by omega) = w[r] := by
      rw [hw'_get k (by omega)]
      have hτk := cycleLeft_apply_val k r hkr hrm ⟨k, by omega⟩
      dsimp only at hτk
      have : (τ ⟨k, by omega⟩).val = r := by rw [hτk]; split_ifs <;> omega
      simp [this]
    rw [hw'_k] at htr_lt
    by_cases htle : t ≤ r
    · -- `k + 1 < t ≤ r`: then `t - 1 ∈ candL G w` with `t - 1 < r`, contradicting `r = min' L(w)`!
      have hw'_t : w'[t] = w[t - 1]'(by omega) := by
        rw [hw'_get t htm]
        have hτt := cycleLeft_apply_val k r hkr hrm ⟨t, hw'_len ▸ htm⟩
        dsimp only at hτt
        have : (τ ⟨t, hw'_len ▸ htm⟩).val = t - 1 := by rw [hτt]; split_ifs <;> omega
        simp [this]
      rw [hw'_t] at htr_lt
      have ht1_mem : t - 1 ∈ candL G w := by
        rw [mem_candL_iff]
        refine ⟨by omega, by omega, ?_, ?_⟩
        · intro s hks hst
          have hsu := ht_all (s + 1) (by omega) (by omega)
          rw [hw'_t, hw'_get (s + 1) (by omega)] at hsu
          have hτs := cycleLeft_apply_val k r hkr hrm ⟨s + 1, by omega⟩
          dsimp only at hτs
          have : (τ ⟨s + 1, by omega⟩).val = s := by rw [hτs]; split_ifs <;> omega
          simpa [this] using hsu
        · rcases hr_bound with hk0 | hlt_r
          · exact Or.inl hk0
          · exact Or.inr (ltP_trans hG htr_lt hlt_r)
      have hmin := Finset.min'_le (candL G w) (t - 1) ht1_mem
      omega
    · -- `t ≥ r + 1`: contradicts `r ∉ desTildeSeg G w`
      have htr_ge : r + 1 ≤ t := by omega
      have hw'_t : w'[t] = w[t]'(hw'_len ▸ htm) := by
        rw [hw'_get t htm]
        have hτt := cycleLeft_apply_val k r hkr hrm ⟨t, hw'_len ▸ htm⟩
        dsimp only at hτt
        have : (τ ⟨t, hw'_len ▸ htm⟩).val = t := by rw [hτt]; split_ifs <;> omega
        simp [this]
      rw [hw'_t] at htr_lt
      have hbad : ltP G (w[r + 1]'(by omega)) w[r] := by
        rcases eq_or_lt_of_le htr_ge with rfl | hgt
        · exact htr_lt
        · have hr1 := ht_all (r + 1) (by omega) hgt
          rw [hw'_t, hw'_get (r + 1) (by omega)] at hr1
          have hτr1 := cycleLeft_apply_val k r hkr hrm ⟨r + 1, by omega⟩
          dsimp only at hτr1
          have : (τ ⟨r + 1, by omega⟩).val = r + 1 := by rw [hτr1]; split_ifs <;> omega
          simp only [this] at hr1
          exact ltP_trans hG hr1 htr_lt
      have := (ltP_descent_iff_lt_valleyIdx G hu (i := r) (by omega)).mp hbad
      omega
  -- Show Case 2 on `w'` chooses `r` and restores `w`
  have hV' : 1 ≤ valleyIdx G w' ∧ (validRight G w').Nonempty :=
    ⟨by omega, ⟨valleyIdx G w', valleyIdx_mem_validRight G hu' (by omega)⟩⟩
  have hrmax : (validRight G w').max' hV'.2 = r := by
    apply le_antisymm
    · apply Finset.max'_le
      intro x hx
      unfold validRight at hx
      rw [Finset.mem_filter, Finset.mem_Ico] at hx
      by_contra hgt
      have hxr : r + 1 ≤ x := by omega
      have hr1_lt : r + 1 < w'.length := by omega
      have hcond := hx.2 ⟨r + 1, hr1_lt⟩ (by dsimp only; omega) hxr
      have hkm : valleyIdx G w' - 1 < w'.length := by omega
      rw [dite_eq_left hkm] at hcond
      rw [hw'_get (r + 1) hr1_lt, hw'_get (valleyIdx G w' - 1) hkm] at hcond
      have hτr1 := cycleLeft_apply_val k r hkr hrm ⟨r + 1, hw'_len ▸ hr1_lt⟩
      have hτk := cycleLeft_apply_val k r hkr hrm ⟨valleyIdx G w' - 1, hw'_len ▸ hkm⟩
      dsimp only at hτr1 hτk
      have er1 : (τ ⟨r + 1, hw'_len ▸ hr1_lt⟩).val = r + 1 := by rw [hτr1]; split_ifs <;> omega
      have ek : (τ ⟨valleyIdx G w' - 1, hw'_len ▸ hkm⟩).val = r := by rw [hτk]; split_ifs <;> omega
      simp only [er1, ek] at hcond
      have := (ltP_descent_iff_lt_valleyIdx G hu (i := r) (by omega)).mp hcond
      omega
    · apply Finset.le_max'
      unfold validRight
      rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨by omega, by omega⟩, fun s hs1 hs2 => ?_⟩
      have hkm : valleyIdx G w' - 1 < w'.length := by omega
      rw [dite_eq_left hkm]
      rw [hw'_get s.val s.isLt, hw'_get (valleyIdx G w' - 1) hkm]
      have hτs := cycleLeft_apply_val k r hkr hrm ⟨s.val, hw'_len ▸ s.isLt⟩
      have hτk := cycleLeft_apply_val k r hkr hrm ⟨valleyIdx G w' - 1, hw'_len ▸ hkm⟩
      dsimp only at hτs hτk
      have es : (τ ⟨s.val, hw'_len ▸ s.isLt⟩).val = s.val - 1 := by rw [hτs]; split_ifs <;> omega
      have ek : (τ ⟨valleyIdx G w' - 1, hw'_len ▸ hkm⟩).val = r := by rw [hτk]; split_ifs <;> omega
      simp only [es, ek]
      exact hr_all (s.val - 1) (by omega) (by omega)
  have hinv : phiSeg G w' = w := by
    have hphi' : phiSegPerm G w' =
        cycleRight (valleyIdx G w' - 1) ((validRight G w').max' hV'.2)
          (by
            have hm := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.max'_mem _ hV'.2)).1
            omega)
          (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.max'_mem _ hV'.2)).1).2 := by
      unfold phiSegPerm
      rw [dite_eq_right hL', dite_eq_left hV']
    unfold phiSeg
    refine List.ext_getElem (by simp [hw'_len]) (fun i hi1 hi2 => ?_)
    have hi' : i < w'.length := hw'_len.symm ▸ hi2
    rw [permuteList_getElem, hw'_get _ (phiSegPerm G w' _).isLt]
    have hi_val : (phiSegPerm G w' ⟨i, hi'⟩).val =
        (cycleRight k r hkr hrm ⟨i, hi2⟩).val := by
      rw [hphi', cycleRight_apply_val, cycleRight_apply_val]
      simp only [hval', hrmax, Nat.add_sub_cancel]
    have hstep : (τ ⟨(cycleRight k r hkr hrm ⟨i, hi2⟩).val,
        (cycleRight k r hkr hrm ⟨i, hi2⟩).isLt⟩).val = i := by
      have : τ (cycleRight k r hkr hrm ⟨i, hi2⟩) = ⟨i, hi2⟩ := by
        simp [τ, cycleRight]
      exact congrArg Fin.val this
    congr 1
    simpa [hi_val] using hstep
  exact ⟨hu', hval', hL', hinv⟩

/-- Case 2 analysis of Proposition 3.2:
if `L(w) = ∅` and `k ≥ 1`, then `w' := phiSeg G w` is unimodal with
`valleyIdx G w' = valleyIdx G w - 1`, `candL G w'` is nonempty with `min' = r`,
and `phiSeg G w' = w`. -/
lemma phiSeg_case2 {n : ℕ} {G : LabelledGraph n} [DecidableRel G.Adj] (hG : IsCoComp G)
    {w : List (Fin n)} (hu : IsUnimodalSeg G w) (hL : ¬ (candL G w).Nonempty)
    (hk : 1 ≤ valleyIdx G w) :
    let w' := phiSeg G w
    IsUnimodalSeg G w' ∧
    valleyIdx G w' = valleyIdx G w - 1 ∧
    (candL G w').Nonempty ∧
    phiSeg G w' = w := by
  set k := valleyIdx G w
  have hV : 1 ≤ k ∧ (validRight G w).Nonempty :=
    ⟨hk, ⟨k, valleyIdx_mem_validRight G hu hk⟩⟩
  set r := (validRight G w).max' hV.2
  have hr_mem : r ∈ validRight G w := Finset.max'_mem _ hV.2
  have hr_ico : k ≤ r ∧ r < w.length := Finset.mem_Ico.mp (Finset.mem_filter.mp hr_mem).1
  have hr_all : ∀ s : ℕ, k ≤ s → (hs : s ≤ r) →
      ltP G (w[s]'(by omega)) (w[k - 1]'(by omega)) := by
    intro s hs1 hs2
    have h := (Finset.mem_filter.mp hr_mem).2 ⟨s, by omega⟩ hs1 hs2
    rw [dite_eq_left (by omega : k - 1 < w.length)] at h
    exact h
  have hr_max : ∀ hr1 : r + 1 < w.length, ¬ ltP G w[r + 1] (w[k - 1]'(by omega)) := by
    intro hr1 hlt
    have hmem : r + 1 ∈ validRight G w := by
      unfold validRight
      rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨by omega, hr1⟩, fun s hs1 hs2 => ?_⟩
      rw [dite_eq_left (by omega : k - 1 < w.length)]
      rcases eq_or_lt_of_le hs2 with hseq | hslt
      · simpa [hseq] using hlt
      · exact hr_all s.val hs1 (by omega)
    have hle := Finset.le_max' (validRight G w) (r + 1) hmem
    omega
  set τ := cycleRight (k - 1) r (by omega) hr_ico.2
  have hphi_eq : phiSegPerm G w = τ := by
    unfold phiSegPerm
    rw [dite_eq_right hL, dite_eq_left hV]
  set w' := phiSeg G w
  have hw'_len : w'.length = w.length := phiSeg_length G w
  have hw'_get : ∀ i : ℕ, (hi : i < w'.length) →
      w'[i] = w[(τ ⟨i, hw'_len ▸ hi⟩).val] := by
    intro i hi
    simp only [w', phiSeg, hphi_eq, permuteList_getElem]
  -- Exact descent characterization of `w'`: `ltP G w'[i+1] w'[i] ↔ i < k - 1`
  have hdes' : ∀ i : ℕ, (hi : i + 1 < w'.length) →
      (ltP G w'[i + 1] w'[i] ↔ i < k - 1) := by
    intro i hi
    have hi_w : i + 1 < w.length := hw'_len ▸ hi
    rw [hw'_get (i + 1) hi, hw'_get i (by omega)]
    have hτ1 := cycleRight_apply_val (k - 1) r (by omega) hr_ico.2 ⟨i + 1, hi_w⟩
    have hτ0 := cycleRight_apply_val (k - 1) r (by omega) hr_ico.2 ⟨i, by omega⟩
    dsimp only at hτ1 hτ0
    by_cases h1 : i + 1 < k - 1
    · have e0 : (τ ⟨i, by omega⟩).val = i := by rw [hτ0]; split_ifs <;> omega
      have e1 : (τ ⟨i + 1, hi_w⟩).val = i + 1 := by rw [hτ1]; split_ifs; omega
      simp only [e0, e1, ltP_descent_iff_lt_valleyIdx G hu hi_w]
      omega
    · by_cases h2 : i + 1 = k - 1
      · -- `i = k - 2` (so `k ≥ 2`), pair is `(w[k - 2], w[k])`
        have e0 : (τ ⟨i, by omega⟩).val = k - 2 := by rw [hτ0]; split_ifs <;> omega
        have e1 : (τ ⟨i + 1, hi_w⟩).val = k := by rw [hτ1]; split_ifs <;> omega
        simp only [e0, e1]
        constructor
        · intro _; omega
        · intro _
          have hd1 := (ltP_descent_iff_lt_valleyIdx G hu (i := k - 1) (by omega)).mpr (by omega)
          have hd2 := (ltP_descent_iff_lt_valleyIdx G hu (i := k - 2) (by omega)).mpr (by omega)
          have idx1 : k - 1 + 1 = k := by omega
          have idx2 : k - 2 + 1 = k - 1 := by omega
          simp only [idx1] at hd1
          simp only [idx2] at hd2
          exact ltP_trans hG hd1 hd2
      · by_cases h3 : i + 1 < r
        · -- `k - 1 ≤ i < i + 1 < r`: pair is `(w[i + 1], w[i + 2])` with `i + 1 ≥ k`
          have e0 : (τ ⟨i, by omega⟩).val = i + 1 := by rw [hτ0]; split_ifs <;> omega
          have e1 : (τ ⟨i + 1, hi_w⟩).val = i + 2 := by rw [hτ1]; split_ifs; omega
          simp only [e0, e1]
          have hnot : ¬ ltP G (w[i + 2]'(by omega)) (w[i + 1]'(by omega)) := by
            have := (ltP_descent_iff_lt_valleyIdx G hu (i := i + 1) (by omega)).not
            exact this.mpr (by omega)
          constructor
          · intro hd; exact absurd hd hnot
          · intro hlt; omega
        · by_cases h4 : i + 1 = r
          · -- `i = r - 1`: pair is `(w[r], w[k - 1])`
            have e0 : (τ ⟨i, by omega⟩).val = r := by rw [hτ0]; split_ifs <;> omega
            have e1 : (τ ⟨i + 1, hi_w⟩).val = k - 1 := by rw [hτ1]; split_ifs; omega
            simp only [e0, e1]
            have hlt : ltP G w[r] (w[k - 1]'(by omega)) := hr_all r hr_ico.1 le_rfl
            have hnot : ¬ ltP G (w[k - 1]'(by omega)) w[r] := ltP_asymm G hlt
            constructor
            · intro hd; exact absurd hd hnot
            · intro hlt'; omega
          · by_cases h5 : i = r
            · -- `i = r < m - 1`: pair is `(w[k - 1], w[r + 1])`
              have e0 : (τ ⟨i, by omega⟩).val = k - 1 := by rw [hτ0]; split_ifs <;> omega
              have e1 : (τ ⟨i + 1, hi_w⟩).val = r + 1 := by rw [hτ1]; split_ifs; omega
              simp only [e0, e1]
              have hnot := hr_max (by omega)
              constructor
              · intro hd; exact absurd hd hnot
              · intro hlt; omega
            · -- `i > r`: unchanged suffix non-descent
              have e0 : (τ ⟨i, by omega⟩).val = i := by rw [hτ0]; split_ifs <;> omega
              have e1 : (τ ⟨i + 1, hi_w⟩).val = i + 1 := by rw [hτ1]; split_ifs; omega
              simp only [e0, e1, ltP_descent_iff_lt_valleyIdx G hu hi_w]
              omega
  have hu' : IsUnimodalSeg G w' := by
    intro i j hij hj hdes
    have hj_lt := (hdes' j hj).mp hdes
    exact (hdes' i (by omega)).mpr (by omega)
  have hval' : valleyIdx G w' = k - 1 := by
    unfold valleyIdx
    have hset : desTildeSeg G w' = Finset.range (k - 1) := by
      ext i
      rw [mem_desTildeSeg_iff, Finset.mem_range]
      constructor
      · rintro ⟨hi, hd⟩; exact (hdes' i hi).mp hd
      · intro hi
        have hii : i + 1 < w'.length := by omega
        exact ⟨hii, (hdes' i hii).mpr hi⟩
    rw [hset, Finset.card_range]
  -- Show `r ∈ candL G w'` and `r = min' (candL G w')`
  have hr_in_L' : r ∈ candL G w' := by
    rw [mem_candL_iff]
    refine ⟨by omega, by omega, ?_, ?_⟩
    · intro s hs1 hs2
      rw [hw'_get s (by omega), hw'_get r (by omega)]
      have hτs := cycleRight_apply_val (k - 1) r (by omega) hr_ico.2 ⟨s, by omega⟩
      have hτr := cycleRight_apply_val (k - 1) r (by omega) hr_ico.2 ⟨r, hr_ico.2⟩
      dsimp only at hτs hτr
      have es : (τ ⟨s, by omega⟩).val = s + 1 := by rw [hτs]; split_ifs <;> omega
      have er : (τ ⟨r, hr_ico.2⟩).val = k - 1 := by rw [hτr]; split_ifs <;> omega
      simp only [es, er]
      exact hr_all (s + 1) (by omega) (by omega)
    · by_cases hk1 : k - 1 = 0
      · exact Or.inl (by omega)
      · right
        have hidx : valleyIdx G w' - 1 = k - 2 := by omega
        have hwa : w'[valleyIdx G w' - 1]'(by omega) = w'[k - 2]'(by omega) := by congr 1
        rw [hwa, hw'_get r (by omega), hw'_get (k - 2) (by omega)]
        have hτr := cycleRight_apply_val (k - 1) r (by omega) hr_ico.2 ⟨r, hr_ico.2⟩
        have hτp := cycleRight_apply_val (k - 1) r (by omega) hr_ico.2 ⟨k - 2, by omega⟩
        dsimp only at hτr hτp
        have er : (τ ⟨r, hr_ico.2⟩).val = k - 1 := by rw [hτr]; split_ifs <;> omega
        have ep : (τ ⟨k - 2, by omega⟩).val = k - 2 := by rw [hτp]; split_ifs <;> omega
        simp only [er, ep]
        have hd := (ltP_descent_iff_lt_valleyIdx G hu (i := k - 2) (by omega)).mpr (by omega)
        have hidx2 : k - 2 + 1 = k - 1 := by omega
        simpa [hidx2] using hd
  have hL' : (candL G w').Nonempty := ⟨r, hr_in_L'⟩
  have hrmin : (candL G w').min' hL' = r := by
    apply le_antisymm
    · exact Finset.min'_le _ r hr_in_L'
    · apply Finset.le_min'
      intro s hs
      obtain ⟨hks, hsm, hs_all, _⟩ := (mem_candL_iff G w' s).mp hs
      by_contra hlt
      -- `k - 1 < s < r`, so `s + 1 ∈ candL G w`, contradicting `L(w) = ∅`!
      have hs1_mem : s + 1 ∈ candL G w := by
        rw [mem_candL_iff]
        refine ⟨by omega, by omega, ?_, Or.inr (hr_all (s + 1) (by omega) (by omega))⟩
        intro u hu1 hu2
        have h' := hs_all (u - 1) (by omega) (by omega)
        rw [hw'_get (u - 1) (by omega), hw'_get s hsm] at h'
        have hτu := cycleRight_apply_val (k - 1) r (by omega) hr_ico.2 ⟨u - 1, by omega⟩
        have hτs := cycleRight_apply_val (k - 1) r (by omega) hr_ico.2 ⟨s, hw'_len ▸ hsm⟩
        dsimp only at hτu hτs
        have eu : (τ ⟨u - 1, by omega⟩).val = u := by rw [hτu]; split_ifs <;> omega
        have es : (τ ⟨s, hw'_len ▸ hsm⟩).val = s + 1 := by rw [hτs]; split_ifs <;> omega
        simpa [eu, es] using h'
      exact hL ⟨s + 1, hs1_mem⟩
  have hinv : phiSeg G w' = w := by
    have hphi' : phiSegPerm G w' =
        cycleLeft (valleyIdx G w') ((candL G w').min' hL')
          ((mem_candL_iff G w' _).mp (Finset.min'_mem _ hL')).1
          ((mem_candL_iff G w' _).mp (Finset.min'_mem _ hL')).2.1 := by
      unfold phiSegPerm
      rw [dite_eq_left hL']
    unfold phiSeg
    refine List.ext_getElem (by simp [hw'_len]) (fun i hi1 hi2 => ?_)
    have hi' : i < w'.length := hw'_len.symm ▸ hi2
    rw [permuteList_getElem, hw'_get _ (phiSegPerm G w' _).isLt]
    have hi_val : (phiSegPerm G w' ⟨i, hi'⟩).val =
        (cycleLeft (k - 1) r (by omega) hr_ico.2 ⟨i, hi2⟩).val := by
      rw [hphi', cycleLeft_apply_val, cycleLeft_apply_val]
      simp only [hval', hrmin]
    have hstep : (τ ⟨(cycleLeft (k - 1) r (by omega) hr_ico.2 ⟨i, hi2⟩).val,
        (cycleLeft (k - 1) r (by omega) hr_ico.2 ⟨i, hi2⟩).isLt⟩).val = i := by
      have : τ (cycleLeft (k - 1) r (by omega) hr_ico.2 ⟨i, hi2⟩) = ⟨i, hi2⟩ := by
        simp [τ, cycleRight]
      exact congrArg Fin.val this
    congr 1
    simpa [hi_val] using hstep
  exact ⟨hu', hval', hL', hinv⟩

/-- **Proposition 3.2 (Summary):** On any `G`-unimodal word `w` for a naturally labelled
co-comparability graph `G`, `phiSeg G` is an involution preserving `IsUnimodalSeg`, fixing
precisely `IsAdmissibleSeg G`, and changing `valleyIdx G` by `±1` on non-fixed points. -/
theorem phiSeg_spec {n : ℕ} {G : LabelledGraph n} [DecidableRel G.Adj] (hG : IsCoComp G)
    {w : List (Fin n)} (hu : IsUnimodalSeg G w) :
    IsUnimodalSeg G (phiSeg G w) ∧
    phiSeg G (phiSeg G w) = w ∧
    (phiSeg G w = w ↔ IsAdmissibleSeg G w) ∧
    (¬ IsAdmissibleSeg G w →
      valleyIdx G (phiSeg G w) = valleyIdx G w + 1 ∨
      valleyIdx G (phiSeg G w) + 1 = valleyIdx G w) := by
  by_cases hL : (candL G w).Nonempty
  · obtain ⟨hu', hval', _, hinv⟩ := phiSeg_case1 hG hu hL
    have hnotadm : ¬ IsAdmissibleSeg G w := by
      rw [← case3_iff_isAdmissibleSeg G hu]
      exact fun h => h.1 hL
    have hne : phiSeg G w ≠ w := by
      intro heq
      have := congrArg (valleyIdx G) heq
      omega
    exact ⟨hu', hinv, ⟨fun h => absurd h hne, fun h => absurd h hnotadm⟩, fun _ => Or.inl hval'⟩
  · by_cases hk : 1 ≤ valleyIdx G w
    · obtain ⟨hu', hval', _, hinv⟩ := phiSeg_case2 hG hu hL hk
      have hnotadm : ¬ IsAdmissibleSeg G w := by
        rw [← case3_iff_isAdmissibleSeg G hu]
        omega
      have hne : phiSeg G w ≠ w := by
        intro heq
        have := congrArg (valleyIdx G) heq
        omega
      exact ⟨hu', hinv, ⟨fun h => absurd h hne, fun h => absurd h hnotadm⟩, fun _ => Or.inr (by omega)⟩
    · have hk0 : valleyIdx G w = 0 := by omega
      have hadm : IsAdmissibleSeg G w := (case3_iff_isAdmissibleSeg G hu).mp ⟨hL, hk0⟩
      have hfix : phiSeg G w = w := by
        unfold phiSeg phiSegPerm
        rw [dite_eq_right hL, dite_eq_right (by omega), permuteList_one]
      refine ⟨hfix.symm ▸ hu, by rw [hfix, hfix], ⟨fun _ => hadm, fun _ => hfix⟩,
        fun h => absurd hadm h⟩

/-! ## Lifting `phiSeg` to Full Permutations `PhiPerm G α` -/

/-- Helper function for `embedBlockPerm`. -/
def embedBlockFun {n : ℕ} (α : Composition n) (t : Fin α.parts.length)
    (τ : Equiv.Perm (Fin α.parts[t.val])) (i : Fin n) : Fin n :=
  if hi : α.blockStart t.val ≤ i.val ∧ i.val < α.blockEnd t.val then
    let j : Fin α.parts[t.val] := ⟨i.val - α.blockStart t.val, by
      have := α.blockEnd_eq_add t.isLt; omega⟩
    ⟨α.blockStart t.val + (τ j).val, by
      have h1 := α.blockEnd_eq_add t.isLt
      have h2 := α.blockEnd_le_n t.val
      have h3 := (τ j).isLt
      omega⟩
  else i

lemma embedBlockFun_in {n : ℕ} (α : Composition n) (t : Fin α.parts.length)
    (τ : Equiv.Perm (Fin α.parts[t.val])) (i : Fin n)
    (hi : α.blockStart t.val ≤ i.val ∧ i.val < α.blockEnd t.val) :
    (embedBlockFun α t τ i).val =
      α.blockStart t.val + (τ ⟨i.val - α.blockStart t.val, by
        have := α.blockEnd_eq_add t.isLt; omega⟩).val := by
  simp only [embedBlockFun, dite_eq_left hi]

lemma embedBlockFun_out {n : ℕ} (α : Composition n) (t : Fin α.parts.length)
    (τ : Equiv.Perm (Fin α.parts[t.val])) (i : Fin n)
    (hi : ¬ (α.blockStart t.val ≤ i.val ∧ i.val < α.blockEnd t.val)) :
    embedBlockFun α t τ i = i := by
  simp only [embedBlockFun, dite_eq_right hi]

/-- Embed a local block permutation `τ : Equiv.Perm (Fin α.parts[t])` into `Equiv.Perm (Fin n)`
acting on the `t`-th block `[blockStart α t, blockEnd α t)` and fixing all other positions. -/
def embedBlockPerm {n : ℕ} (α : Composition n) (t : Fin α.parts.length)
    (τ : Equiv.Perm (Fin α.parts[t.val])) : Equiv.Perm (Fin n) where
  toFun := embedBlockFun α t τ
  invFun := embedBlockFun α t τ.symm
  left_inv i := by
    ext
    by_cases hi : α.blockStart t.val ≤ i.val ∧ i.val < α.blockEnd t.val
    · have h1 := α.blockEnd_eq_add t.isLt
      have hval := embedBlockFun_in α t τ i hi
      set j : Fin α.parts[t.val] := ⟨i.val - α.blockStart t.val, by omega⟩
      have hin : α.blockStart t.val ≤ (embedBlockFun α t τ i).val ∧
          (embedBlockFun α t τ i).val < α.blockEnd t.val := by
        rw [hval]; have := (τ j).isLt; omega
      rw [embedBlockFun_in α t τ.symm _ hin]
      have hsub : (⟨(embedBlockFun α t τ i).val - α.blockStart t.val, by omega⟩ : Fin α.parts[t.val]) = τ j := by
        ext; dsimp only; rw [hval]; omega
      rw [hsub, Equiv.symm_apply_apply]
      dsimp only [j]; omega
    · rw [embedBlockFun_out α t τ i hi, embedBlockFun_out α t τ.symm i hi]
  right_inv i := by
    ext
    by_cases hi : α.blockStart t.val ≤ i.val ∧ i.val < α.blockEnd t.val
    · have h1 := α.blockEnd_eq_add t.isLt
      have hval := embedBlockFun_in α t τ.symm i hi
      set j : Fin α.parts[t.val] := ⟨i.val - α.blockStart t.val, by omega⟩
      have hin : α.blockStart t.val ≤ (embedBlockFun α t τ.symm i).val ∧
          (embedBlockFun α t τ.symm i).val < α.blockEnd t.val := by
        rw [hval]; have := (τ.symm j).isLt; omega
      rw [embedBlockFun_in α t τ _ hin]
      have hsub : (⟨(embedBlockFun α t τ.symm i).val - α.blockStart t.val, by omega⟩ : Fin α.parts[t.val]) =
          τ.symm j := by
        ext; dsimp only; rw [hval]; omega
      rw [hsub, Equiv.apply_symm_apply]
      dsimp only [j]; omega
    · rw [embedBlockFun_out α t τ.symm i hi, embedBlockFun_out α t τ i hi]

/-- Action of right-multiplying `σ` by `embedBlockPerm α t τ` on each segment:
segment `t` is permuted by `τ`, and every other segment `t' ≠ t` is unchanged. -/
lemma segOfPerm_mul_embedBlockPerm {n : ℕ} (α : Composition n) (σ : Equiv.Perm (Fin n))
    (t : Fin α.parts.length) (τ : Equiv.Perm (Fin α.parts[t.val]))
    (t' : Fin α.parts.length) :
    segOfPerm α (σ * embedBlockPerm α t τ) t' =
      if t' = t then
        permuteList (segOfPerm α σ t)
          ((finCongr (segOfPerm_length α σ t)).trans
            (τ.trans (finCongr (segOfPerm_length α σ t).symm)))
      else segOfPerm α σ t' := by
  by_cases h : t' = t
  · subst h
    rw [ite_eq_left rfl]
    refine List.ext_getElem (by simp) (fun j hj1 hj2 => ?_)
    rw [segOfPerm_getElem, permuteList_getElem, segOfPerm_getElem]
    rw [Equiv.Perm.mul_apply]
    congr 1
    ext
    have hbe := α.blockEnd_eq_add t'.isLt
    rw [segOfPerm_length] at hj1
    have hin : α.blockStart t'.val ≤ (⟨α.blockStart t'.val + j, by
        have := α.blockEnd_le_n t'.val; omega⟩ : Fin n).val ∧
        (⟨α.blockStart t'.val + j, by have := α.blockEnd_le_n t'.val; omega⟩ : Fin n).val <
          α.blockEnd t'.val := by dsimp only; omega
    change (embedBlockFun α t' τ _).val = _
    rw [embedBlockFun_in α t' τ _ hin]
    dsimp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast]
    congr 2
    exact Fin.ext (by simp)
  · rw [ite_eq_right h]
    refine List.ext_getElem (by simp) (fun j hj1 hj2 => ?_)
    rw [segOfPerm_getElem, segOfPerm_getElem, Equiv.Perm.mul_apply]
    have hbe' := α.blockEnd_eq_add t'.isLt
    rw [segOfPerm_length] at hj1
    have hout : ¬ (α.blockStart t.val ≤ α.blockStart t'.val + j ∧
        α.blockStart t'.val + j < α.blockEnd t.val) := by
      intro hin
      have hlt : α.blockStart t'.val + j < n := by
        have := α.blockEnd_le_n t'.val; omega
      obtain ⟨u, _, huniq⟩ := α.exists_unique_block hlt
      have ht'u : t' = u := huniq t' ⟨by omega, by omega⟩
      have htu : t = u := huniq t hin
      exact h (ht'u.trans htu.symm)
    change σ (embedBlockFun α t τ _) = _
    rw [embedBlockFun_out α t τ _ hout]

/-- General criterion: right-composing `σ` with a permutation `ρ` preserves `invSetTilde G`
whenever every pair `(a, b)` inverted by `ρ` (`a < b ∧ ρ b < ρ a`) has non-adjacent images under `σ`. -/
lemma invSetTilde_mul_eq_of_inversions_nonadj {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj]
    (σ ρ : Equiv.Perm (Fin n))
    (hnonadj : ∀ a b : Fin n, a < b → ρ b < ρ a → ¬ G.Adj (σ (ρ a)) (σ (ρ b))) :
    invSetTilde G (σ * ρ) = invSetTilde G σ := by
  ext ⟨u, v⟩
  simp only [invSetTilde, Finset.mem_filter, mem_edgeSet]
  constructor
  · rintro ⟨⟨huv, hadj⟩, hinv⟩
    refine ⟨⟨huv, hadj⟩, ?_⟩
    by_contra hnot
    have hle : σ.symm u ≤ σ.symm v := not_lt.mp hnot
    have hlt : σ.symm u < σ.symm v := lt_of_le_of_ne hle (fun heq => ne_of_lt huv (σ.symm.injective heq))
    -- Let `a = (σ * ρ).symm v`, `b = (σ * ρ).symm u`; then `a < b` and `ρ a = σ.symm v > σ.symm u = ρ b`!
    have ha_lt_b : (σ * ρ).symm v < (σ * ρ).symm u := hinv
    have hρa : ρ ((σ * ρ).symm v) = σ.symm v := by
      simp [Equiv.Perm.mul_def]
    have hρb : ρ ((σ * ρ).symm u) = σ.symm u := by
      simp [Equiv.Perm.mul_def]
    have hbad := hnonadj ((σ * ρ).symm v) ((σ * ρ).symm u) ha_lt_b (by rw [hρa, hρb]; exact hlt)
    rw [hρa, hρb, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hbad
    exact hbad (G.symm.symm _ _ hadj)
  · rintro ⟨⟨huv, hadj⟩, hinv⟩
    refine ⟨⟨huv, hadj⟩, ?_⟩
    by_contra hnot
    have hle : (σ * ρ).symm u ≤ (σ * ρ).symm v := not_lt.mp hnot
    have hlt : (σ * ρ).symm u < (σ * ρ).symm v :=
      lt_of_le_of_ne hle (fun heq => ne_of_lt huv ((σ * ρ).symm.injective heq))
    have hρa : ρ ((σ * ρ).symm u) = σ.symm u := by simp [Equiv.Perm.mul_def]
    have hρb : ρ ((σ * ρ).symm v) = σ.symm v := by simp [Equiv.Perm.mul_def]
    have hbad := hnonadj ((σ * ρ).symm u) ((σ * ρ).symm v) hlt (by rw [hρa, hρb]; exact hinv)
    rw [hρa, hρb, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hbad
    exact hbad hadj

/-- Every pair `(a, b)` inverted by `embedBlockPerm α t τ` lies inside block `t` and corresponds
to a pair inverted by `τ`. -/
lemma embedBlockPerm_inversions {n : ℕ} (α : Composition n) (t : Fin α.parts.length)
    (τ : Equiv.Perm (Fin α.parts[t.val])) {a b : Fin n} (hab : a < b)
    (hinv : embedBlockPerm α t τ b < embedBlockPerm α t τ a) :
    (α.blockStart t.val ≤ a.val ∧ a.val < α.blockEnd t.val) ∧
    (α.blockStart t.val ≤ b.val ∧ b.val < α.blockEnd t.val) := by
  have hbe := α.blockEnd_eq_add t.isLt
  have ha_in_iff : ∀ x : Fin n,
      (α.blockStart t.val ≤ x.val ∧ x.val < α.blockEnd t.val) →
      α.blockStart t.val ≤ (embedBlockPerm α t τ x).val ∧
      (embedBlockPerm α t τ x).val < α.blockEnd t.val := by
    intro x hx
    change α.blockStart t.val ≤ (embedBlockFun α t τ x).val ∧
      (embedBlockFun α t τ x).val < α.blockEnd t.val
    rw [embedBlockFun_in α t τ x hx]
    have := (τ ⟨x.val - α.blockStart t.val, by omega⟩).isLt
    omega
  have hx_out : ∀ x : Fin n,
      ¬ (α.blockStart t.val ≤ x.val ∧ x.val < α.blockEnd t.val) →
      (embedBlockPerm α t τ x).val = x.val := by
    intro x hx
    change (embedBlockFun α t τ x).val = x.val
    rw [embedBlockFun_out α t τ x hx]
  by_cases ha : α.blockStart t.val ≤ a.val ∧ a.val < α.blockEnd t.val
  · by_cases hb : α.blockStart t.val ≤ b.val ∧ b.val < α.blockEnd t.val
    · exact ⟨ha, hb⟩
    · have := ha_in_iff a ha
      have := hx_out b hb
      have : a.val < b.val := hab
      have : (embedBlockPerm α t τ b).val < (embedBlockPerm α t τ a).val := hinv
      omega
  · by_cases hb : α.blockStart t.val ≤ b.val ∧ b.val < α.blockEnd t.val
    · have := ha_in_iff b hb
      have := hx_out a ha
      have : a.val < b.val := hab
      have : (embedBlockPerm α t τ b).val < (embedBlockPerm α t τ a).val := hinv
      omega
    · have := hx_out a ha
      have := hx_out b hb
      have : a.val < b.val := hab
      have : (embedBlockPerm α t τ b).val < (embedBlockPerm α t τ a).val := hinv
      omega

/-- The set of non-admissible block indices of `σ` under `α`. -/
def badBlocks {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj] (α : Composition n)
    (σ : Equiv.Perm (Fin n)) : Finset (Fin α.parts.length) :=
  Finset.univ.filter (fun t => ¬ IsAdmissibleSeg G (segOfPerm α σ t))

/-- The full-permutation sign-reversing involution `Φ_{G, α}` from the proof of Theorem 1:
acts by `phiSegPerm` on the first non-admissible segment `t₀ = min' (badBlocks G α σ)`,
and fixes `σ` when `σ ∈ N_{G, α}`. -/
def PhiPerm {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj] (α : Composition n)
    (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  if hbad : (badBlocks G α σ).Nonempty then
    let t0 := (badBlocks G α σ).min' hbad
    let τ0 : Equiv.Perm (Fin (segOfPerm α σ t0).length) := phiSegPerm G (segOfPerm α σ t0)
    let τ : Equiv.Perm (Fin α.parts[t0.val]) :=
      (finCongr (segOfPerm_length α σ t0).symm).trans (τ0.trans (finCongr (segOfPerm_length α σ t0)))
    σ * embedBlockPerm α t0 τ
  else
    σ

/-- Abstract block-level inversion preservation: right-composing `σ` with an embedded block
permutation `τ0` preserves `invSetTilde G` whenever every pair inverted by `τ0` is non-adjacent. -/
lemma invSetTilde_mul_embedBlockPerm_eq {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj]
    (α : Composition n) (σ : Equiv.Perm (Fin n)) (t0 : Fin α.parts.length)
    (τ0 : Equiv.Perm (Fin (segOfPerm α σ t0).length))
    (hτ0 : ∀ a b : Fin (segOfPerm α σ t0).length, a < b → τ0 b < τ0 a →
      ¬ G.Adj ((segOfPerm α σ t0)[(τ0 a).val]'(τ0 a).isLt)
              ((segOfPerm α σ t0)[(τ0 b).val]'(τ0 b).isLt)) :
    invSetTilde G (σ * embedBlockPerm α t0
      ((finCongr (segOfPerm_length α σ t0).symm).trans
        (τ0.trans (finCongr (segOfPerm_length α σ t0))))) = invSetTilde G σ := by
  set τ : Equiv.Perm (Fin α.parts[t0.val]) :=
    (finCongr (segOfPerm_length α σ t0).symm).trans (τ0.trans (finCongr (segOfPerm_length α σ t0)))
  apply invSetTilde_mul_eq_of_inversions_nonadj
  intro a b hab hinv
  obtain ⟨ha, hb⟩ := embedBlockPerm_inversions α t0 τ hab hinv
  have hbe := α.blockEnd_eq_add t0.isLt
  let ja : Fin (segOfPerm α σ t0).length :=
    ⟨a.val - α.blockStart t0.val, by rw [segOfPerm_length]; omega⟩
  let jb : Fin (segOfPerm α σ t0).length :=
    ⟨b.val - α.blockStart t0.val, by rw [segOfPerm_length]; omega⟩
  have hja_lt_jb : ja < jb := by
    show ja.val < jb.val
    dsimp only [ja, jb]
    have : a.val < b.val := hab
    omega
  have hfa : (embedBlockPerm α t0 τ a).val = α.blockStart t0.val + (τ0 ja).val := by
    change (embedBlockFun α t0 τ a).val = _
    rw [embedBlockFun_in α t0 τ a ha]
    rfl
  have hfb : (embedBlockPerm α t0 τ b).val = α.blockStart t0.val + (τ0 jb).val := by
    change (embedBlockFun α t0 τ b).val = _
    rw [embedBlockFun_in α t0 τ b hb]
    rfl
  have hτinv : τ0 jb < τ0 ja := by
    show (τ0 jb).val < (τ0 ja).val
    have : (embedBlockPerm α t0 τ b).val < (embedBlockPerm α t0 τ a).val := hinv
    omega
  have hnonadj := hτ0 ja jb hja_lt_jb hτinv
  have heq_a : (segOfPerm α σ t0)[(τ0 ja).val]'(τ0 ja).isLt = σ (embedBlockPerm α t0 τ a) := by
    rw [segOfPerm_getElem]
    congr 1
    exact Fin.ext hfa.symm
  have heq_b : (segOfPerm α σ t0)[(τ0 jb).val]'(τ0 jb).isLt = σ (embedBlockPerm α t0 τ b) := by
    rw [segOfPerm_getElem]
    congr 1
    exact Fin.ext hfb.symm
  rw [← heq_a, ← heq_b]
  exact hnonadj

/-- Exact preservation of `invSetTilde G` by `PhiPerm G α`. -/
lemma PhiPerm_invSetTilde {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj]
    (α : Composition n) (σ : Equiv.Perm (Fin n)) :
    invSetTilde G (PhiPerm G α σ) = invSetTilde G σ := by
  by_cases hbad : (badBlocks G α σ).Nonempty
  · unfold PhiPerm
    rw [dite_eq_left hbad]
    exact invSetTilde_mul_embedBlockPerm_eq G α σ ((badBlocks G α σ).min' hbad)
      (phiSegPerm G (segOfPerm α σ ((badBlocks G α σ).min' hbad)))
      (fun a b hab hinv => phiSegPerm_inversions_nonadj G _ hab hinv)
  · unfold PhiPerm; rw [dite_eq_right hbad]

/-- Exact preservation of `coInvSetColor G σ⁻¹` by `PhiPerm G α`. -/
lemma PhiPerm_coInvSet {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj]
    (α : Composition n) (σ : Equiv.Perm (Fin n)) :
    coInvSetColor G (permColor (PhiPerm G α σ).symm) = coInvSetColor G (permColor σ.symm) := by
  have h1 := invSetTilde_eq_sdiff_coInvSet G (PhiPerm G α σ)
  have h2 := invSetTilde_eq_sdiff_coInvSet G σ
  rw [PhiPerm_invSetTilde] at h1
  have hsdiff : edgeSet G \ coInvSetColor G (permColor (PhiPerm G α σ).symm) =
      edgeSet G \ coInvSetColor G (permColor σ.symm) := h1.symm.trans h2
  ext p
  by_cases hp : p ∈ edgeSet G
  · have hmem : p ∈ edgeSet G \ coInvSetColor G (permColor (PhiPerm G α σ).symm) ↔
        p ∈ edgeSet G \ coInvSetColor G (permColor σ.symm) := by rw [hsdiff]
    simp only [Finset.mem_sdiff, hp, true_and] at hmem
    tauto
  · have hsub1 := coInvSetColor_subset_edgeSet G (permColor (PhiPerm G α σ).symm)
    have hsub2 := coInvSetColor_subset_edgeSet G (permColor σ.symm)
    exact ⟨fun h => absurd (hsub1 h) hp, fun h => absurd (hsub2 h) hp⟩

/-- Decomposition `|(desTilde G σ) \ α.cset| = ∑ t, valleyIdx G (segOfPerm α σ t)`. -/
lemma card_desTilde_sdiff_cset {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj]
    (α : Composition n) (σ : Equiv.Perm (Fin n)) :
    (desTilde G σ \ α.cset).card = ∑ t : Fin α.parts.length, valleyIdx G (segOfPerm α σ t) := by
  have hcard : (desTilde G σ \ α.cset).card =
      (Finset.univ.sigma (fun t : Fin α.parts.length => desTildeSeg G (segOfPerm α σ t))).card := by
    let blockOf : ∀ i : Fin (n - 1), i ∉ α.cset → Fin α.parts.length :=
      fun i hi => Classical.choose ((α.not_mem_cset_iff_in_block i).mp hi)
    have hblockOf_spec : ∀ (i : Fin (n - 1)) (hi : i ∉ α.cset),
        α.blockStart (blockOf i hi).val ≤ i.val ∧ i.val + 1 < α.blockEnd (blockOf i hi).val :=
      fun i hi => Classical.choose_spec ((α.not_mem_cset_iff_in_block i).mp hi)
    refine Finset.card_bij
      (fun i hi => (⟨blockOf i (Finset.mem_sdiff.mp hi).2,
        i.val - α.blockStart (blockOf i (Finset.mem_sdiff.mp hi).2).val⟩ :
        Σ _ : Fin α.parts.length, ℕ))
      ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and]
      have hi1 := (Finset.mem_sdiff.mp hi).1
      have hi2 := (Finset.mem_sdiff.mp hi).2
      set t := blockOf i hi2
      have ht : α.blockStart t.val ≤ i.val ∧ i.val + 1 < α.blockEnd t.val := hblockOf_spec i hi2
      rw [mem_desTildeSeg_iff]
      have hbe := α.blockEnd_eq_add t.isLt
      have hlen : i.val - α.blockStart t.val + 1 < (segOfPerm α σ t).length := by
        rw [segOfPerm_length]; omega
      refine ⟨hlen, ?_⟩
      rw [segOfPerm_getElem, segOfPerm_getElem]
      have hdes := (mem_desTilde_iff G σ i).mp hi1
      have e1 : α.blockStart t.val + (i.val - α.blockStart t.val + 1) = i.val + 1 := by omega
      have e2 : α.blockStart t.val + (i.val - α.blockStart t.val) = i.val := by omega
      simpa [e1, e2] using hdes
    · intro i1 hi1 i2 hi2 heq
      set t1 := blockOf i1 (Finset.mem_sdiff.mp hi1).2
      set t2 := blockOf i2 (Finset.mem_sdiff.mp hi2).2
      have ht1 : α.blockStart t1.val ≤ i1.val ∧ i1.val + 1 < α.blockEnd t1.val :=
        hblockOf_spec i1 (Finset.mem_sdiff.mp hi1).2
      have ht2 : α.blockStart t2.val ≤ i2.val ∧ i2.val + 1 < α.blockEnd t2.val :=
        hblockOf_spec i2 (Finset.mem_sdiff.mp hi2).2
      have ht_eq : t1 = t2 := congrArg Sigma.fst heq
      have hval_eq : i1.val - α.blockStart t1.val = i2.val - α.blockStart t2.val :=
        eq_of_heq (Sigma.mk.inj heq).2
      rw [ht_eq] at hval_eq ht1
      exact Fin.ext (by omega)
    · rintro ⟨t, j⟩ hj
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, mem_desTildeSeg_iff] at hj
      obtain ⟨hj_lt, hdes⟩ := hj
      rw [segOfPerm_length] at hj_lt
      have hbe := α.blockEnd_eq_add t.isLt
      have hbn := α.blockEnd_le_n t.val
      let i : Fin (n - 1) := ⟨α.blockStart t.val + j, by omega⟩
      have hi_not : i ∉ α.cset := by
        rw [α.not_mem_cset_iff_in_block]
        exact ⟨t, by simp [i], by simp [i]; omega⟩
      have hi_des : i ∈ desTilde G σ := by
        rw [mem_desTilde_iff]
        rw [segOfPerm_getElem, segOfPerm_getElem] at hdes
        simpa [i, Nat.add_assoc] using hdes
      refine ⟨i, Finset.mem_sdiff.mpr ⟨hi_des, hi_not⟩, ?_⟩
      set t' := blockOf i hi_not
      have ht' : α.blockStart t'.val ≤ i.val ∧ i.val + 1 < α.blockEnd t'.val := hblockOf_spec i hi_not
      obtain ⟨u, _, huniq⟩ := α.exists_unique_block (show i.val < n by simp [i]; omega)
      have ht_eq : t' = t :=
        (huniq t' ⟨ht'.1, by omega⟩).trans (huniq t ⟨by simp [i], by simp [i]; omega⟩).symm
      refine Sigma.ext ht_eq ?_
      apply heq_of_eq
      change i.val - α.blockStart t'.val = j
      rw [ht_eq]
      simp [i]
  rw [hcard, Finset.card_sigma]
  rfl

/-- Segments of `PhiPerm G α σ`: when `badBlocks G α σ` is nonempty with minimum `t₀`,
segment `t₀` becomes `phiSeg G (segOfPerm α σ t₀)` and all other segments are unchanged. -/
lemma segOfPerm_PhiPerm {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj]
    (α : Composition n) (σ : Equiv.Perm (Fin n)) (hbad : (badBlocks G α σ).Nonempty)
    (t : Fin α.parts.length) :
    segOfPerm α (PhiPerm G α σ) t =
      if t = (badBlocks G α σ).min' hbad then
        phiSeg G (segOfPerm α σ ((badBlocks G α σ).min' hbad))
      else segOfPerm α σ t := by
  unfold PhiPerm
  rw [dite_eq_left hbad, segOfPerm_mul_embedBlockPerm]
  split_ifs with h
  · subst h
    set t0 := (badBlocks G α σ).min' hbad
    refine List.ext_getElem (by simp [phiSeg]) (fun j hj1 hj2 => ?_)
    simp [phiSeg, permuteList]
  · rfl

/-- Full specification of `PhiPerm G α` on unimodal permutations for a naturally labelled
co-comparability graph `G`. -/
theorem PhiPerm_spec {n : ℕ} {G : LabelledGraph n} [DecidableRel G.Adj] (hG : IsCoComp G)
    (α : Composition n) {σ : Equiv.Perm (Fin n)} (hu : α.IsUnimodalSet (desTilde G σ)) :
    α.IsUnimodalSet (desTilde G (PhiPerm G α σ)) ∧
    coInvSetColor G (permColor (PhiPerm G α σ).symm) = coInvSetColor G (permColor σ.symm) ∧
    PhiPerm G α (PhiPerm G α σ) = σ ∧
    (PhiPerm G α σ = σ ↔ σ ∈ NSet G α) ∧
    (σ ∉ NSet G α →
      (-1 : ℚ) ^ (desTilde G (PhiPerm G α σ) \ α.cset).card =
        - ((-1 : ℚ) ^ (desTilde G σ \ α.cset).card)) := by
  have hseg_u : ∀ t : Fin α.parts.length, IsUnimodalSeg G (segOfPerm α σ t) :=
    (isUnimodalSet_desTilde_iff G α σ).mp hu
  by_cases hbad : (badBlocks G α σ).Nonempty
  · set t0 := (badBlocks G α σ).min' hbad
    have ht0_notadm : ¬ IsAdmissibleSeg G (segOfPerm α σ t0) :=
      (Finset.mem_filter.mp (Finset.min'_mem _ hbad)).2
    have hspec0 := phiSeg_spec hG (hseg_u t0)
    have hnotN : σ ∉ NSet G α := by
      rw [mem_NSet_iff]
      intro hall
      exact ht0_notadm (hall t0)
    -- Unimodality of `PhiPerm G α σ`
    have hu' : α.IsUnimodalSet (desTilde G (PhiPerm G α σ)) := by
      rw [isUnimodalSet_desTilde_iff]
      intro t
      rw [segOfPerm_PhiPerm G α σ hbad t]
      split_ifs with ht
      · exact hspec0.1
      · exact hseg_u t
    -- `badBlocks` is unchanged because `phiSeg` preserves non-admissibility on `t0`
    have hbad_eq : badBlocks G α (PhiPerm G α σ) = badBlocks G α σ := by
      ext t
      simp only [badBlocks, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [segOfPerm_PhiPerm G α σ hbad t]
      split_ifs with ht
      · subst ht
        have hnotadm' : ¬ IsAdmissibleSeg G (phiSeg G (segOfPerm α σ t0)) := by
          intro hadm'
          have hfix := (phiSeg_spec hG hspec0.1).2.2.1.mpr hadm'
          rw [hspec0.2.1] at hfix
          exact ht0_notadm (hspec0.2.2.1.mp hfix.symm)
        exact ⟨fun _ => ht0_notadm, fun _ => hnotadm'⟩
      · rfl
    -- Involution: comparing all segments shows `PhiPerm (PhiPerm σ) = σ`
    have hinv : PhiPerm G α (PhiPerm G α σ) = σ := by
      have hbad' : (badBlocks G α (PhiPerm G α σ)).Nonempty := hbad_eq.symm ▸ hbad
      have hmin' : (badBlocks G α (PhiPerm G α σ)).min' hbad' = t0 := by
        simp [hbad_eq, t0]
      -- Show `∀ t, segOfPerm α (PhiPerm (PhiPerm σ)) t = segOfPerm α σ t`
      have hsegs : ∀ t : Fin α.parts.length,
          segOfPerm α (PhiPerm G α (PhiPerm G α σ)) t = segOfPerm α σ t := by
        intro t
        rw [segOfPerm_PhiPerm G α (PhiPerm G α σ) hbad' t, hmin']
        split_ifs with ht
        · subst ht
          rw [segOfPerm_PhiPerm G α σ hbad t0, ite_eq_left rfl]
          exact hspec0.2.1
        · rw [segOfPerm_PhiPerm G α σ hbad t, ite_eq_right ht]
      -- Two permutations with identical segments are equal
      ext i
      obtain ⟨t, ⟨hts, hte⟩, _⟩ := α.exists_unique_block i.isLt
      have hbe := α.blockEnd_eq_add t.isLt
      have hj : i.val - α.blockStart t.val < (segOfPerm α σ t).length := by
        rw [segOfPerm_length]; omega
      have heq := congrArg (fun l => l[i.val - α.blockStart t.val]?) (hsegs t)
      have hj1 : i.val - α.blockStart t.val < (segOfPerm α (PhiPerm G α (PhiPerm G α σ)) t).length := by
        rw [segOfPerm_length]; rw [segOfPerm_length] at hj; exact hj
      rw [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj, Option.some.injEq,
          segOfPerm_getElem, segOfPerm_getElem] at heq
      have hidx : (⟨α.blockStart t.val + (i.val - α.blockStart t.val), by
          have := α.blockEnd_le_n t.val; omega⟩ : Fin n) = i :=
        Fin.ext (by dsimp only; omega)
      simpa [hidx] using congrArg Fin.val heq
    -- Sign reversal
    have hsign : (-1 : ℚ) ^ (desTilde G (PhiPerm G α σ) \ α.cset).card =
        - ((-1 : ℚ) ^ (desTilde G σ \ α.cset).card) := by
      rw [card_desTilde_sdiff_cset, card_desTilde_sdiff_cset]
      have hdiff : ∑ t : Fin α.parts.length, valleyIdx G (segOfPerm α (PhiPerm G α σ) t) +
          valleyIdx G (segOfPerm α σ t0) =
          ∑ t : Fin α.parts.length, valleyIdx G (segOfPerm α σ t) +
          valleyIdx G (phiSeg G (segOfPerm α σ t0)) := by
        have h1 := Finset.add_sum_erase Finset.univ
          (fun t : Fin α.parts.length => valleyIdx G (segOfPerm α (PhiPerm G α σ) t))
          (Finset.mem_univ t0)
        have h2 := Finset.add_sum_erase Finset.univ
          (fun t : Fin α.parts.length => valleyIdx G (segOfPerm α σ t))
          (Finset.mem_univ t0)
        have herase : ∑ t ∈ Finset.univ.erase t0, valleyIdx G (segOfPerm α (PhiPerm G α σ) t) =
            ∑ t ∈ Finset.univ.erase t0, valleyIdx G (segOfPerm α σ t) := by
          apply Finset.sum_congr rfl
          intro t ht
          have hne : t ≠ t0 := (Finset.mem_erase.mp ht).1
          rw [segOfPerm_PhiPerm G α σ hbad t, ite_eq_right hne]
        have ht0_seg : segOfPerm α (PhiPerm G α σ) t0 = phiSeg G (segOfPerm α σ t0) := by
          rw [segOfPerm_PhiPerm G α σ hbad t0, ite_eq_left rfl]
        rw [← h1, ← h2, herase, ht0_seg]
        omega
      rcases hspec0.2.2.2 ht0_notadm with hinc | hdec
      · have htot : ∑ t : Fin α.parts.length, valleyIdx G (segOfPerm α (PhiPerm G α σ) t) =
            (∑ t : Fin α.parts.length, valleyIdx G (segOfPerm α σ t)) + 1 := by omega
        rw [htot, pow_succ]
        ring
      · have htot : (∑ t : Fin α.parts.length, valleyIdx G (segOfPerm α (PhiPerm G α σ) t)) + 1 =
            ∑ t : Fin α.parts.length, valleyIdx G (segOfPerm α σ t) := by omega
        rw [← htot, pow_succ]
        ring
    -- Not a fixed point
    have hne : PhiPerm G α σ ≠ σ := by
      intro heq
      have h1 : (-1 : ℚ) ^ (desTilde G σ \ α.cset).card =
          - ((-1 : ℚ) ^ (desTilde G σ \ α.cset).card) := by
        simpa [heq] using hsign
      have hpow_ne : ((-1 : ℚ) ^ (desTilde G σ \ α.cset).card) ≠ 0 := by
        apply pow_ne_zero; norm_num
      have : (2 : ℚ) * (-1 : ℚ) ^ (desTilde G σ \ α.cset).card = 0 := by linarith
      exact hpow_ne (by linarith)
    exact ⟨hu', PhiPerm_coInvSet G α σ, hinv,
      ⟨fun h => absurd h hne, fun h => absurd h hnotN⟩, fun _ => hsign⟩
  · -- Fixed point: `badBlocks G α σ = ∅`, so `σ ∈ NSet G α`
    have hinN : σ ∈ NSet G α := by
      rw [mem_NSet_iff]
      intro t
      by_contra hnot
      exact hbad ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hnot⟩⟩
    have hfix : PhiPerm G α σ = σ := by
      unfold PhiPerm
      rw [dite_eq_right hbad]
    exact ⟨hfix.symm ▸ hu, by rw [hfix], by rw [hfix, hfix],
      ⟨fun _ => hinN, fun _ => hfix⟩, fun h => absurd hinN h⟩

/-! ## Main Cancellation Theorem for Theorem 1 (Conjecture 11.4) -/

/-- General finite-set sign-reversing involution cancellation lemma over any ring `R`
(with `2` a non-zero-divisor, here `ℚ`). -/
lemma sum_sign_reversing_involution {α : Type*} [DecidableEq α]
    (A : Finset α) (f : α → α) (sgn : α → ℚ) (Fix : Finset α)
    (hFix_sub : Fix ⊆ A)
    (hclosed : ∀ x ∈ A, f x ∈ A)
    (hinv : ∀ x ∈ A, f (f x) = x)
    (hfix : ∀ x ∈ A, f x = x ↔ x ∈ Fix)
    (hneg : ∀ x ∈ A, x ∉ Fix → sgn (f x) = - sgn x) :
    ∑ x ∈ A, sgn x = ∑ x ∈ Fix, sgn x := by
  have hsplit : ∑ x ∈ A, sgn x = ∑ x ∈ Fix, sgn x + ∑ x ∈ A \ Fix, sgn x := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hFix_sub]
  rw [hsplit]
  suffices hzero : ∑ x ∈ A \ Fix, sgn x = 0 by linarith
  have hclosed' : ∀ x ∈ A \ Fix, f x ∈ A \ Fix := by
    intro x hx
    rw [Finset.mem_sdiff] at hx ⊢
    refine ⟨hclosed x hx.1, fun hf => ?_⟩
    have := (hfix (f x) (hclosed x hx.1)).mpr hf
    rw [hinv x hx.1] at this
    exact hx.2 ((hfix x hx.1).mp this.symm)
  have hsum_eq : ∑ x ∈ A \ Fix, sgn (f x) = ∑ x ∈ A \ Fix, sgn x := by
    refine Finset.sum_bij (fun x _ => f x) hclosed' ?_ ?_ (fun _ _ => rfl)
    · intro a ha b hb hab
      have ha' := (Finset.mem_sdiff.mp ha).1
      have hb' := (Finset.mem_sdiff.mp hb).1
      rw [← hinv a ha', ← hinv b hb', hab]
    · intro y hy
      refine ⟨f y, hclosed' y hy, hinv y (Finset.mem_sdiff.mp hy).1⟩
  have hsum_neg : ∑ x ∈ A \ Fix, sgn (f x) = - ∑ x ∈ A \ Fix, sgn x := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mem_sdiff] at hx
    exact hneg x hx.1 hx.2
  linarith

/-- Core cancellation theorem in the proof of Theorem 1 (Conjecture 11.4):
for any naturally labelled co-comparability graph `G = Inc(P)`, any edge set `S`, and any
composition `α` of `n`,
`∑_{σ ∈ A_{G, S, α}} (-1)^{|widetilde{Des}_G(σ) \ cset(α)|} = #{σ ∈ N_{G, α} | CoInv_G(σ⁻¹) = S}`. -/
theorem sum_unimodal_sign_eq_card_N {n : ℕ} {G : LabelledGraph n} [DecidableRel G.Adj]
    (hG : IsCoComp G) (S : Finset (Fin n × Fin n)) (α : Composition n) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
        coInvSetColor G (permColor σ.symm) = S ∧ α.IsUnimodalSet (desTilde G σ)),
      (-1 : ℚ) ^ (desTilde G σ \ α.cset).card =
      (((NSet G α).filter (fun σ => coInvSetColor G (permColor σ.symm) = S)).card : ℚ) := by
  set A := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
    coInvSetColor G (permColor σ.symm) = S ∧ α.IsUnimodalSet (desTilde G σ))
  set Fix := (NSet G α).filter (fun σ => coInvSetColor G (permColor σ.symm) = S)
  have hFix_sub : Fix ⊆ A := by
    intro σ hσ
    simp only [Fix, NSet, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hσ.2, ?_⟩
    rw [isUnimodalSet_desTilde_iff]
    exact fun t => (hσ.1 t).toUnimodal
  have hcancel := sum_sign_reversing_involution A (PhiPerm G α)
    (fun σ => (-1 : ℚ) ^ (desTilde G σ \ α.cset).card) Fix hFix_sub
    (fun σ hσ => by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      have hsp := PhiPerm_spec hG α hσ.2
      exact ⟨hsp.2.1.trans hσ.1, hsp.1⟩)
    (fun σ hσ => by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      exact (PhiPerm_spec hG α hσ.2).2.2.1)
    (fun σ hσ => by
      simp only [A, Fix, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      rw [(PhiPerm_spec hG α hσ.2).2.2.2.1]
      exact ⟨fun h => ⟨h, hσ.1⟩, fun h => h.1⟩)
    (fun σ hσ hnotFix => by
      simp only [A, Fix, Finset.mem_filter, Finset.mem_univ, true_and] at hσ hnotFix
      have hnotN : σ ∉ NSet G α := fun hN => hnotFix ⟨hN, hσ.1⟩
      exact (PhiPerm_spec hG α hσ.2).2.2.2.2 hnotN)
  rw [hcancel]
  -- Every `σ ∈ Fix` has `desTilde G σ \ α.cset = ∅`, hence sign `(-1)^0 = 1`.
  have hone : ∀ σ ∈ Fix, (-1 : ℚ) ^ (desTilde G σ \ α.cset).card = 1 := by
    intro σ hσ
    have hN : σ ∈ NSet G α := (Finset.mem_filter.mp hσ).1
    rw [mem_NSet_iff] at hN
    have hzero : (desTilde G σ \ α.cset).card = 0 := by
      rw [card_desTilde_sdiff_cset]
      apply Finset.sum_eq_zero
      intro t _
      exact ((case3_iff_isAdmissibleSeg G (hN t).toUnimodal).mpr (hN t)).2
    rw [hzero, pow_zero]
  rw [Finset.sum_congr rfl hone, Finset.sum_const, nsmul_eq_mul, mul_one]

end DAdderioDyck
