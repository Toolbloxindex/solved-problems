module

public import Mathlib.Analysis.Real.Sqrt
public import BlachereScenery.Unfolding

/-!
# Lemma 3: Cut-Insertion Injection across Edge `(k, k + 1)`

This file formalizes right cuts `C_n(s)` and Lemma 3 of `RESULT.md` verbatim:
- Right cuts `IsRightCut s k` (`max_{i ≤ k} s_i = s_k < min_{j > k} s_j`) and `cuts s : Finset (Fin n)`.
- Prefix reversal `revHalf s k : Path k` and suffix shift `fwdHalf s k : Path (n - k - 1)`.
- Cut-insertion map `insertCut s k = (s', spans_x, spans_y)` applying Lemma 2 to both halves
  and inserting a right step at `k`.
- Exact injectivity given `(s', spans_x, spans_y, s.step k)`.
- Exact range increase bound `R(s') ≤ R(s) + L + D + 3`.
- Exact weight bound `W_w(s) ≤ M * ρ^L * W_w(s')` for `4/5 < p < 1`, `0 ≤ ε < 1`,
  where `ρ = 2 * √((1 - p) / p) < 1` and
  `M = 8 * max{(1 - ε) p, (1 - ε)(1 - p), ε} / ((1 - ε) p)`.
- Exact new-cut bound `|C_n(s') \ C_n(s)| ≤ 3 * (L + 1)` via the three-region level partition.
-/

@[expose] public section

namespace BlachereScenery

open scoped BigOperators

/-! ## 1. Right Cuts `C_n(s)` -/

/-- A time `k ∈ Fin n` is a right cut of `s : Path n` iff `max_{i ≤ k} s_i = s_k < min_{j > k} s_j`. -/
def IsRightCut {n : ℕ} (s : Path n) (k : Fin n) : Prop :=
  (∀ i : Fin (n + 1), i ≤ k.castSucc → s i ≤ s k.castSucc) ∧
  (∀ j : Fin (n + 1), k.castSucc < j → s k.castSucc < s j)

instance {n : ℕ} (s : Path n) (k : Fin n) : Decidable (IsRightCut s k) := by
  unfold IsRightCut; infer_instance

/-- The set `C_n(s)` of right cut times of `s : Path n`. -/
def cuts {n : ℕ} (s : Path n) : Finset (Fin n) :=
  Finset.univ.filter (fun k => IsRightCut s k)

lemma mem_cuts_iff {n : ℕ} {s : Path n} {k : Fin n} :
    k ∈ cuts s ↔ IsRightCut s k := by
  simp [cuts]

lemma step_eq_right_of_isRightCut {n : ℕ} {s : Path n} {k : Fin n} (hk : IsRightCut s k) :
    s.step k = .right := by
  have hlt : s k.castSucc < s k.succ := hk.2 k.succ k.castSucc_lt_succ
  have hstep := s.step_toInt k
  have hbound := (s.step k).abs_toInt_le
  cases h : s.step k
  · rw [h] at hstep; change (-1 : ℤ) = s k.succ - s k.castSucc at hstep; omega
  · rw [h] at hstep; change (0 : ℤ) = s k.succ - s k.castSucc at hstep; omega
  · rfl

lemma strictMono_val_on_cuts {n : ℕ} (s : Path n) {k₁ k₂ : Fin n}
    (hk₁ : k₁ ∈ cuts s) (hlt : k₁ < k₂) : s k₁.castSucc < s k₂.castSucc := by
  have hc₁ := mem_cuts_iff.mp hk₁
  exact hc₁.2 k₂.castSucc (by
    change k₁.val < k₂.val
    exact hlt)

lemma injOn_val_cuts {n : ℕ} (s : Path n) :
    Set.InjOn (fun k : Fin n => s k.castSucc) (cuts s : Set (Fin n)) := by
  intro k₁ hk₁ k₂ hk₂ heq
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exfalso; exact ne_of_lt (strictMono_val_on_cuts s hk₁ hlt) heq
  · rfl
  · exfalso; exact ne_of_gt (strictMono_val_on_cuts s hk₂ hgt) heq

lemma card_le_of_injOn_Icc {α : Type*} [DecidableEq α] (T : Finset α) (f : α → ℤ)
    (lo hi : ℤ) (bound : ℕ)
    (hinj : Set.InjOn f (T : Set α))
    (hmem : ∀ x ∈ T, lo ≤ f x ∧ f x ≤ hi)
    (hbd : hi - lo + 1 ≤ (bound : ℤ)) :
    T.card ≤ bound := by
  have hsub : T.image f ⊆ Finset.Icc lo hi := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
    exact Finset.mem_Icc.mpr (hmem x hx)
  calc T.card = (T.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Icc lo hi).card := Finset.card_le_card hsub
    _ = (hi + 1 - lo).toNat := Int.card_Icc lo hi
    _ ≤ bound := by omega

/-! ## 2. Prefix Reversal `revHalf` and Suffix Shift `fwdHalf` -/

/-- Reverse prefix `x_j = s_k - s_{k - j}` for `0 ≤ j ≤ k`. -/
def revHalf {n : ℕ} (s : Path n) (k : Fin n) : Path k.val where
  val j := s k.castSucc - s ⟨k.val - j.val, by omega⟩
  start := by
    have hidx : (⟨k.val - (0 : Fin (k.val + 1)).val, by omega⟩ : Fin (n + 1)) = k.castSucc :=
      Fin.ext (by simp)
    rw [hidx, sub_self]
  step_bound i := by
    let m : Fin n := ⟨k.val - 1 - i.val, by omega⟩
    have h1 : (⟨k.val - i.succ.val, by omega⟩ : Fin (n + 1)) = m.castSucc :=
      Fin.ext (by simp [m, Fin.val_succ]; omega)
    have h2 : (⟨k.val - i.castSucc.val, by omega⟩ : Fin (n + 1)) = m.succ :=
      Fin.ext (by simp [m, Fin.val_castSucc]; omega)
    rw [h1, h2]
    have halg : (s k.castSucc - s m.castSucc) - (s k.castSucc - s m.succ) =
        s m.succ - s m.castSucc := by ring
    rw [halg]
    exact s.step_bound m

/-- Forward suffix `y_j = s_{k + 1 + j} - s_{k + 1}` for `0 ≤ j ≤ n - k - 1`. -/
def fwdHalf {n : ℕ} (s : Path n) (k : Fin n) : Path (n - k.val - 1) where
  val j := s ⟨k.val + 1 + j.val, by omega⟩ - s k.succ
  start := by
    have hidx : (⟨k.val + 1 + (0 : Fin (n - k.val - 1 + 1)).val, by omega⟩ : Fin (n + 1)) = k.succ :=
      Fin.ext (by simp)
    rw [hidx, sub_self]
  step_bound i := by
    let m : Fin n := ⟨k.val + 1 + i.val, by omega⟩
    have h1 : (⟨k.val + 1 + i.succ.val, by omega⟩ : Fin (n + 1)) = m.succ :=
      Fin.ext (by simp [m, Fin.val_succ]; omega)
    have h2 : (⟨k.val + 1 + i.castSucc.val, by omega⟩ : Fin (n + 1)) = m.castSucc :=
      Fin.ext (by simp [m, Fin.val_castSucc])
    rw [h1, h2]
    have halg : (s m.succ - s k.succ) - (s m.castSucc - s k.succ) =
        s m.succ - s m.castSucc := by ring
    rw [halg]
    exact s.step_bound m

lemma revHalf_step {n : ℕ} (s : Path n) (k : Fin n) (i : Fin k.val) :
    (revHalf s k).step i = s.step ⟨k.val - 1 - i.val, by omega⟩ := by
  unfold Path.step
  congr 1
  change (s k.castSucc - s ⟨k.val - i.succ.val, by omega⟩) -
      (s k.castSucc - s ⟨k.val - i.castSucc.val, by omega⟩) =
    s (⟨k.val - 1 - i.val, by omega⟩ : Fin n).succ -
    s (⟨k.val - 1 - i.val, by omega⟩ : Fin n).castSucc
  have h1 : (⟨k.val - i.succ.val, by omega⟩ : Fin (n + 1)) =
      (⟨k.val - 1 - i.val, by omega⟩ : Fin n).castSucc :=
    Fin.ext (by simp [Fin.val_succ]; omega)
  have h2 : (⟨k.val - i.castSucc.val, by omega⟩ : Fin (n + 1)) =
      (⟨k.val - 1 - i.val, by omega⟩ : Fin n).succ :=
    Fin.ext (by simp [Fin.val_castSucc]; omega)
  rw [h1, h2]
  ring

lemma fwdHalf_step {n : ℕ} (s : Path n) (k : Fin n) (i : Fin (n - k.val - 1)) :
    (fwdHalf s k).step i = s.step ⟨k.val + 1 + i.val, by omega⟩ := by
  unfold Path.step
  congr 1
  change (s ⟨k.val + 1 + i.succ.val, by omega⟩ - s k.succ) -
      (s ⟨k.val + 1 + i.castSucc.val, by omega⟩ - s k.succ) =
    s (⟨k.val + 1 + i.val, by omega⟩ : Fin n).succ -
    s (⟨k.val + 1 + i.val, by omega⟩ : Fin n).castSucc
  have h1 : (⟨k.val + 1 + i.succ.val, by omega⟩ : Fin (n + 1)) =
      (⟨k.val + 1 + i.val, by omega⟩ : Fin n).succ :=
    Fin.ext (by simp [Fin.val_succ]; omega)
  have h2 : (⟨k.val + 1 + i.castSucc.val, by omega⟩ : Fin (n + 1)) =
      (⟨k.val + 1 + i.val, by omega⟩ : Fin n).castSucc :=
    Fin.ext (by simp [Fin.val_castSucc])
  rw [h1, h2]
  ring

lemma walkProb_split_at (p eps : ℝ) {n : ℕ} (s : Path n) (k : Fin n) :
    s.walkProb p eps =
      (revHalf s k).walkProb p eps * stepProb p eps (s.step k) * (fwdHalf s k).walkProb p eps := by
  unfold Path.walkProb
  let S1 : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < k.val)
  let S2 : Finset (Fin n) := {k}
  let S3 : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => k.val < i.val)
  have hpart : (Finset.univ : Finset (Fin n)) = (S1 ∪ S2) ∪ S3 := by
    ext i
    simp only [S1, S2, S3, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
      Finset.mem_singleton, true_and, true_iff]
    rcases lt_trichotomy i.val k.val with h | h | h
    · left; left; exact h
    · left; right; exact Fin.ext h
    · right; exact h
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hi1 hi2
    rw [hi2] at hi1; exact lt_irrefl _ hi1
  have hd123 : Disjoint (S1 ∪ S2) S3 := by
    rw [Finset.disjoint_left]
    intro i hi12 hi3
    simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hi12 hi3
    rcases hi12 with h1 | rfl
    · omega
    · exact lt_irrefl _ hi3
  rw [hpart, Finset.prod_union hd123, Finset.prod_union hd12, Finset.prod_singleton]
  congr 1
  · congr 1
    refine Finset.prod_bij
      (fun i hi => (⟨k.val - 1 - i.val, by have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin k.val))
      (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb hab => by
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        have hv := congrArg Fin.val hab
        dsimp at hv
        exact Fin.ext (by omega))
      (fun j _ => ⟨⟨k.val - 1 - j.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
        Fin.ext (by dsimp; omega)⟩)
      (fun i hi => by
        have hi' := (Finset.mem_filter.mp hi).2
        rw [revHalf_step]
        congr 2
        exact Fin.ext (by dsimp; omega))
  · refine Finset.prod_bij
      (fun i hi => (⟨i.val - k.val - 1, by have := (Finset.mem_filter.mp hi).2; omega⟩ :
        Fin (n - k.val - 1)))
      (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb hab => by
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        have hv := congrArg Fin.val hab
        dsimp at hv
        exact Fin.ext (by omega))
      (fun j _ => ⟨⟨k.val + 1 + j.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
        Fin.ext (by dsimp; omega)⟩)
      (fun i hi => by
        have hi' := (Finset.mem_filter.mp hi).2
        rw [fwdHalf_step]
        congr 2
        exact Fin.ext (by dsimp; omega))

/-! ## 3. Cut-Insertion Map and Exact Inverse -/

/-- Raw position function of the cut-inserted path `s'`. -/
def insertCutVal {n : ℕ} (s : Path n) (k : Fin n) : Fin (n + 1) → ℤ :=
  let ux := unfoldPath (revHalf s k)
  let uy := unfoldPath (fwdHalf s k)
  fun i =>
    if hi : i.val ≤ k.val then
      ux (Fin.last k.val) - ux ⟨k.val - i.val, by omega⟩
    else
      ux (Fin.last k.val) + 1 + uy ⟨i.val - k.val - 1, by omega⟩

/-- Cut-inserted path `s' : Path n` across edge `(k, k + 1)`. -/
def insertCutPath {n : ℕ} (s : Path n) (k : Fin n) : Path n where
  val := insertCutVal s k
  start := by
    unfold insertCutVal
    have h0 : (0 : Fin (n + 1)).val ≤ k.val := Nat.zero_le _
    rw [dite_eq_left h0]
    have hidx : (⟨k.val - (0 : Fin (n + 1)).val, by omega⟩ : Fin (k.val + 1)) = Fin.last k.val :=
      Fin.ext (by simp)
    rw [hidx, sub_self]
  step_bound i := by
    unfold insertCutVal
    by_cases hlt : i.val < k.val
    · have h1 : i.succ.val ≤ k.val := by simp [Fin.val_succ]; omega
      have h2 : i.castSucc.val ≤ k.val := by simp [Fin.val_castSucc]; omega
      rw [dite_eq_left h1, dite_eq_left h2]
      let m : Fin k.val := ⟨k.val - 1 - i.val, by omega⟩
      have hm1 : (⟨k.val - i.succ.val, by omega⟩ : Fin (k.val + 1)) = m.castSucc :=
        Fin.ext (by simp [m, Fin.val_succ]; omega)
      have hm2 : (⟨k.val - i.castSucc.val, by omega⟩ : Fin (k.val + 1)) = m.succ :=
        Fin.ext (by simp [m, Fin.val_castSucc]; omega)
      rw [hm1, hm2]
      have halg : (unfoldPath (revHalf s k) (Fin.last k.val) - unfoldPath (revHalf s k) m.castSucc) -
          (unfoldPath (revHalf s k) (Fin.last k.val) - unfoldPath (revHalf s k) m.succ) =
          unfoldPath (revHalf s k) m.succ - unfoldPath (revHalf s k) m.castSucc := by ring
      rw [halg]
      exact (unfoldPath (revHalf s k)).step_bound m
    · by_cases heq : i.val = k.val
      · have h1 : ¬ i.succ.val ≤ k.val := by simp [Fin.val_succ]; omega
        have h2 : i.castSucc.val ≤ k.val := by simp [Fin.val_castSucc]; omega
        rw [dite_eq_right h1, dite_eq_left h2]
        have hy0 : (⟨i.succ.val - k.val - 1, by omega⟩ : Fin (n - k.val - 1 + 1)) = 0 :=
          Fin.ext (by simp [Fin.val_succ]; omega)
        have hx0 : (⟨k.val - i.castSucc.val, by omega⟩ : Fin (k.val + 1)) = 0 :=
          Fin.ext (by simp [Fin.val_castSucc]; omega)
        rw [hy0, hx0, (unfoldPath (fwdHalf s k)).start, (unfoldPath (revHalf s k)).start]
        norm_num
      · have h1 : ¬ i.succ.val ≤ k.val := by simp [Fin.val_succ]; omega
        have h2 : ¬ i.castSucc.val ≤ k.val := by simp [Fin.val_castSucc]; omega
        rw [dite_eq_right h1, dite_eq_right h2]
        let m : Fin (n - k.val - 1) := ⟨i.val - k.val - 1, by omega⟩
        have hm1 : (⟨i.succ.val - k.val - 1, by omega⟩ : Fin (n - k.val - 1 + 1)) = m.succ :=
          Fin.ext (by simp [m, Fin.val_succ]; omega)
        have hm2 : (⟨i.castSucc.val - k.val - 1, by omega⟩ : Fin (n - k.val - 1 + 1)) = m.castSucc :=
          Fin.ext (by simp [m, Fin.val_castSucc])
        rw [hm1, hm2]
        have halg : (unfoldPath (revHalf s k) (Fin.last k.val) + 1 + unfoldPath (fwdHalf s k) m.succ) -
            (unfoldPath (revHalf s k) (Fin.last k.val) + 1 + unfoldPath (fwdHalf s k) m.castSucc) =
            unfoldPath (fwdHalf s k) m.succ - unfoldPath (fwdHalf s k) m.castSucc := by ring
        rw [halg]
        exact (unfoldPath (fwdHalf s k)).step_bound m

/-- Complete cut-insertion output `(s', spans_x, spans_y)`. -/
def insertCut {n : ℕ} (s : Path n) (k : Fin n) : Path n × List ℕ × List ℕ :=
  (insertCutPath s k, unfoldSpans (revHalf s k), unfoldSpans (fwdHalf s k))

lemma insertCutPath_at_k {n : ℕ} (s : Path n) (k : Fin n) :
    insertCutPath s k k.castSucc = unfoldPath (revHalf s k) (Fin.last k.val) := by
  change insertCutVal s k k.castSucc = _
  unfold insertCutVal
  have hk : k.castSucc.val ≤ k.val := le_rfl
  rw [dite_eq_left hk]
  have h0 : (⟨k.val - k.castSucc.val, by omega⟩ : Fin (k.val + 1)) = 0 :=
    Fin.ext (by simp)
  rw [h0, (unfoldPath (revHalf s k)).start, sub_zero]

lemma insertCutPath_at_succ_k {n : ℕ} (s : Path n) (k : Fin n) :
    insertCutPath s k k.succ = unfoldPath (revHalf s k) (Fin.last k.val) + 1 := by
  change insertCutVal s k k.succ = _
  unfold insertCutVal
  have hk : ¬ k.succ.val ≤ k.val := by simp [Fin.val_succ]
  rw [dite_eq_right hk]
  have h0 : (⟨k.succ.val - k.val - 1, by omega⟩ : Fin (n - k.val - 1 + 1)) = 0 :=
    Fin.ext (by simp [Fin.val_succ])
  rw [h0, (unfoldPath (fwdHalf s k)).start, add_zero]

lemma revHalf_insertCutPath {n : ℕ} (s : Path n) (k : Fin n) :
    revHalf (insertCutPath s k) k = unfoldPath (revHalf s k) := by
  apply Path.ext
  funext j
  change insertCutPath s k k.castSucc - insertCutPath s k ⟨k.val - j.val, by omega⟩ =
    unfoldPath (revHalf s k) j
  rw [insertCutPath_at_k]
  change unfoldPath (revHalf s k) (Fin.last k.val) -
      insertCutVal s k ⟨k.val - j.val, by omega⟩ = _
  unfold insertCutVal
  dsimp only
  have hle : (⟨k.val - j.val, by omega⟩ : Fin (n + 1)).val ≤ k.val := by dsimp; omega
  rw [dite_eq_left hle]
  have hidx : (⟨k.val - (⟨k.val - j.val, by omega⟩ : Fin (n + 1)).val, by omega⟩ :
      Fin (k.val + 1)) = j :=
    Fin.ext (by dsimp; have := Nat.lt_succ_iff.mp j.isLt; omega)
  rw [hidx]
  ring

lemma fwdHalf_insertCutPath {n : ℕ} (s : Path n) (k : Fin n) :
    fwdHalf (insertCutPath s k) k = unfoldPath (fwdHalf s k) := by
  apply Path.ext
  funext j
  change insertCutPath s k ⟨k.val + 1 + j.val, by omega⟩ - insertCutPath s k k.succ =
    unfoldPath (fwdHalf s k) j
  rw [insertCutPath_at_succ_k]
  change insertCutVal s k ⟨k.val + 1 + j.val, by omega⟩ -
      (unfoldPath (revHalf s k) (Fin.last k.val) + 1) = _
  unfold insertCutVal
  dsimp only
  have hgt : ¬ (⟨k.val + 1 + j.val, by omega⟩ : Fin (n + 1)).val ≤ k.val := by dsimp; omega
  rw [dite_eq_right hgt]
  have hidx : (⟨(⟨k.val + 1 + j.val, by omega⟩ : Fin (n + 1)).val - k.val - 1, by omega⟩ :
      Fin (n - k.val - 1 + 1)) = j :=
    Fin.ext (by dsimp; omega)
  rw [hidx]
  ring

lemma insertCutPath_step_k {n : ℕ} (s : Path n) (k : Fin n) :
    (insertCutPath s k).step k = .right := by
  unfold Path.step
  rw [insertCutPath_at_succ_k, insertCutPath_at_k]
  have : unfoldPath (revHalf s k) (Fin.last k.val) + 1 -
      unfoldPath (revHalf s k) (Fin.last k.val) = 1 := by ring
  rw [this]
  rfl

/-- `insertCutPath s k` always has a right cut at `k`. -/
lemma mem_cuts_insertCutPath {n : ℕ} (s : Path n) (k : Fin n) :
    k ∈ cuts (insertCutPath s k) := by
  rw [mem_cuts_iff]
  refine ⟨fun i hi => ?_, fun j hj => ?_⟩
  · rw [insertCutPath_at_k]
    change insertCutVal s k i ≤ _
    unfold insertCutVal
    have hle : i.val ≤ k.val := hi
    rw [dite_eq_left hle]
    have hnn := unfoldPath_nonneg (revHalf s k) ⟨k.val - i.val, by omega⟩
    omega
  · rw [insertCutPath_at_k]
    change _ < insertCutVal s k j
    unfold insertCutVal
    have hgt : ¬ j.val ≤ k.val := by
      have : k.val < j.val := hj
      omega
    rw [dite_eq_right hgt]
    have hnn := unfoldPath_nonneg (fwdHalf s k) ⟨j.val - k.val - 1, by omega⟩
    omega

/-- `insertCutPath s k` preserves compatibility (`s' i = s' j → s i = s j`). -/
lemma insertCutPath_preservesCompat {n : ℕ} (s : Path n) (k : Fin n) :
    PreservesCompat s (insertCutPath s k) := by
  intro i j hij
  by_cases hi : i.val ≤ k.val <;> by_cases hj : j.val ≤ k.val
  · change insertCutVal s k i = insertCutVal s k j at hij
    unfold insertCutVal at hij
    rw [dite_eq_left hi, dite_eq_left hj] at hij
    have hux : unfoldPath (revHalf s k) ⟨k.val - i.val, by omega⟩ =
        unfoldPath (revHalf s k) ⟨k.val - j.val, by omega⟩ := by omega
    have hx := unfoldPath_preservesCompat (revHalf s k) _ _ hux
    change s k.castSucc - s ⟨k.val - (⟨k.val - i.val, by omega⟩ : Fin (k.val + 1)).val, by omega⟩ =
      s k.castSucc - s ⟨k.val - (⟨k.val - j.val, by omega⟩ : Fin (k.val + 1)).val, by omega⟩ at hx
    have hi_idx : (⟨k.val - (⟨k.val - i.val, by omega⟩ : Fin (k.val + 1)).val, by omega⟩ :
        Fin (n + 1)) = i := Fin.ext (by dsimp; omega)
    have hj_idx : (⟨k.val - (⟨k.val - j.val, by omega⟩ : Fin (k.val + 1)).val, by omega⟩ :
        Fin (n + 1)) = j := Fin.ext (by dsimp; omega)
    rw [hi_idx, hj_idx] at hx
    omega
  · have hcut := mem_cuts_iff.mp (mem_cuts_insertCutPath s k)
    have hle : insertCutPath s k i ≤ insertCutPath s k k.castSucc := hcut.1 i hi
    have hgt : insertCutPath s k k.castSucc < insertCutPath s k j := hcut.2 j (by
      change k.val < j.val; omega)
    omega
  · have hcut := mem_cuts_iff.mp (mem_cuts_insertCutPath s k)
    have hle : insertCutPath s k j ≤ insertCutPath s k k.castSucc := hcut.1 j hj
    have hgt : insertCutPath s k k.castSucc < insertCutPath s k i := hcut.2 i (by
      change k.val < i.val; omega)
    omega
  · change insertCutVal s k i = insertCutVal s k j at hij
    unfold insertCutVal at hij
    rw [dite_eq_right hi, dite_eq_right hj] at hij
    have huy : unfoldPath (fwdHalf s k) ⟨i.val - k.val - 1, by omega⟩ =
        unfoldPath (fwdHalf s k) ⟨j.val - k.val - 1, by omega⟩ := by omega
    have hy := unfoldPath_preservesCompat (fwdHalf s k) _ _ huy
    change s ⟨k.val + 1 + (⟨i.val - k.val - 1, by omega⟩ : Fin (n - k.val - 1 + 1)).val, by omega⟩ -
        s k.succ =
      s ⟨k.val + 1 + (⟨j.val - k.val - 1, by omega⟩ : Fin (n - k.val - 1 + 1)).val, by omega⟩ -
        s k.succ at hy
    have hi_idx : (⟨k.val + 1 + (⟨i.val - k.val - 1, by omega⟩ : Fin (n - k.val - 1 + 1)).val,
        by omega⟩ : Fin (n + 1)) = i := Fin.ext (by dsimp; omega)
    have hj_idx : (⟨k.val + 1 + (⟨j.val - k.val - 1, by omega⟩ : Fin (n - k.val - 1 + 1)).val,
        by omega⟩ : Fin (n + 1)) = j := Fin.ext (by dsimp; omega)
    rw [hi_idx, hj_idx] at hy
    omega

/-- Exact injectivity of `s ↦ (insertCutPath s k, spans_x, spans_y, s.step k)`. -/
lemma insertCut_injective {n : ℕ} (k : Fin n) :
    Function.Injective (fun s : Path n =>
      (insertCutPath s k, unfoldSpans (revHalf s k), unfoldSpans (fwdHalf s k), s.step k)) := by
  intro s₁ s₂ heq
  have hs' : insertCutPath s₁ k = insertCutPath s₂ k := congrArg Prod.fst heq
  have hsp_x : unfoldSpans (revHalf s₁ k) = unfoldSpans (revHalf s₂ k) :=
    congrArg (fun p => p.2.1) heq
  have hsp_y : unfoldSpans (fwdHalf s₁ k) = unfoldSpans (fwdHalf s₂ k) :=
    congrArg (fun p => p.2.2.1) heq
  have hstep_k : s₁.step k = s₂.step k := congrArg (fun p => p.2.2.2) heq
  have hux : unfoldPath (revHalf s₁ k) = unfoldPath (revHalf s₂ k) := by
    rw [← revHalf_insertCutPath s₁ k, ← revHalf_insertCutPath s₂ k, hs']
  have huy : unfoldPath (fwdHalf s₁ k) = unfoldPath (fwdHalf s₂ k) := by
    rw [← fwdHalf_insertCutPath s₁ k, ← fwdHalf_insertCutPath s₂ k, hs']
  have hx : revHalf s₁ k = revHalf s₂ k :=
    unfold_injective (Prod.ext hux hsp_x)
  have hy : fwdHalf s₁ k = fwdHalf s₂ k :=
    unfold_injective (Prod.ext huy hsp_y)
  apply (Path.equivSteps n).injective
  funext i
  change s₁.step i = s₂.step i
  rcases lt_trichotomy i.val k.val with hlt | hkeq | hgt
  · let j : Fin k.val := ⟨k.val - 1 - i.val, by omega⟩
    have h1 := revHalf_step s₁ k j
    have h2 := revHalf_step s₂ k j
    have hj_idx : (⟨k.val - 1 - j.val, by omega⟩ : Fin n) = i :=
      Fin.ext (by simp [j]; omega)
    rw [hj_idx] at h1 h2
    rw [← h1, ← h2, hx]
  · have : i = k := Fin.ext hkeq
    rw [this, hstep_k]
  · let j : Fin (n - k.val - 1) := ⟨i.val - k.val - 1, by omega⟩
    have h1 := fwdHalf_step s₁ k j
    have h2 := fwdHalf_step s₂ k j
    have hj_idx : (⟨k.val + 1 + j.val, by omega⟩ : Fin n) = i :=
      Fin.ext (by simp [j]; omega)
    rw [hj_idx] at h1 h2
    rw [← h1, ← h2, hy]

lemma insertCut_spans_x_le {n : ℕ} (s : Path n) (k : Fin n) :
    ∀ a ∈ unfoldSpans (revHalf s k), 1 ≤ a ∧ a ≤ n := by
  intro a ha
  refine ⟨unfoldSpans_pos (revHalf s k) a ha, ?_⟩
  exact le_trans (unfoldSpans_le_length (revHalf s k) a ha) (le_of_lt k.isLt)

lemma insertCut_spans_y_le {n : ℕ} (s : Path n) (k : Fin n) :
    ∀ a ∈ unfoldSpans (fwdHalf s k), 1 ≤ a ∧ a ≤ n := by
  intro a ha
  refine ⟨unfoldSpans_pos (fwdHalf s k) a ha, ?_⟩
  exact le_trans (unfoldSpans_le_length (fwdHalf s k) a ha) (by omega)

/-! ## 4. Range Cardinality and Weight Comparison (`W_w(s) ≤ M ρ^L W_w(s')`) -/

noncomputable section

/-- Contraction parameter `ρ = 2 √((1 - p) / p)` (`< 1` for `4/5 < p < 1`). -/
def rho (p : ℝ) : ℝ :=
  2 * Real.sqrt ((1 - p) / p)

/-- Constant `M = 8 * max{(1 - ε)p, (1 - ε)(1 - p), ε} / ((1 - ε)p)` from Lemma 3. -/
def M_const (p eps : ℝ) : ℝ :=
  8 * max ((1 - eps) * p) (max ((1 - eps) * (1 - p)) eps) / ((1 - eps) * p)

lemma rho_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < rho p := by
  unfold rho
  have hq : 0 < (1 - p) / p := div_pos (by linarith) hp0
  have hs : 0 < Real.sqrt ((1 - p) / p) := Real.sqrt_pos.mpr hq
  linarith

lemma rho_lt_one {p : ℝ} (hp : (4 / 5 : ℝ) < p) (hp1 : p ≤ 1) : rho p < 1 := by
  unfold rho
  have hp0 : 0 < p := by linarith
  have hnn : 0 ≤ (1 - p) / p := div_nonneg (by linarith) (le_of_lt hp0)
  have h1 : (1 - p) / p < 1 / 4 := by
    rw [div_lt_div_iff₀ hp0 (by norm_num : (0 : ℝ) < 4)]
    linarith
  have h2 : Real.sqrt ((1 - p) / p) < Real.sqrt (1 / 4) :=
    Real.sqrt_lt_sqrt hnn h1
  have h3 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

lemma M_const_pos {p eps : ℝ} (hp0 : 0 < p) (he1 : eps < 1) : 0 < M_const p eps := by
  unfold M_const
  have hq : 0 < (1 - eps) * p := by nlinarith
  have hmax : 0 < max ((1 - eps) * p) (max ((1 - eps) * (1 - p)) eps) :=
    lt_of_lt_of_le hq (le_max_left _ _)
  exact div_pos (by linarith) hq

lemma stepProb_le_M_div_eight {p eps : ℝ} (hp0 : 0 < p) (he1 : eps < 1) (st : Step) :
    stepProb p eps st ≤ (M_const p eps / 8) * stepProb p eps .right := by
  unfold M_const stepProb
  have h1e : (1 - eps) ≠ 0 := by linarith
  have hpne : p ≠ 0 := ne_of_gt hp0
  have halg : 8 * max ((1 - eps) * p) (max ((1 - eps) * (1 - p)) eps) / ((1 - eps) * p) / 8 *
      ((1 - eps) * p) = max ((1 - eps) * p) (max ((1 - eps) * (1 - p)) eps) := by
    field_simp [h1e, hpne]
  rw [halg]
  cases st
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_right _ _) (le_max_right _ _)
  · exact le_max_left _ _

lemma unfoldPath_step_count_shift {N : ℕ} (z : Path N) :
    ∃ t : ℕ, 2 * t = (unfoldSpans z).sum + z.deficit ∧
      (unfoldPath z).countRight = z.countRight + t ∧
      z.countLeft = (unfoldPath z).countLeft + t := by
  have hsum_z := z.count_sum
  have hsum_u := (unfoldPath z).count_sum
  have hhold := unfoldPath_countHold z
  have hdisp_z := z.displacement_eq_countRight_sub_countLeft
  have hdisp_u := (unfoldPath z).displacement_eq_countRight_sub_countLeft
  have hgain := unfoldPath_displacement_gain z
  refine ⟨((unfoldSpans z).sum + z.deficit) / 2, ?_, ?_, ?_⟩ <;> omega

lemma unfoldPath_walkProb_eq {p eps : ℝ} (hp0 : 0 < p) (he1 : eps < 1) {N : ℕ} (z : Path N) :
    ∃ t : ℕ, 2 * t = (unfoldSpans z).sum + z.deficit ∧
      z.walkProb p eps = ((1 - p) / p) ^ t * (unfoldPath z).walkProb p eps := by
  obtain ⟨t, ht, hR, hL⟩ := unfoldPath_step_count_shift z
  refine ⟨t, ht, ?_⟩
  rw [z.walkProb_eq_pow_counts, (unfoldPath z).walkProb_eq_pow_counts, hR, hL,
    unfoldPath_countHold z, pow_add, pow_add]
  have hq : 0 < (1 - eps) * p := by nlinarith
  have h1e : (1 - eps) ≠ 0 := by linarith
  have hpne : p ≠ 0 := ne_of_gt hp0
  have hdiv : ((1 - p) / p) ^ t * ((1 - eps) * p) ^ t = ((1 - eps) * (1 - p)) ^ t := by
    rw [← mul_pow]
    congr 1
    field_simp [hpne]
  calc ((1 - eps) * p) ^ z.countRight *
        (((1 - eps) * (1 - p)) ^ (unfoldPath z).countLeft * ((1 - eps) * (1 - p)) ^ t) *
        eps ^ z.countHold
      = ((1 - eps) * p) ^ z.countRight *
        (((1 - eps) * (1 - p)) ^ (unfoldPath z).countLeft *
          (((1 - p) / p) ^ t * ((1 - eps) * p) ^ t)) *
        eps ^ z.countHold := by rw [hdiv]
    _ = ((1 - p) / p) ^ t *
        (((1 - eps) * p) ^ z.countRight * ((1 - eps) * p) ^ t *
          ((1 - eps) * (1 - p)) ^ (unfoldPath z).countLeft *
          eps ^ z.countHold) := by ring

lemma insertCutPath_range_bound {n : ℕ} (s : Path n) (k : Fin n) :
    (insertCutPath s k).R ≤
      s.R + (unfoldSpans (revHalf s k)).sum + (unfoldSpans (fwdHalf s k)).sum +
        (revHalf s k).deficit + (fwdHalf s k).deficit + 3 := by
  set x := revHalf s k
  set y := fwdHalf s k
  set ux := unfoldPath x
  set uy := unfoldPath y
  set s' := insertCutPath s k
  let P : Finset ℤ := (Finset.univ.filter (fun i : Fin (n + 1) => i.val ≤ k.val)).image s.val
  let Q : Finset ℤ := (Finset.univ.filter (fun i : Fin (n + 1) => k.val < i.val)).image s.val
  let P' : Finset ℤ := (Finset.univ.filter (fun i : Fin (n + 1) => i.val ≤ k.val)).image s'.val
  let Q' : Finset ℤ := (Finset.univ.filter (fun i : Fin (n + 1) => k.val < i.val)).image s'.val
  have hPQ_union : s.range0 = P ∪ Q := by
    ext z
    simp only [Path.range0, P, Q, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      Finset.mem_filter, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      rcases le_or_gt i.val k.val with h | h
      · left; exact ⟨i, h, rfl⟩
      · right; exact ⟨i, h, rfl⟩
    · rintro (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) <;> exact ⟨i, rfl⟩
  have hPQ'_union : s'.range0 = P' ∪ Q' := by
    ext z
    simp only [Path.range0, P', Q', Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      Finset.mem_filter, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      rcases le_or_gt i.val k.val with h | h
      · left; exact ⟨i, h, rfl⟩
      · right; exact ⟨i, h, rfl⟩
    · rintro (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) <;> exact ⟨i, rfl⟩
  have hP_card : P.card = x.R0 := by
    have hP_eq : P = x.range0.image (fun z => s k.castSucc - z) := by
      ext z
      simp only [P, Path.range0, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩
        refine ⟨x ⟨k.val - i.val, by omega⟩, ⟨⟨k.val - i.val, by omega⟩, rfl⟩, ?_⟩
        change s k.castSucc - (s k.castSucc - s ⟨k.val - (⟨k.val - i.val, by omega⟩ : Fin (k.val + 1)).val, by omega⟩) = s i
        have hidx : (⟨k.val - (⟨k.val - i.val, by omega⟩ : Fin (k.val + 1)).val, by omega⟩ :
            Fin (n + 1)) = i := Fin.ext (by dsimp; omega)
        rw [hidx]; ring
      · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
        refine ⟨⟨k.val - j.val, by omega⟩, by dsimp; omega, ?_⟩
        change s ⟨k.val - j.val, by omega⟩ = s k.castSucc - (s k.castSucc - s ⟨k.val - j.val, by omega⟩)
        ring
    rw [hP_eq, Finset.card_image_of_injective]
    · rfl
    · intro a b hab; dsimp at hab; omega
  have hQ_card : Q.card = y.R0 := by
    have hQ_eq : Q = y.range0.image (fun z => s k.succ + z) := by
      ext z
      simp only [Q, Path.range0, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩
        refine ⟨y ⟨i.val - k.val - 1, by omega⟩, ⟨⟨i.val - k.val - 1, by omega⟩, rfl⟩, ?_⟩
        change s k.succ + (s ⟨k.val + 1 + (⟨i.val - k.val - 1, by omega⟩ : Fin (n - k.val - 1 + 1)).val, by omega⟩ - s k.succ) = s i
        have hidx : (⟨k.val + 1 + (⟨i.val - k.val - 1, by omega⟩ : Fin (n - k.val - 1 + 1)).val,
            by omega⟩ : Fin (n + 1)) = i := Fin.ext (by dsimp; omega)
        rw [hidx]; ring
      · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
        refine ⟨⟨k.val + 1 + j.val, by omega⟩, by dsimp; omega, ?_⟩
        change s ⟨k.val + 1 + j.val, by omega⟩ = s k.succ + (s ⟨k.val + 1 + j.val, by omega⟩ - s k.succ)
        ring
    rw [hQ_eq, Finset.card_image_of_injective]
    · rfl
    · intro a b hab; dsimp at hab; omega
  have hP'_card : P'.card = ux.R0 := by
    have hP'_eq : P' = ux.range0.image (fun z => s' k.castSucc - z) := by
      ext z
      simp only [P', Path.range0, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩
        refine ⟨ux ⟨k.val - i.val, by omega⟩, ⟨⟨k.val - i.val, by omega⟩, rfl⟩, ?_⟩
        have hrev := congrArg (fun p => p ⟨k.val - i.val, by omega⟩) (revHalf_insertCutPath s k)
        change s' k.castSucc - s' ⟨k.val - (⟨k.val - i.val, by omega⟩ : Fin (k.val + 1)).val, by omega⟩ =
          ux ⟨k.val - i.val, by omega⟩ at hrev
        have hidx : (⟨k.val - (⟨k.val - i.val, by omega⟩ : Fin (k.val + 1)).val, by omega⟩ :
            Fin (n + 1)) = i := Fin.ext (by dsimp; omega)
        rw [hidx] at hrev
        omega
      · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
        refine ⟨⟨k.val - j.val, by omega⟩, by dsimp; omega, ?_⟩
        have hrev := congrArg (fun p => p j) (revHalf_insertCutPath s k)
        change s' k.castSucc - s' ⟨k.val - j.val, by omega⟩ = ux j at hrev
        omega
    rw [hP'_eq, Finset.card_image_of_injective]
    · rfl
    · intro a b hab; dsimp at hab; omega
  have hQ'_card : Q'.card = uy.R0 := by
    have hQ'_eq : Q' = uy.range0.image (fun z => s' k.succ + z) := by
      ext z
      simp only [Q', Path.range0, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩
        refine ⟨uy ⟨i.val - k.val - 1, by omega⟩, ⟨⟨i.val - k.val - 1, by omega⟩, rfl⟩, ?_⟩
        have hfwd := congrArg (fun p => p ⟨i.val - k.val - 1, by omega⟩) (fwdHalf_insertCutPath s k)
        change s' ⟨k.val + 1 + (⟨i.val - k.val - 1, by omega⟩ : Fin (n - k.val - 1 + 1)).val, by omega⟩ -
            s' k.succ = uy ⟨i.val - k.val - 1, by omega⟩ at hfwd
        have hidx : (⟨k.val + 1 + (⟨i.val - k.val - 1, by omega⟩ : Fin (n - k.val - 1 + 1)).val,
            by omega⟩ : Fin (n + 1)) = i := Fin.ext (by dsimp; omega)
        rw [hidx] at hfwd
        omega
      · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
        refine ⟨⟨k.val + 1 + j.val, by omega⟩, by dsimp; omega, ?_⟩
        have hfwd := congrArg (fun p => p j) (fwdHalf_insertCutPath s k)
        change s' ⟨k.val + 1 + j.val, by omega⟩ - s' k.succ = uy j at hfwd
        omega
    rw [hQ'_eq, Finset.card_image_of_injective]
    · rfl
    · intro a b hab; dsimp at hab; omega
  have hPQ_inter : (P ∩ Q).card ≤ x.deficit + y.deficit + 2 := by
    have hsub : P ∩ Q ⊆ Finset.Icc (s k.succ - (y.deficit : ℤ)) (s k.castSucc + (x.deficit : ℤ)) := by
      intro z hz
      rcases Finset.mem_inter.mp hz with ⟨hzP, hzQ⟩
      rcases Finset.mem_image.mp hzP with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hzQ with ⟨j, hj, hji⟩
      have hi' : i.val ≤ k.val := (Finset.mem_filter.mp hi).2
      have hj' : k.val < j.val := (Finset.mem_filter.mp hj).2
      rw [Finset.mem_Icc]
      refine ⟨?_, ?_⟩
      · have hymin := y.minVal_le ⟨j.val - k.val - 1, by omega⟩
        rw [← y.neg_deficit_eq_minVal] at hymin
        change -(y.deficit : ℤ) ≤ s ⟨k.val + 1 + (⟨j.val - k.val - 1, by omega⟩ :
            Fin (n - k.val - 1 + 1)).val, by omega⟩ - s k.succ at hymin
        have hidx : (⟨k.val + 1 + (⟨j.val - k.val - 1, by omega⟩ : Fin (n - k.val - 1 + 1)).val,
            by omega⟩ : Fin (n + 1)) = j := Fin.ext (by dsimp; omega)
        rw [hidx, hji] at hymin
        omega
      · have hxmin := x.minVal_le ⟨k.val - i.val, by omega⟩
        rw [← x.neg_deficit_eq_minVal] at hxmin
        change -(x.deficit : ℤ) ≤ s k.castSucc - s ⟨k.val - (⟨k.val - i.val, by omega⟩ :
            Fin (k.val + 1)).val, by omega⟩ at hxmin
        have hidx : (⟨k.val - (⟨k.val - i.val, by omega⟩ : Fin (k.val + 1)).val, by omega⟩ :
            Fin (n + 1)) = i := Fin.ext (by dsimp; omega)
        rw [hidx] at hxmin
        omega
    calc (P ∩ Q).card
        ≤ (Finset.Icc (s k.succ - (y.deficit : ℤ)) (s k.castSucc + (x.deficit : ℤ))).card :=
          Finset.card_le_card hsub
      _ = ((s k.castSucc + (x.deficit : ℤ)) + 1 - (s k.succ - (y.deficit : ℤ))).toNat :=
          Int.card_Icc _ _
      _ ≤ x.deficit + y.deficit + 2 := by
          have hstep := abs_le.mp (s.step_bound k)
          omega
  have hux_R0 : ux.R0 ≤ x.R0 + (unfoldSpans x).sum := by
    have h1 := ux.R0_eq_height_add_one
    have h2 := x.R0_eq_height_add_one
    have h3 : ux.height ≤ x.height + ((unfoldSpans x).sum : ℤ) := unfoldPath_height_le x
    omega
  have huy_R0 : uy.R0 ≤ y.R0 + (unfoldSpans y).sum := by
    have h1 := uy.R0_eq_height_add_one
    have h2 := y.R0_eq_height_add_one
    have h3 : uy.height ≤ y.height + ((unfoldSpans y).sum : ℤ) := unfoldPath_height_le y
    omega
  have hs'_R0 : s'.R0 ≤ ux.R0 + uy.R0 := by
    rw [← hP'_card, ← hQ'_card]
    unfold Path.R0
    rw [hPQ'_union]
    exact Finset.card_union_le P' Q'
  have hs_R0 : x.R0 + y.R0 = s.R0 + (P ∩ Q).card := by
    rw [← hP_card, ← hQ_card]
    unfold Path.R0
    rw [hPQ_union]
    exact (Finset.card_union_add_card_inter P Q).symm
  have hR_le := s'.R_le_R0
  have hR0_le := s.R0_le_R_add_one
  omega

/-- Weight inequality of Lemma 3: `W_w(s) ≤ M * ρ^L * W_w(s')`. -/
lemma insertCut_weight_bound {p eps : ℝ} (hp : (4 / 5 : ℝ) < p) (hp1 : p < 1)
    (he0 : 0 ≤ eps) (he1 : eps < 1)
    {n : ℕ} (w : Fin n → Bool) (s : Path n) (k : Fin n) :
    let L := (unfoldSpans (revHalf s k)).sum + (unfoldSpans (fwdHalf s k)).sum
    W p eps w s ≤ M_const p eps * (rho p) ^ L * W p eps w (insertCutPath s k) := by
  intro L
  have hp0 : 0 < p := by linarith
  have hM : 0 ≤ M_const p eps := le_of_lt (M_const_pos hp0 he1)
  have hrho0 : 0 ≤ rho p := le_of_lt (rho_pos hp0 hp1)
  have hrho1 : rho p ≤ 1 := le_of_lt (rho_lt_one hp (le_of_lt hp1))
  by_cases hcomp : Compatible s w
  · have hcomp' : Compatible (insertCutPath s k) w :=
      hcomp.of_preservesCompat (insertCutPath_preservesCompat s k)
    unfold W
    rw [ite_eq_left hcomp, ite_eq_left hcomp']
    obtain ⟨tx, htx, hwx⟩ := unfoldPath_walkProb_eq hp0 he1 (revHalf s k)
    obtain ⟨ty, hty, hwy⟩ := unfoldPath_walkProb_eq hp0 he1 (fwdHalf s k)
    set D := (revHalf s k).deficit + (fwdHalf s k).deficit
    have h2t : 2 * (tx + ty) = L + D := by omega
    have hwalk : s.walkProb p eps ≤
        (M_const p eps / 8) * ((1 - p) / p) ^ (tx + ty) * (insertCutPath s k).walkProb p eps := by
      rw [walkProb_split_at p eps s k, walkProb_split_at p eps (insertCutPath s k) k,
        revHalf_insertCutPath, fwdHalf_insertCutPath, insertCutPath_step_k, hwx, hwy, pow_add]
      have hst := stepProb_le_M_div_eight hp0 he1 (s.step k)
      have hnn1 : 0 ≤ (unfoldPath (revHalf s k)).walkProb p eps :=
        (unfoldPath (revHalf s k)).walkProb_nonneg (le_of_lt hp0) (le_of_lt hp1) he0 (le_of_lt he1)
      have hnn2 : 0 ≤ (unfoldPath (fwdHalf s k)).walkProb p eps :=
        (unfoldPath (fwdHalf s k)).walkProb_nonneg (le_of_lt hp0) (le_of_lt hp1) he0 (le_of_lt he1)
      have hnn3 : 0 ≤ ((1 - p) / p) ^ tx := by positivity
      have hnn4 : 0 ≤ ((1 - p) / p) ^ ty := by positivity
      calc ((1 - p) / p) ^ tx * (unfoldPath (revHalf s k)).walkProb p eps *
              stepProb p eps (s.step k) *
              (((1 - p) / p) ^ ty * (unfoldPath (fwdHalf s k)).walkProb p eps)
          = (((1 - p) / p) ^ tx * ((1 - p) / p) ^ ty) *
              ((unfoldPath (revHalf s k)).walkProb p eps *
               (unfoldPath (fwdHalf s k)).walkProb p eps) *
              stepProb p eps (s.step k) := by ring
        _ ≤ (((1 - p) / p) ^ tx * ((1 - p) / p) ^ ty) *
              ((unfoldPath (revHalf s k)).walkProb p eps *
               (unfoldPath (fwdHalf s k)).walkProb p eps) *
              ((M_const p eps / 8) * stepProb p eps .right) :=
            mul_le_mul_of_nonneg_left hst (by positivity)
        _ = (M_const p eps / 8) * (((1 - p) / p) ^ tx * ((1 - p) / p) ^ ty) *
              ((unfoldPath (revHalf s k)).walkProb p eps * stepProb p eps .right *
               (unfoldPath (fwdHalf s k)).walkProb p eps) := by ring
    have hR := insertCutPath_range_bound s k
    have hhalf_le : (1 / 2 : ℝ) ^ s.R ≤ (8 * (2 : ℝ) ^ (L + D)) * (1 / 2 : ℝ) ^ (insertCutPath s k).R := by
      have hR' : (insertCutPath s k).R ≤ s.R + (L + D + 3) := by omega
      have hmono : (1 / 2 : ℝ) ^ (s.R + (L + D + 3)) ≤ (1 / 2 : ℝ) ^ (insertCutPath s k).R :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hR'
      have heq : (1 / 2 : ℝ) ^ s.R = (8 * (2 : ℝ) ^ (L + D)) * (1 / 2 : ℝ) ^ (s.R + (L + D + 3)) := by
        have hpow : (1 / 2 : ℝ) ^ (s.R + (L + D + 3)) =
            (1 / 2 : ℝ) ^ s.R * ((1 / 2 : ℝ) ^ (L + D) * (1 / 8)) := by
          rw [pow_add, pow_add]
          norm_num
        have hcancel : (2 : ℝ) ^ (L + D) * (1 / 2 : ℝ) ^ (L + D) = 1 := by
          rw [← mul_pow]; norm_num
        rw [hpow]
        calc (1 / 2 : ℝ) ^ s.R
            = (1 / 2 : ℝ) ^ s.R * 1 := (mul_one _).symm
          _ = (1 / 2 : ℝ) ^ s.R * ((2 : ℝ) ^ (L + D) * (1 / 2 : ℝ) ^ (L + D)) := by rw [hcancel]
          _ = 8 * (2 : ℝ) ^ (L + D) * ((1 / 2 : ℝ) ^ s.R * ((1 / 2 : ℝ) ^ (L + D) * (1 / 8))) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hmono (by positivity)
    have hrho_pow : (2 : ℝ) ^ (L + D) * ((1 - p) / p) ^ (tx + ty) = (rho p) ^ (L + D) := by
      unfold rho
      rw [mul_pow, ← h2t]
      congr 1
      rw [pow_mul, Real.sq_sqrt (div_nonneg (by linarith) (le_of_lt hp0))]
    have hrho_mono : (rho p) ^ (L + D) ≤ (rho p) ^ L :=
      pow_le_pow_of_le_one hrho0 hrho1 (Nat.le_add_right L D)
    have hwalk'_nn : 0 ≤ (insertCutPath s k).walkProb p eps :=
      (insertCutPath s k).walkProb_nonneg (le_of_lt hp0) (le_of_lt hp1) he0 (le_of_lt he1)
    calc s.walkProb p eps * (1 / 2 : ℝ) ^ s.R
        ≤ ((M_const p eps / 8) * ((1 - p) / p) ^ (tx + ty) * (insertCutPath s k).walkProb p eps) *
            ((8 * (2 : ℝ) ^ (L + D)) * (1 / 2 : ℝ) ^ (insertCutPath s k).R) :=
          mul_le_mul hwalk hhalf_le (by positivity) (by positivity)
      _ = M_const p eps * ((2 : ℝ) ^ (L + D) * ((1 - p) / p) ^ (tx + ty)) *
            ((insertCutPath s k).walkProb p eps * (1 / 2 : ℝ) ^ (insertCutPath s k).R) := by ring
      _ = M_const p eps * (rho p) ^ (L + D) *
            ((insertCutPath s k).walkProb p eps * (1 / 2 : ℝ) ^ (insertCutPath s k).R) := by
          rw [hrho_pow]
      _ ≤ M_const p eps * (rho p) ^ L *
            ((insertCutPath s k).walkProb p eps * (1 / 2 : ℝ) ^ (insertCutPath s k).R) := by
          gcongr
  · unfold W
    rw [ite_eq_right hcomp]
    have hW' : 0 ≤ (if Compatible (insertCutPath s k) w then
        (insertCutPath s k).walkProb p eps * (1 / 2 : ℝ) ^ (insertCutPath s k).R else 0) :=
      W_nonneg (le_of_lt hp0) (le_of_lt hp1) he0 (le_of_lt he1) w (insertCutPath s k)
    exact mul_nonneg (mul_nonneg hM (pow_nonneg hrho0 L)) hW'

end

/-! ## 5. New-Cut Bound (`|C_n(s') \ C_n(s)| ≤ 3 * (L + 1)`) -/

/-- The exact new-cut bound of Lemma 3: `|C_n(s') \ C_n(s)| ≤ 3 * (L + 1)`. -/
lemma insertCut_new_cuts_bound {n : ℕ} (s : Path n) (k : Fin n) :
    let L := (unfoldSpans (revHalf s k)).sum + (unfoldSpans (fwdHalf s k)).sum
    (cuts (insertCutPath s k) \ cuts s).card ≤ 3 * (L + 1) := by
  intro L
  set x := revHalf s k
  set y := fwdHalf s k
  set ux := unfoldPath x
  set uy := unfoldPath y
  set s' := insertCutPath s k
  set Lx : ℕ := (unfoldSpans x).sum
  set Ly : ℕ := (unfoldSpans y).sum
  set τx := firstMinTime x
  set τy := firstMinTime y
  let a : Fin (n + 1) := ⟨k.val - τx.val, by omega⟩
  let b : Fin (n + 1) := ⟨k.val + 1 + τy.val, by omega⟩
  have hτx_le : τx.val ≤ k.val := Nat.lt_succ_iff.mp τx.isLt
  have hτy_le : τy.val ≤ n - k.val - 1 := Nat.lt_succ_iff.mp τy.isLt
  have ha_le_k : a ≤ k.castSucc := by change k.val - τx.val ≤ k.val; omega
  have hk_lt_b : k.castSucc < b := by change k.val < k.val + 1 + τy.val; omega
  have ha_lt_b : a < b := lt_of_le_of_lt ha_le_k hk_lt_b
  -- Key position identities at `a` and `b`
  have hsa : s a = s k.castSucc + (x.deficit : ℤ) := by
    have h := firstMinTime_val_eq_neg_deficit x
    change s k.castSucc - s a = -(x.deficit : ℤ) at h
    omega
  have hsb : s b = s k.succ - (y.deficit : ℤ) := by
    have h := firstMinTime_val_eq_neg_deficit y
    change s b - s k.succ = -(y.deficit : ℤ) at h
    omega
  have hux_last : ux (Fin.last k.val) = (Lx : ℤ) + s a := by
    have hgain : ux (Fin.last k.val) = x (Fin.last k.val) + (Lx : ℤ) + (x.deficit : ℤ) :=
      unfoldPath_displacement_gain x
    have hx_last : x (Fin.last k.val) = s k.castSucc := by
      change s k.castSucc - s ⟨k.val - k.val, by omega⟩ = s k.castSucc
      have h0 : (⟨k.val - k.val, by omega⟩ : Fin (n + 1)) = 0 := Fin.ext (by simp)
      rw [h0, s.start, sub_zero]
    rw [hx_last] at hgain
    omega
  -- 1. Output positions on `[0, a]` are unchanged
  have hs'_eq_on_le_a : ∀ i : Fin (n + 1), i ≤ a → s' i = s i := by
    intro i hi
    have hi_le_k : i.val ≤ k.val := le_trans hi ha_le_k
    change insertCutVal s k i = s i
    unfold insertCutVal
    rw [dite_eq_left hi_le_k]
    have hge_τx : τx ≤ ⟨k.val - i.val, by omega⟩ := by
      have : i.val ≤ k.val - τx.val := hi
      change τx.val ≤ k.val - i.val
      omega
    have hform : ux ⟨k.val - i.val, by omega⟩ =
        (Lx : ℤ) + x ⟨k.val - i.val, by omega⟩ + (x.deficit : ℤ) :=
      unfoldVal_eq_formula_ge x hge_τx
    have hx_val : x ⟨k.val - i.val, by omega⟩ = s k.castSucc - s i := by
      change s k.castSucc - s ⟨k.val - (⟨k.val - i.val, by omega⟩ : Fin (k.val + 1)).val, by omega⟩ =
        s k.castSucc - s i
      have hidx : (⟨k.val - (⟨k.val - i.val, by omega⟩ : Fin (k.val + 1)).val, by omega⟩ :
          Fin (n + 1)) = i := Fin.ext (by dsimp; omega)
      rw [hidx]
    rw [hux_last, hform, hx_val]
    omega
  -- 2. Output position at `b` and translation on `[b, n]`
  have hs'_eq_on_ge_b : ∀ i : Fin (n + 1), b ≤ i → s' i = s i + (s a + (L : ℤ) + 1 - s b) := by
    intro i hi
    have hi_gt_k : ¬ i.val ≤ k.val := by
      have : k.val + 1 + τy.val ≤ i.val := hi
      omega
    change insertCutVal s k i = _
    unfold insertCutVal
    rw [dite_eq_right hi_gt_k]
    have hge_τy : τy ≤ ⟨i.val - k.val - 1, by omega⟩ := by
      have : k.val + 1 + τy.val ≤ i.val := hi
      change τy.val ≤ i.val - k.val - 1
      omega
    have hform : uy ⟨i.val - k.val - 1, by omega⟩ =
        (Ly : ℤ) + y ⟨i.val - k.val - 1, by omega⟩ + (y.deficit : ℤ) :=
      unfoldVal_eq_formula_ge y hge_τy
    have hy_val : y ⟨i.val - k.val - 1, by omega⟩ = s i - s k.succ := by
      change s ⟨k.val + 1 + (⟨i.val - k.val - 1, by omega⟩ : Fin (n - k.val - 1 + 1)).val, by omega⟩ -
        s k.succ = s i - s k.succ
      have hidx : (⟨k.val + 1 + (⟨i.val - k.val - 1, by omega⟩ : Fin (n - k.val - 1 + 1)).val,
          by omega⟩ : Fin (n + 1)) = i := Fin.ext (by dsimp; omega)
      rw [hidx]
    rw [hux_last, hform, hy_val]
    have hL_eq : (L : ℤ) = (Lx : ℤ) + (Ly : ℤ) := Nat.cast_add Lx Ly
    omega
  have hs'_b : s' b = s a + (L : ℤ) + 1 := by
    rw [hs'_eq_on_ge_b b le_rfl]; ring
  -- 3. Original path bounds
  have hs_le_sa_on_prefix : ∀ i : Fin (n + 1), i ≤ k.castSucc → s i ≤ s a := by
    intro i hi
    have hmin := x.minVal_le ⟨k.val - i.val, by omega⟩
    rw [← x.neg_deficit_eq_minVal] at hmin
    change -(x.deficit : ℤ) ≤ s k.castSucc - s ⟨k.val - (⟨k.val - i.val, by omega⟩ :
        Fin (k.val + 1)).val, by omega⟩ at hmin
    have hidx : (⟨k.val - (⟨k.val - i.val, by omega⟩ : Fin (k.val + 1)).val, by omega⟩ :
        Fin (n + 1)) = i := Fin.ext (by dsimp; have : i.val ≤ k.val := hi; omega)
    rw [hidx] at hmin
    omega
  have hs_ge_sb_on_suffix : ∀ i : Fin (n + 1), k.castSucc < i → s b ≤ s i := by
    intro i hi
    have hmin := y.minVal_le ⟨i.val - k.val - 1, by omega⟩
    rw [← y.neg_deficit_eq_minVal] at hmin
    change -(y.deficit : ℤ) ≤ s ⟨k.val + 1 + (⟨i.val - k.val - 1, by omega⟩ :
        Fin (n - k.val - 1 + 1)).val, by omega⟩ - s k.succ at hmin
    have hidx : (⟨k.val + 1 + (⟨i.val - k.val - 1, by omega⟩ : Fin (n - k.val - 1 + 1)).val,
        by omega⟩ : Fin (n + 1)) = i := Fin.ext (by dsimp; have : k.val < i.val := hi; omega)
    rw [hidx] at hmin
    omega
  have hs_ge_on_a_k : ∀ i : Fin (n + 1), a ≤ i → i ≤ k.castSucc → s a - (Lx : ℤ) ≤ s i := by
    intro i hai hik
    have hle_τx : (⟨k.val - i.val, by omega⟩ : Fin (k.val + 1)) ≤ τx := by
      have : k.val - τx.val ≤ i.val := hai
      change k.val - i.val ≤ τx.val
      omega
    have hbd := (unfold_orig_prefix_bounds x hle_τx).2
    change s k.castSucc - s ⟨k.val - (⟨k.val - i.val, by omega⟩ : Fin (k.val + 1)).val, by omega⟩ ≤
      -(x.deficit : ℤ) + (Lx : ℤ) at hbd
    have hidx : (⟨k.val - (⟨k.val - i.val, by omega⟩ : Fin (k.val + 1)).val, by omega⟩ :
        Fin (n + 1)) = i := Fin.ext (by dsimp; have : i.val ≤ k.val := hik; omega)
    rw [hidx] at hbd
    omega
  have hs_le_on_k_b : ∀ i : Fin (n + 1), k.castSucc < i → i ≤ b → s i ≤ s b + (Ly : ℤ) := by
    intro i hki hib
    have hle_τy : (⟨i.val - k.val - 1, by omega⟩ : Fin (n - k.val - 1 + 1)) ≤ τy := by
      have : i.val ≤ k.val + 1 + τy.val := hib
      change i.val - k.val - 1 ≤ τy.val
      omega
    have hbd := (unfold_orig_prefix_bounds y hle_τy).2
    change s ⟨k.val + 1 + (⟨i.val - k.val - 1, by omega⟩ : Fin (n - k.val - 1 + 1)).val, by omega⟩ -
      s k.succ ≤ -(y.deficit : ℤ) + (Ly : ℤ) at hbd
    have hidx : (⟨k.val + 1 + (⟨i.val - k.val - 1, by omega⟩ : Fin (n - k.val - 1 + 1)).val,
        by omega⟩ : Fin (n + 1)) = i := Fin.ext (by dsimp; have : k.val < i.val := hki; omega)
    rw [hidx] at hbd
    omega
  have hsa_sub_sb : s a - s b ≤ (L : ℤ) + 1 := by
    have hdx := unfold_sum_ge_deficit x
    have hdy := unfold_sum_ge_deficit y
    have hstep := abs_le.mp (s.step_bound k)
    have hL_eq : (L : ℤ) = (Lx : ℤ) + (Ly : ℤ) := Nat.cast_add Lx Ly
    omega
  -- Partition `C_n(s') \ C_n(s)` into three disjoint regions
  set Diff := cuts s' \ cuts s
  let T1 := Diff.filter (fun t : Fin n => t.castSucc < a)
  let T2 := Diff.filter (fun t : Fin n => a ≤ t.castSucc ∧ t.castSucc < b)
  let T3 := Diff.filter (fun t : Fin n => b ≤ t.castSucc)
  have hDiff_eq : Diff = (T1 ∪ T2) ∪ T3 := by
    ext t
    simp only [T1, T2, T3, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro ht
      rcases lt_or_ge t.castSucc a with h1 | h1
      · left; left; exact ⟨ht, h1⟩
      · rcases lt_or_ge t.castSucc b with h2 | h2
        · left; right; exact ⟨ht, h1, h2⟩
        · right; exact ⟨ht, h2⟩
    · rintro ((⟨ht, _⟩ | ⟨ht, _⟩) | ⟨ht, _⟩) <;> exact ht
  -- Region 1: `t < a`
  have hT1 : T1.card ≤ L + 1 := by
    refine card_le_of_injOn_Icc T1 (fun t => s' t.castSucc)
      (min (s a - (Lx : ℤ)) (s b)) (s a - 1) (L + 1) ?_ ?_ ?_
    · refine (injOn_val_cuts s').mono ?_
      intro t ht
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp ht).1).1
    · intro t ht
      have ht_diff := (Finset.mem_filter.mp ht).1
      have ht_lt_a : t.castSucc < a := (Finset.mem_filter.mp ht).2
      have ht_cut' : IsRightCut s' t := mem_cuts_iff.mp (Finset.mem_sdiff.mp ht_diff).1
      have ht_not : ¬ IsRightCut s t := mt mem_cuts_iff.mpr (Finset.mem_sdiff.mp ht_diff).2
      have hst_eq : s' t.castSucc = s t.castSucc := hs'_eq_on_le_a t.castSucc (le_of_lt ht_lt_a)
      have hupper : s' t.castSucc ≤ s a - 1 := by
        have hlt := ht_cut'.2 a ht_lt_a
        rw [hs'_eq_on_le_a a le_rfl] at hlt
        omega
      have hlower : min (s a - (Lx : ℤ)) (s b) ≤ s' t.castSucc := by
        by_contra hlt_min
        push Not at hlt_min
        apply ht_not
        refine ⟨fun i hi => ?_, fun j hj => ?_⟩
        · have hi_le_a : i ≤ a := le_trans hi (le_of_lt ht_lt_a)
          rw [← hs'_eq_on_le_a i hi_le_a, ← hst_eq]
          exact ht_cut'.1 i hi
        · by_cases hja : j ≤ a
          · rw [← hs'_eq_on_le_a j hja, ← hst_eq]
            exact ht_cut'.2 j hj
          · have ha_lt_j : a ≤ j := le_of_lt (not_le.mp hja)
            by_cases hjk : j ≤ k.castSucc
            · have h1 := hs_ge_on_a_k j ha_lt_j hjk
              have h2 : min (s a - (Lx : ℤ)) (s b) ≤ s a - (Lx : ℤ) := min_le_left _ _
              omega
            · have h1 := hs_ge_sb_on_suffix j (not_le.mp hjk)
              have h2 : min (s a - (Lx : ℤ)) (s b) ≤ s b := min_le_right _ _
              omega
      exact ⟨hlower, hupper⟩
    · have hLx_le : (Lx : ℤ) ≤ (L : ℤ) := by
        have : Lx ≤ L := Nat.le_add_right Lx Ly
        omega
      have : s a - min (s a - (Lx : ℤ)) (s b) ≤ (L : ℤ) + 1 := by
        rcases min_cases (s a - (Lx : ℤ)) (s b) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      omega
  -- Region 2: `a ≤ t < b`
  have hT2 : T2.card ≤ L + 1 := by
    refine card_le_of_injOn_Icc T2 (fun t => s' t.castSucc)
      (s a) (s a + (L : ℤ)) (L + 1) ?_ ?_ ?_
    · refine (injOn_val_cuts s').mono ?_
      intro t ht
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp ht).1).1
    · intro t ht
      have ht_diff := (Finset.mem_filter.mp ht).1
      rcases (Finset.mem_filter.mp ht).2 with ⟨ha_le, hlt_b⟩
      have ht_cut' : IsRightCut s' t := mem_cuts_iff.mp (Finset.mem_sdiff.mp ht_diff).1
      have hlo : s a ≤ s' t.castSucc := by
        rw [← hs'_eq_on_le_a a le_rfl]
        exact ht_cut'.1 a ha_le
      have hhi : s' t.castSucc ≤ s a + (L : ℤ) := by
        have hlt := ht_cut'.2 b hlt_b
        rw [hs'_b] at hlt
        omega
      exact ⟨hlo, hhi⟩
    · omega
  -- Region 3: `b ≤ t`
  have hT3 : T3.card ≤ L + 1 := by
    refine card_le_of_injOn_Icc T3 (fun t => s t.castSucc)
      (s b) (max (s a) (s b + (Ly : ℤ)) - 1) (L + 1) ?_ ?_ ?_
    · intro t₁ ht₁ t₂ ht₂ heq
      have ht₁' := (Finset.mem_sdiff.mp (Finset.mem_filter.mp ht₁).1).1
      have ht₂' := (Finset.mem_sdiff.mp (Finset.mem_filter.mp ht₂).1).1
      have hb₁ : b ≤ t₁.castSucc := (Finset.mem_filter.mp ht₁).2
      have hb₂ : b ≤ t₂.castSucc := (Finset.mem_filter.mp ht₂).2
      refine injOn_val_cuts s' ht₁' ht₂' ?_
      change s' t₁.castSucc = s' t₂.castSucc
      rw [hs'_eq_on_ge_b t₁.castSucc hb₁, hs'_eq_on_ge_b t₂.castSucc hb₂]
      change s t₁.castSucc = s t₂.castSucc at heq
      rw [heq]
    · intro t ht
      have ht_diff := (Finset.mem_filter.mp ht).1
      have hb_le : b ≤ t.castSucc := (Finset.mem_filter.mp ht).2
      have ht_cut' : IsRightCut s' t := mem_cuts_iff.mp (Finset.mem_sdiff.mp ht_diff).1
      have ht_not : ¬ IsRightCut s t := mt mem_cuts_iff.mpr (Finset.mem_sdiff.mp ht_diff).2
      have hlo : s b ≤ s t.castSucc := hs_ge_sb_on_suffix t.castSucc (lt_of_lt_of_le hk_lt_b hb_le)
      have hhi : s t.castSucc ≤ max (s a) (s b + (Ly : ℤ)) - 1 := by
        by_contra hge_max
        push Not at hge_max
        apply ht_not
        refine ⟨fun i hi => ?_, fun j hj => ?_⟩
        · by_cases hbi : b ≤ i
          · have h1 := ht_cut'.1 i hi
            rw [hs'_eq_on_ge_b i hbi, hs'_eq_on_ge_b t.castSucc hb_le] at h1
            omega
          · have hib : i ≤ b := le_of_lt (not_le.mp hbi)
            by_cases hik : i ≤ k.castSucc
            · have h1 := hs_le_sa_on_prefix i hik
              have h2 : s a ≤ max (s a) (s b + (Ly : ℤ)) := le_max_left _ _
              omega
            · have h1 := hs_le_on_k_b i (not_le.mp hik) hib
              have h2 : s b + (Ly : ℤ) ≤ max (s a) (s b + (Ly : ℤ)) := le_max_right _ _
              omega
        · have hbj : b ≤ j := le_trans hb_le (le_of_lt hj)
          have h1 := ht_cut'.2 j hj
          rw [hs'_eq_on_ge_b j hbj, hs'_eq_on_ge_b t.castSucc hb_le] at h1
          omega
      exact ⟨hlo, hhi⟩
    · have hLy_le : (Ly : ℤ) ≤ (L : ℤ) := by
        have : Ly ≤ L := Nat.le_add_left Ly Lx
        omega
      have : max (s a) (s b + (Ly : ℤ)) - s b ≤ (L : ℤ) + 1 := by
        rcases max_cases (s a) (s b + (Ly : ℤ)) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      omega
  calc Diff.card = ((T1 ∪ T2) ∪ T3).card := by rw [hDiff_eq]
    _ ≤ (T1 ∪ T2).card + T3.card := Finset.card_union_le _ _
    _ ≤ (T1.card + T2.card) + T3.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ (L + 1) + (L + 1) + (L + 1) := by omega
    _ = 3 * (L + 1) := by omega

/-- **Lemma 3 (`RESULT.md`, Section "A bound for missing cut times")**:
Complete bundled statement of the cut-insertion injection across edge `(k, k + 1)`. -/
theorem lemma3_cut_insertion {p eps : ℝ} (hp : (4 / 5 : ℝ) < p) (hp1 : p < 1)
    (he0 : 0 ≤ eps) (he1 : eps < 1)
    {n : ℕ} (w : Fin n → Bool) (k : Fin n) :
    Function.Injective (fun s : Path n =>
      (insertCutPath s k, unfoldSpans (revHalf s k), unfoldSpans (fwdHalf s k), s.step k)) ∧
    ∀ s : Path n,
      let s' := insertCutPath s k
      let spx := unfoldSpans (revHalf s k)
      let spy := unfoldSpans (fwdHalf s k)
      let L := spx.sum + spy.sum
      k ∈ cuts s' ∧
      (∀ a ∈ spx, 0 < a) ∧ spx.IsChain (· > ·) ∧
      (∀ a ∈ spy, 0 < a) ∧ spy.IsChain (· > ·) ∧
      W p eps w s ≤ M_const p eps * (rho p) ^ L * W p eps w s' ∧
      (cuts s' \ cuts s).card ≤ 3 * (L + 1) :=
  ⟨insertCut_injective k, fun s =>
    ⟨mem_cuts_insertCutPath s k,
     unfoldSpans_pos (revHalf s k),
     unfoldSpans_strictly_decreasing (revHalf s k),
     unfoldSpans_pos (fwdHalf s k),
     unfoldSpans_strictly_decreasing (fwdHalf s k),
     insertCut_weight_bound hp hp1 he0 he1 w s k,
     insertCut_new_cuts_bound s k⟩⟩

end BlachereScenery
