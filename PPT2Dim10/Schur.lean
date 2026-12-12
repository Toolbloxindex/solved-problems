module

public import PPT2Dim10.Base
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace QCh
open Matrix Finset
noncomputable section

def SymT (n : ℕ) (a : Tab) := ∀ i < n, ∀ j < n, a i j = a j i

def form (a : Tab) (s : Finset ℕ) (x : ℕ → ℝ) :=
  ∑ i ∈ s, ∑ j ∈ s, x i * (a i j : ℝ) * x j

def Good (n m : ℕ) (a : Tab) := ∀ s ⊆ range n, s.card ≤ m → ∀ x, 0 ≤ form a s x

variable {n m : ℕ} {a : Tab} {p : ℤ}

lemma step_sym (ha : SymT (n+1) a) : SymT n (step a p n) := by
  intro i hi j hj
  unfold step border
  rw [ha i (by omega) j (by omega), ha i (by omega) n (by omega),
    ha j (by omega) n (by omega), mul_comm (a n i)]

lemma form_insert (ha : SymT (n+1) a) {s : Finset ℕ} (hs : s ⊆ range n) (x : ℕ → ℝ) :
    form a (insert n s) x = form a s x + x n * (a n n : ℝ) * x n +
      2 * x n * ∑ i ∈ s, (a n i : ℝ) * x i := by
  have hn : n ∉ s := fun h => (Nat.lt_irrefl n) (mem_range.mp (hs h))
  have aux : ∀ i ∈ s, x i * (a i n : ℝ) * x n = x n * ((a n i : ℝ) * x i) := by
    intro i hi
    rw [ha i (Nat.lt_succ_of_lt (mem_range.mp (hs hi))) n (by omega)]
    ring
  unfold form
  simp only [sum_insert hn, sum_add_distrib]
  rw [sum_congr rfl aux, ← mul_sum]
  simp only [mul_assoc, ← mul_sum]
  ring

lemma schur_id (ha : SymT (n+1) a) (hc : pivot a p n = true)
    {s : Finset ℕ} (hs : s ⊆ range n) (x : ℕ → ℝ) :
    (a n n : ℝ) * form a s x = (p : ℝ) * form (step a p n) s x +
      (∑ i ∈ s, (a n i : ℝ) * x i)^2 := by
  simp only [pivot, Bool.and_eq_true, every_iff, beq_iff_eq] at hc
  unfold form
  rw [sq, sum_mul]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  have hi' := mem_range.mp (hs hi)
  have hj' := mem_range.mp (hs hj)
  have h : p * step a p n i j = border a n i j :=
    Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero (hc.2 i hi' j hj'))
  have e := congrArg (Int.cast (R := ℝ)) h
  simp only [border, Int.cast_mul, Int.cast_sub, ha i (by omega) n (by omega)] at e
  linear_combination -(x i * x j) * e

lemma lift_step (ha : SymT (n+1) a) (hp : 0 < p) (hc : pivot a p n = true)
    (hl : Good n m (step a p n)) {s : Finset ℕ} (hs : s ⊆ range n) (hm : s.card ≤ m)
    (x : ℕ → ℝ) : 0 ≤ form a s x ∧ 0 ≤ form a (insert n s) x := by
  have hd : 0 < a n n := of_decide_eq_true (Bool.and_eq_true_iff.mp hc).1
  have hd' : (0 : ℝ) < a n n := by exact_mod_cast hd
  have hn := mul_nonneg (show (0 : ℝ) ≤ p by exact_mod_cast hp.le) (hl s hs hm x)
  have e := schur_id ha hc hs x
  constructor
  · apply nonneg_of_mul_nonneg_right _ hd'
    rw [e]
    exact add_nonneg hn (sq_nonneg _)
  · apply nonneg_of_mul_nonneg_right _ hd'
    rw [form_insert ha hs x, mul_add, mul_add, e]
    linarith only [hn, sq_nonneg ((a n n : ℝ) * x n + ∑ i ∈ s, (a n i : ℝ) * x i)]

lemma ck_good (ha : SymT n a) (hp : 0 < p) (hc : ck n m a p = true) : Good n m a := by
  induction n generalizing a p m with
  | zero =>
    intro s hs
    simp only [range_zero, subset_empty] at hs
    simp [hs, form]
  | succ n ih =>
    cases m with
    | zero =>
      intro s _ h
      simp [card_eq_zero.mp (Nat.eq_zero_of_le_zero h), form]
    | succ m =>
      simp only [ck, beq_iff_eq, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        Bool.and_eq_true] at hc
      have hd : 0 < a n n := of_decide_eq_true (Bool.and_eq_true_iff.mp hc.1.1).1
      have hl := ih (step_sym ha) hd hc.1.2
      intro s hs hm x
      rw [range_add_one] at hs
      by_cases h : n ∈ s
      · have ht : s.erase n ⊆ range n := by
          intro i hi
          exact (mem_insert.mp (hs (mem_of_mem_erase hi))).resolve_left (ne_of_mem_erase hi)
        have hcard : (s.erase n).card ≤ m := by rw [card_erase_of_mem h]; omega
        simpa [insert_erase h] using (lift_step ha hp hc.1.1 hl ht hcard x).2
      · have ht : s ⊆ range n := by
          intro i hi
          exact (mem_insert.mp (hs hi)).resolve_left (by rintro rfl; contradiction)
        by_cases small : m+1 < n+1
        · exact ih (fun i hi j hj => ha i (by omega) j (by omega)) hp
            (by simpa [small] using hc.2) s ht hm x
        · have e := card_le_card ht
          rw [card_range] at e
          exact (lift_step ha hp hc.1.1 hl ht (by omega) x).1

lemma psd_good (ha : SymT n a) (hp : 0 < p) (hc : psd n a p = true) : Good n n a := by
  induction n generalizing a p with
  | zero => exact ck_good ha hp rfl
  | succ n ih =>
    intro s hs _ x
    let u := s.erase n
    have hu : u ⊆ range n := by
      intro i hi
      have := mem_range.mp (hs (mem_of_mem_erase hi))
      have := ne_of_mem_erase hi
      exact mem_range.mpr (by omega)
    have hcard := card_le_card hu
    rw [card_range] at hcard
    have cases' : s = u ∨ s = insert n u := by
      by_cases h : n ∈ s
      · exact Or.inr (insert_erase h).symm
      · exact Or.inl (erase_eq_of_notMem h).symm
    rw [psd] at hc
    split at hc
    · rename_i h
      simp only [Bool.and_eq_true, every_iff, beq_iff_eq] at hc
      have e := ih (fun i hi j hj => ha i (by omega) j (by omega)) hp hc.2 u hu hcard x
      have z : ∑ i ∈ u, (a n i : ℝ) * x i = 0 := by
        apply sum_eq_zero
        intro i hi
        have hh := mem_range.mp (hu hi)
        simp [ha n (by omega) i (by omega), hc.1 i hh]
      rcases cases' with eq | eq
      · rwa [eq]
      · rw [eq, form_insert ha hu x, z, beq_iff_eq.mp h]
        simpa
    · obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp hc
      have hd : 0 < a n n := of_decide_eq_true (Bool.and_eq_true_iff.mp hl).1
      have e := lift_step ha hp hl (ih (step_sym ha) hd hr) hu hcard x
      rcases cases' with eq | eq
      · rw [eq]; exact e.1
      · rw [eq]; exact e.2

theorem Good.sub {k : ℕ} (hg : Good n m a) (hs : SymT n a)
    (f : Fin k → ℕ) (hf : Function.Injective f) (hn : ∀ i, f i < n) (hk : k ≤ m) :
    (Matrix.of fun i j => (a (f i) (f j) : ℝ)).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    simp [hs (f j) (hn j) (f i) (hn i)]
  intro x
  let y := Function.extend f x (fun _ => 0)
  have hy : ∀ i, y (f i) = x i := fun i => hf.extend_apply _ _ i
  have h := hg (univ.image f) (by
    intro l hl
    obtain ⟨i, _, rfl⟩ := mem_image.mp hl
    exact mem_range.mpr (hn i)) (by simpa [card_image_of_injective _ hf] using hk) y
  simpa only [form, sum_image hf.injOn, hy, dotProduct, mulVec, star_trivial, of_apply,
    mul_sum, mul_assoc] using h

theorem checked_psd (h : isPSD a = true) : (m10 a).PosSemidef := by
  simp only [isPSD, sym, eqT, Bool.and_eq_true, every_iff, beq_iff_eq] at h
  exact (psd_good h.1 (by decide : (0 : ℤ) < 1) h.2).sub h.1
    (fun i : D => i.val) Fin.val_injective Fin.isLt le_rfl

end
end QCh
