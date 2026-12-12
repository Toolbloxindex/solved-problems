module

public import PPT2Dim10.Bounds

@[expose] public section

namespace QCh
open Matrix Finset
noncomputable section
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000

def first (x : D → ℝ) (i : Fin 3) := x (Fin.castAdd 7 i)
def last7 (x : D → ℝ) (i : Fin 7) := x (Fin.natAdd 3 i)
def smallPart (x : D → ℝ) := first x ⬝ᵥ first x

lemma dot_parts (x y : D → ℝ) :
    x ⬝ᵥ y = first x ⬝ᵥ first y + last7 x ⬝ᵥ last7 y := by
  exact Fin.sum_univ_add (a := 3) (b := 7) (fun i => x i * y i)

lemma first_bound (k : Rows) (v : D → ℝ) :
    (first (z k) ⬝ᵥ first v)^2 ≤ 2^322 * smallPart v := by
  have hh : first (z k) ⬝ᵥ first (z k) ≤ 2^322 := by
    have e := of_decide_eq_true (every_iff.mp zsmall k k.isLt)
    have ee : ((total 3 (fun i => Z k i * Z k i) : ℤ) : ℝ) ≤ 2^322 := by exact_mod_cast e
    rw [total_cast] at ee
    simp only [Int.cast_mul] at ee
    exact ee
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (length_nn (first v)))
  simpa only [smallPart, dotProduct, sq] using sum_mul_sq_le_sq_mul_sq univ (first (z k)) (first v)

lemma find_rows {n : ℕ} (s : Finset Rows) (hs : n ≤ s.card) :
    ∃ f : Fin n ↪ Rows, ∀ i, f i ∈ s := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card s by simpa using hs)
  exact ⟨f.trans (Function.Embedding.subtype _), fun i => (f i).property⟩

def bad (x : D → ℝ) := univ.filter fun k : Rows => (z k ⬝ᵥ x)^2 ≤ 2^260 * (x ⬝ᵥ x)

lemma few_bad (x : D → ℝ) (hx : 0 < x ⬝ᵥ x) : (bad x).card < 10 := by
  by_contra! h
  obtain ⟨f,hf⟩ := find_rows _ h
  have hh := (row_bound bound10 test10 f x).trans
    (sum_le_sum (g := fun _ => 2^260 * (x ⬝ᵥ x)) (fun i _ => (mem_filter.mp (hf i)).2))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
  norm_num at hh
  linarith

lemma fewer_bad (v : D → ℝ) (hv : 0 < v ⬝ᵥ v) (hs : 2^60 * smallPart v < v ⬝ᵥ v) :
    (bad v).card < 7 := by
  by_contra! h
  obtain ⟨f,hf⟩ := find_rows _ h
  have aux (i : Fin 7) :
      ((mat tailZ : Matrix Rows (Fin 7) ℝ) (f i) ⬝ᵥ last7 v)^2 ≤ 2^264 * (v ⬝ᵥ v) := by
    change (last7 (z (f i)) ⬝ᵥ last7 v)^2 ≤ _
    have hb := (mem_filter.mp (hf i)).2
    rw [dot_parts] at hb
    linarith only [hb, first_bound (f i) v, hs, hv,
      sq_nonneg (2 * (first (z (f i)) ⬝ᵥ first v) + last7 (z (f i)) ⬝ᵥ last7 v)]
  have hh := (row_bound bound7 test7 f (last7 v)).trans (sum_le_sum (fun i _ => aux i))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
  norm_num at hh
  have he : v ⬝ᵥ v = smallPart v + last7 v ⬝ᵥ last7 v := dot_parts v v
  linarith

lemma common_row (x y : D → ℝ) (hx : 0 < x ⬝ᵥ x) (hy : 0 < y ⬝ᵥ y)
    (hs : 2^60 * smallPart y < y ⬝ᵥ y) :
    2^520 * (x ⬝ᵥ x) * (y ⬝ᵥ y) ≤ ∑ k : Rows, (z k ⬝ᵥ x)^2 * (z k ⬝ᵥ y)^2 := by
  have h : (bad x ∪ bad y).card < (univ : Finset Rows).card := by
    rw [card_univ, Fintype.card_fin]
    have := card_union_le (bad x) (bad y)
    have := few_bad x hx
    have := fewer_bad y hy hs
    omega
  obtain ⟨k,hk,hk'⟩ := exists_mem_notMem_of_card_lt_card h
  simp only [bad, mem_union, mem_filter, mem_univ, true_and, not_or, not_le] at hk'
  refine le_trans ?_ (single_le_sum (f := fun j => (z j ⬝ᵥ x)^2 * (z j ⬝ᵥ y)^2)
    (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hk)
  convert mul_le_mul hk'.1.le hk'.2.le (by positivity) (sq_nonneg _) using 1
  ring

theorem product_gap (x y : D → ℝ) :
    2^520 * (x ⬝ᵥ x) * (y ⬝ᵥ y) ≤ 2^640 * smallPart x * smallPart y +
      ∑ k : Rows, (z k ⬝ᵥ x)^2 * (z k ⬝ᵥ y)^2 := by
  have hn := length_nn (first x)
  have hm := length_nn (first y)
  have hp : 0 ≤ 2^640 * smallPart x * smallPart y := by unfold smallPart; positivity
  have hs : 0 ≤ ∑ k : Rows, (z k ⬝ᵥ x)^2 * (z k ⬝ᵥ y)^2 :=
    sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  rcases (length_nn x).eq_or_lt with h|hx
  · rw [← h, mul_zero, zero_mul]; exact add_nonneg hp hs
  rcases (length_nn y).eq_or_lt with h|hy
  · rw [← h, mul_zero]; exact add_nonneg hp hs
  by_cases sy : 2^60 * smallPart y < y ⬝ᵥ y
  · exact (common_row x y hx hy sy).trans (le_add_of_nonneg_left hp)
  by_cases sx : 2^60 * smallPart x < x ⬝ᵥ x
  · have h := common_row y x hy hx sx
    simp_rw [mul_comm ((z _ ⬝ᵥ y)^2)] at h
    linarith
  refine le_trans ?_ (le_add_of_nonneg_right hs)
  have e := mul_le_mul (le_of_not_gt sx) (le_of_not_gt sy) hy.le
    (hx.le.trans (le_of_not_gt sx))
  linarith

end
end QCh
