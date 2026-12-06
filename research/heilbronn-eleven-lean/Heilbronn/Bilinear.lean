import Heilbronn.SearchRules
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Heilbronn

open scoped BigOperators

abbrev FormMatrix := Fin 11 → Fin 11 → ℤ
abbrev FormBox := Fin 11 → Interval

def InFormBox (b : FormBox) (p : Fin 11 → ℝ) : Prop :=
  ∀ i, ((b i).lo : ℝ) ≤ p i ∧ p i ≤ ((b i).hi : ℝ)

noncomputable def bilinear (A : FormMatrix) (x y : Fin 11 → ℝ) : ℝ :=
  ∑ j, (∑ i, (A i j : ℝ) * x i) * y j

private def slopeInterval (A : FormMatrix) (x : FormBox) (j : Fin 11) : Interval :=
  ⟨∑ i, min (A i j * (x i).lo) (A i j * (x i).hi),
    ∑ i, max (A i j * (x i).lo) (A i j * (x i).hi)⟩

private def productUpper (a b : Interval) : ℤ :=
  max (max (a.lo * b.lo) (a.hi * b.lo)) (max (a.lo * b.hi) (a.hi * b.hi))

def bilinearUpper (A : FormMatrix) (x y : FormBox) : ℤ :=
  ∑ j, productUpper (slopeInterval A x j) (y j)

private theorem scalar_interval {a b x : ℝ} (h : a ≤ x ∧ x ≤ b) (c : ℝ) :
    min (c * a) (c * b) ≤ c * x ∧ c * x ≤ max (c * a) (c * b) := by
  rcases le_total 0 c with hc | hc
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left h.1 hc),
      (mul_le_mul_of_nonneg_left h.2 hc).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left h.2 hc),
      (mul_le_mul_of_nonpos_left h.1 hc).trans (le_max_left _ _)⟩

private theorem slopeInterval_sound {A : FormMatrix} {b : FormBox} {x : Fin 11 → ℝ}
    (hx : InFormBox b x) (j : Fin 11) :
    ((slopeInterval A b j).lo : ℝ) ≤ ∑ i, (A i j : ℝ) * x i ∧
    ∑ i, (A i j : ℝ) * x i ≤ ((slopeInterval A b j).hi : ℝ) := by
  constructor <;> simp only [slopeInterval, Int.cast_sum, Int.cast_min, Int.cast_max, Int.cast_mul]
  · exact Finset.sum_le_sum (fun i _ => (scalar_interval (hx i) (A i j : ℝ)).1)
  · exact Finset.sum_le_sum (fun i _ => (scalar_interval (hx i) (A i j : ℝ)).2)

private theorem productUpper_sound {a b : Interval} {x y : ℝ}
    (hx : ((a.lo : ℝ) ≤ x ∧ x ≤ (a.hi : ℝ))) (hy : ((b.lo : ℝ) ≤ y ∧ y ≤ (b.hi : ℝ))) :
    x * y ≤ (productUpper a b : ℝ) := by
  refine (scalar_interval hy x).2.trans ?_
  simp only [productUpper, Int.cast_max, Int.cast_mul]
  apply max_le
  · rw [mul_comm x (b.lo : ℝ)]
    exact (scalar_interval hx (b.lo : ℝ)).2.trans (by
      rw [mul_comm (b.lo : ℝ) (a.lo : ℝ), mul_comm (b.lo : ℝ) (a.hi : ℝ)]
      exact le_max_left _ _)
  · rw [mul_comm x (b.hi : ℝ)]
    exact (scalar_interval hx (b.hi : ℝ)).2.trans (by
      rw [mul_comm (b.hi : ℝ) (a.lo : ℝ), mul_comm (b.hi : ℝ) (a.hi : ℝ)]
      exact le_max_right _ _)

theorem bilinearUpper_sound {A : FormMatrix} {a b : FormBox} {x y : Fin 11 → ℝ}
    (hx : InFormBox a x) (hy : InFormBox b y) :
    bilinear A x y ≤ (bilinearUpper A a b : ℝ) := by
  rw [bilinear, bilinearUpper, Int.cast_sum]
  exact Finset.sum_le_sum (fun j _ => productUpper_sound (slopeInterval_sound hx j) (hy j))

/-- The maximum in a horizontal variable lies at an endpoint. This split
preserves an upper bound because the vertical coordinates are held fixed. -/
inductive VertexBound
  | leaf
  | endpoints (axis : Fin 11) (lo hi : VertexBound)

def VertexBound.check (A : FormMatrix) (b : FormBox) (cap : ℤ) (a : FormBox) : VertexBound → Bool
  | .leaf => decide (bilinearUpper A a b ≤ cap)
  | .endpoints i l r =>
    check A b cap (Function.update a i (pointInterval (a i).lo)) l &&
    check A b cap (Function.update a i (pointInterval (a i).hi)) r

private theorem freeze_axis {a : FormBox} {x : Fin 11 → ℝ} (hx : InFormBox a x)
    (i : Fin 11) (z : ℤ) :
    InFormBox (Function.update a i (pointInterval z)) (Function.update x i (z : ℝ)) := by
  intro j
  by_cases h : j = i
  · subst j; simp [pointInterval]
  · simpa only [Function.update_of_ne h] using hx j

private theorem bilinear_rowForm (A : FormMatrix) (x y : Fin 11 → ℝ) :
    bilinear A x y = ∑ i, x i * ∑ j, (A i j : ℝ) * y j := by
  simp only [bilinear, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  ext i
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem bilinear_step {A : FormMatrix} {x y : Fin 11 → ℝ} (i : Fin 11) (v : ℝ) :
    bilinear A (Function.update x i v) y - bilinear A x y =
      (v - x i) * ∑ j, (A i j : ℝ) * y j := by
  rw [bilinear_rowForm, bilinear_rowForm]
  have split_sum (z : Fin 11 → ℝ) :
      (∑ k, z k * ∑ j, (A k j : ℝ) * y j) =
        (∑ k ∈ Finset.univ.erase i, z k * ∑ j, (A k j : ℝ) * y j) +
          z i * ∑ j, (A i j : ℝ) * y j :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
  rw [split_sum (Function.update x i v), split_sum x]
  have he : (∑ k ∈ Finset.univ.erase i, Function.update x i v k * ∑ j, (A k j : ℝ) * y j) =
      ∑ k ∈ Finset.univ.erase i, x k * ∑ j, (A k j : ℝ) * y j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [he, Function.update_self]
  ring

theorem VertexBound.sound {A : FormMatrix} {a b : FormBox} {x y : Fin 11 → ℝ} {cap : ℤ}
    {w : VertexBound} (h : w.check A b cap a = true) (hx : InFormBox a x) (hy : InFormBox b y) :
    bilinear A x y ≤ (cap : ℝ) := by
  induction w generalizing a x with
  | leaf => exact (bilinearUpper_sound hx hy).trans (by exact_mod_cast of_decide_eq_true h)
  | endpoints i l r il ir =>
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
    rcases le_total 0 (∑ j, (A i j : ℝ) * y j) with hs | hs
    · have hm := mul_nonneg (sub_nonneg.mpr (hx i).2) hs
      rw [← bilinear_step (A := A) (y := y) i ((a i).hi : ℝ)] at hm
      exact (sub_nonneg.mp hm).trans (ir hr (freeze_axis hx i (a i).hi))
    · have hm := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hx i).1) hs
      rw [← bilinear_step (A := A) (y := y) i ((a i).lo : ℝ)] at hm
      exact (sub_nonneg.mp hm).trans (il hl (freeze_axis hx i (a i).lo))

#print axioms VertexBound.sound

end Heilbronn
