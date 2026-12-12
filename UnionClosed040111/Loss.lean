module

public import UnionClosed040111.Low

@[expose] public section

namespace UnionClosed040111
open Finset Real Filter
open scoped Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000

def loss (x y : ℝ) := x*binEntropy y + y*binEntropy x - binEntropy (x*y)
def diagLoss (x : ℝ) := loss x x
def tailWeight (n : ℕ) := 1/((n:ℝ)+1)
def weight (n : ℕ) := tailWeight n - tailWeight (n+1)
def mode (x : ℝ) (n : ℕ) := x*(1-x^(n+1))

lemma weight_nn (n : ℕ) : 0 ≤ weight n := by
  unfold weight tailWeight
  apply sub_nonneg.mpr
  push_cast
  gcongr
  linarith

lemma weights_sum : HasSum weight 1 := by
  apply (hasSum_iff_tendsto_nat_of_nonneg weight_nn _).mpr
  have he (n : ℕ) : ∑ i ∈ range n, weight i = 1 - tailWeight n := by
    unfold weight
    rw [sum_range_sub']
    simp [tailWeight]
  simp only [he]
  have h : Tendsto tailWeight atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub h

lemma mode_range {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (n : ℕ) : mode x n ∈ Set.Icc (0:ℝ) x := by
  exact ⟨mul_nonneg hx.1 (sub_nonneg.mpr (pow_le_one₀ hx.1 hx.2)),
    mul_le_of_le_one_right hx.1 (sub_le_self _ (pow_nonneg hx.1 _))⟩

lemma modes_sum {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    HasSum (fun n => weight n * mode x n) (-(1-x)*log (1-x)) := by
  rcases hx.2.eq_or_lt with he|hl
  · simp [he,mode]
  let f := fun n : ℕ => x^(n+1)/((n:ℝ)+1)
  have h : HasSum f (-log (1-x)) :=
    hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_nonneg hx.1])
  have hs : HasSum (fun i => f (i+1)) (-log (1-x)-x) := by
    rw [hasSum_nat_add_iff 1 (f := f)]
    simpa [f] using h
  have hh := ((weights_sum.mul_left x).sub (h.mul_left x)).add hs
  have ht : x*1 - x*(-log (1-x)) + (-log (1-x)-x) = -(1-x)*log (1-x) := by ring
  rw [ht] at hh
  refine hh.congr_fun (fun n => ?_)
  dsimp only [f,weight,tailWeight,mode]
  rw [pow_succ x (n+1)]
  ring

lemma loss_negMulLog {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    loss x y = x*(-(1-y)*log (1-y)) + y*(-(1-x)*log (1-x)) -
      (-(1-x*y)*log (1-x*y)) := by
  rcases hx.1.eq_or_lt with he|hx'
  · simp [← he,loss]
  rcases hy.1.eq_or_lt with he|hy'
  · simp [← he,loss]
  simp only [loss,binEntropy_log_inv,log_inv,log_mul hx'.ne' hy'.ne']
  ring

theorem loss_series {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    HasSum (fun n => weight n * mode x n * mode y n) (loss x y) := by
  have hxy : x*y ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hx.1 hy.1,(mul_le_of_le_one_left hy.1 hx.2).trans hy.2⟩
  rw [loss_negMulLog hx hy]
  refine (((modes_sum hy).mul_left x).add ((modes_sum hx).mul_left y)).sub
    (modes_sum hxy) |>.congr_fun (fun n => ?_)
  simp only [mode,mul_pow]
  ring

lemma diag_range {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    diagLoss x ∈ Set.Icc (0:ℝ) (x^2) := by
  have hh := loss_series hx hx
  constructor
  · exact hasSum_le (fun n => mul_nonneg (mul_nonneg (weight_nn n) (mode_range hx n).1)
      (mode_range hx n).1) hasSum_zero hh
  · have hs : HasSum (fun n => weight n * x^2) (x^2) := by
      simpa using weights_sum.mul_right (x^2)
    apply hasSum_le _ hh hs
    intro n
    rw [mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mode_range hx n).1
      (mode_range hx n).2 2) (weight_nn n)

lemma quadratic_cs (a b c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : ∀ s t : ℝ, 0 ≤ s^2*a + t^2*c - 2*s*t*b) : b ≤ √a * √c := by
  rw [← sqrt_mul ha]
  by_cases hb : b ≤ 0
  · exact hb.trans (sqrt_nonneg _)
  have hb' : 0 < b := not_le.mp hb
  apply (le_sqrt hb'.le (mul_nonneg ha hc)).mpr
  rcases ha.eq_or_lt with ha|ha
  · have h0 := h (c+1) b
    rw [← ha] at h0
    nlinarith [sq_pos_of_pos hb', mul_nonneg hc (sq_nonneg b)]
  apply le_of_mul_le_mul_left _ ha
  linarith [h b a]

theorem loss_cs {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    loss x y ≤ √(diagLoss x)*√(diagLoss y) := by
  apply quadratic_cs _ _ _ (diag_range hx).1 (diag_range hy).1
  intro s t
  refine hasSum_le (fun n => ?_) hasSum_zero
    ((((loss_series hx hx).mul_left (s^2)).add ((loss_series hy hy).mul_left (t^2))).sub
      ((loss_series hx hy).mul_left (2*s*t)))
  linarith [mul_nonneg (weight_nn n) (sq_nonneg (s*mode x n - t*mode y n))]

lemma diag_formula {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    diagLoss x = (1-x)^2*log (1-x) + (1-x^2)*log (1+x) := by
  rcases hx.2.eq_or_lt with he|hh
  · simp [he,diagLoss,loss]
  rw [diagLoss,loss_negMulLog hx hx,show 1-x*x = (1-x)*(1+x) by ring,
    log_mul (sub_pos.mpr hh).ne' (by linarith [hx.1])]
  ring

end
end UnionClosed040111
