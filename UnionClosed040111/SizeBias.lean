module

public import UnionClosed040111.Diagonal
public import UnionClosed040111.Decoupling
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

@[expose] public section

namespace UnionClosed040111
open Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000

def slope (x y : ℝ) := log (1-x*y) / log (1-x)

lemma slope_anti {x q y : ℝ} (hx : 0 < x) (hxq : x ≤ q) (hq : q < 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) : slope q y ≤ slope x y := by
  have hp := sub_pos.mpr hq
  have hl := log_neg hp (sub_lt_self _ (hx.trans_le hxq))
  have hk := sub_pos.mpr (hxq.trans_lt hq)
  have hj := log_neg hk (sub_lt_self _ hx)
  let a := log (1-x) / log (1-q)
  have ha : 0 ≤ a := div_nonneg_of_nonpos hj.le hl.le
  have hb : a ≤ 1 := (div_le_iff_of_neg hl).mpr (by
    rw [one_mul]; exact log_le_log hp (by linarith))
  have he : (1-q)^a = 1-x := by
    rw [rpow_def_of_pos hp,show log (1-q)*a = log (1-x) from mul_div_cancel₀ _ hl.ne,
      exp_log hk]
  have hh := (Real.concaveOn_rpow ha hb).2 (Set.mem_Ici.mpr hp.le)
    (Set.mem_Ici.mpr zero_le_one) hy.1 (sub_nonneg.mpr hy.2) (by ring)
  simp only [smul_eq_mul,one_rpow,he,mul_one] at hh
  rw [show y*(1-q)+(1-y) = 1-q*y by ring, show y*(1-x)+(1-y) = 1-x*y by ring] at hh
  have hxy : 0 < 1-x*y := by nlinarith [hy.2]
  have hqy : 0 < 1-q*y := by nlinarith [hy.2]
  have hlog := log_le_log hxy hh
  rw [log_rpow hqy] at hlog
  rw [slope,slope,le_div_iff_of_neg hj]
  refine hlog.trans_eq ?_
  unfold a
  ring

def supportFn (q y x : ℝ) := (binEntropy (x*y) - slope q y * binEntropy x) / x
def supportDeriv (q y x : ℝ) := (slope x y - slope q y) * log (1-x) / x^2

lemma support_deriv (q : ℝ) {y x : ℝ} (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (supportFn q y) (supportDeriv q y x) x := by
  have hxy := mul_pos hx.1 hy.1
  have hxy' := (mul_le_of_le_one_right hx.1.le hy.2).trans_lt hx.2
  have h := (((hasDerivAt_binEntropy hxy.ne' hxy'.ne).comp x
    ((hasDerivAt_id' x).mul_const y)).sub
    ((hasDerivAt_binEntropy hx.1.ne' hx.2.ne).const_mul (slope q y))).div
    (hasDerivAt_id' x) hx.1.ne'
  have hn := (log_neg (sub_pos.mpr hx.2) (sub_lt_self _ hx.1)).ne
  unfold supportFn
  convert! h using 1
  simp [Function.comp_def, supportDeriv, slope, binEntropy_log_inv, log_inv]
  rw [show y⁻¹*x⁻¹=(x*y)⁻¹ by simp,log_inv]
  field_simp
  ring

theorem supporting_line {q x y : ℝ} (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    x * supportFn q y q + slope q y * binEntropy x ≤ binEntropy (x*y) := by
  rcases hx.1.eq_or_lt with he|hx'
  · simp [← he]
  rcases hy.1.eq_or_lt with he|hy'
  · simp [← he,supportFn,slope]
  have hc : ContinuousOn (supportFn q y) (Set.Ioi 0) := by
    intro z hz
    apply ContinuousAt.continuousWithinAt
    have hn : z ≠ 0 := (Set.mem_Ioi.mp hz).ne'
    unfold supportFn
    fun_prop (disch := assumption)
  suffices hh : supportFn q y q ≤ supportFn q y x by
    unfold supportFn at hh ⊢
    rw [le_div_iff₀ hx'] at hh
    linarith
  rcases le_total x q with h|h
  · have hm : AntitoneOn (supportFn q y) (Set.Icc x q) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := supportDeriv q y) (convex_Icc x q)
        (hc.mono fun z hz => hx'.trans_le hz.1)
      · rw [interior_Icc]
        exact fun _ hz => (support_deriv q ⟨hy',hy.2⟩
          ⟨hx'.trans hz.1,hz.2.trans hq.2⟩).hasDerivWithinAt
      · rw [interior_Icc]
        intro z hz
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.mpr (slope_anti (hx'.trans hz.1) hz.2.le hq.2 hy))
          (log_neg (sub_pos.mpr (hz.2.trans hq.2)) (sub_lt_self _ (hx'.trans hz.1))).le)
          (sq_nonneg _)
    exact hm ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h
  · have hm : MonotoneOn (supportFn q y) (Set.Icc q x) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := supportDeriv q y) (convex_Icc q x)
        (hc.mono fun z hz => hq.1.trans_le hz.1)
      · rw [interior_Icc]
        exact fun _ hz => (support_deriv q ⟨hy',hy.2⟩
          ⟨hq.1.trans hz.1,hz.2.trans_le hx.2⟩).hasDerivWithinAt
      · rw [interior_Icc]
        intro z hz
        exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (slope_anti hq.1 hz.1.le (hz.2.trans_le hx.2) hy))
          (log_neg (sub_pos.mpr (hz.2.trans_le hx.2)) (sub_lt_self _ (hq.1.trans hz.1))).le)
          (sq_nonneg _)
    exact hm ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h

variable {α : Type*} [Fintype α]

lemma size_bias_one (X : Dist α) (f : α → ℝ) (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1)
    {q : ℝ} (hq : q ∈ Set.Ioo (0:ℝ) 1) (he : avg X (fun i => binEntropy (f i)) =
      avg X f * perMass q) {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1) :
    avg X f / q * binEntropy (q*y) ≤ avg X (fun i => binEntropy (f i*y)) := by
  have hh := avg_mono X fun i => supporting_line hq (hf i) hy
  simp only [mul_comm (f _) (supportFn _ _ _),avg_add,avg_mul,he] at hh
  unfold supportFn perMass at hh
  convert hh using 1
  ring

theorem size_bias (X : Dist α) (f : α → ℝ) (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1)
    {q : ℝ} (hq : q ∈ Set.Ioo (0:ℝ) 1) (he : avg X (fun i => binEntropy (f i)) =
      avg X f * perMass q) :
    (avg X f / q)^2 * binEntropy (q*q) ≤
      avg (X.prod X) (fun ij => binEntropy (f ij.1*f ij.2)) := by
  have hm := avg_positive X (f := f) fun i => (hf i).1
  have h := mul_le_mul_of_nonneg_left (size_bias_one X f hf hq he ⟨hq.1.le,hq.2.le⟩)
    (div_nonneg hm hq.1.le)
  rw [← mul_assoc,← sq,← avg_mul] at h
  refine h.trans ?_
  have hi := avg_mono X fun i => size_bias_one X f hf hq he (hf i)
  simp only [mul_comm q (f _)] at hi
  refine hi.trans_eq ?_
  simp only [avg,Fintype.sum_prod_type_right,Dist.prod_p,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end
end UnionClosed040111
