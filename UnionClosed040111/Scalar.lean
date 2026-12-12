module

public import UnionClosed040111.BinaryEntropy
public import UnionClosed040111.Lifting

@[expose] public section

namespace UnionClosed040111
open Finset Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000

def tilted (w : ℝ) := w * √w
def normalizer (w : ℝ) := tilted w + tilted (1-w)
def B₀ (w : ℝ) := -(log (normalizer w))/2

lemma norm_pos {w : ℝ} (h : w ∈ Set.Icc (0:ℝ) 1) : 0 < normalizer w := by
  have hw := h.1
  have hw' := sub_nonneg.mpr h.2
  rcases hw.eq_or_lt with he|hp
  · simp [normalizer, tilted, ← he]
  · unfold normalizer tilted
    positivity

lemma logarithm_lower {z : ℝ} (hz : 0 < z) (hle : z ≤ 1) :
    2*((1-z)/(1+z)) ≤ -log z := by
  let x := (1-z)/(1+z)
  have hn : 0 ≤ x := div_nonneg (sub_nonneg.mpr hle) (by linarith)
  have hx : x < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h := Real.sum_range_le_log_div hn hx 1
  have he : (1+x)/(1-x) = z⁻¹ := by
    rw [div_eq_iff (by linarith : 1-x ≠ 0)]
    unfold x
    field_simp
    ring
  rw [he, Real.log_inv] at h
  norm_num at h
  change 2*x ≤ _
  linarith

/-- After applying the one-term logarithm bound the remaining polynomial is a cube. -/
theorem B₀_quadratic {w : ℝ} (hw : w ∈ Set.Icc (0:ℝ) 1) :
    2/3*w*(1-w) ≤ B₀ w := by
  have ha := hw.1
  have hb := sub_nonneg.mpr hw.2
  let t := √(w*(1-w))
  have ht : 0 ≤ t := sqrt_nonneg _
  have ht2 : t^2 = w*(1-w) := sq_sqrt (mul_nonneg ha hb)
  have hl : t ≤ 1/2 := by nlinarith [sq_nonneg (w-1/2)]
  have he : (normalizer w)^2 = 1 - 3*t^2 + 2*t^3 := by
    rw [show t^3 = w*(1-w)*t by rw [← ht2]; ring, ht2]
    unfold t normalizer tilted
    rw [Real.sqrt_mul ha]
    ring_nf
    nlinarith only [congrArg (fun q : ℝ => w^2*q) (sq_sqrt ha),
      congrArg (fun q : ℝ => (1-w)^2*q) (sq_sqrt hb)]
  have hp := norm_pos hw
  have hz : (normalizer w)^2 ≤ 1 := by
    nlinarith only [he, mul_nonneg (sq_nonneg t) (show 0 ≤ 3-2*t by linarith)]
  have h := logarithm_lower (by positivity) hz
  rw [Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  have hc : 8/3*t^2 ≤ 2*((1-normalizer w^2)/(1+normalizer w^2)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), he]
    nlinarith only [mul_nonneg (sq_nonneg t)
      (pow_nonneg (show 0 ≤ 1-2*t by linarith) 3)]
  unfold B₀
  linarith

def bern (z : ℝ) (hz : z ∈ Set.Icc (0:ℝ) 1) : Dist Bool where
  p b := if b then z else 1-z
  nonneg b := by cases b; exact sub_nonneg.mpr hz.2; exact hz.1
  sum_eq_one := by rw [Fintype.sum_bool]; simp

lemma bool_complement (X : Dist Bool) : X.p false = 1-X.p true := by
  have h := X.sum_eq_one
  rw [Fintype.sum_bool] at h
  linarith

lemma entropy_bool (X : Dist Bool) : entropy X = binEntropy (X.p true) := by
  rw [entropy_eq, avg, Fintype.sum_bool, bool_complement]
  simp only [binEntropy_log_inv, log_inv]
  ring

lemma tilt_term {x w s : ℝ} (hx : 0 ≤ x) (hw : 0 < x → 0 < w) (hs : 0 < s) :
    2*x*log (x/(tilted w/s)) =
      3*x*log (x/w) - x*log x + 2*x*log s := by
  rcases hx.eq_or_lt with he|hp
  · simp [← he]
  have h := hw hp
  unfold tilted
  rw [log_div hp.ne' (by positivity), log_div (by positivity) hs.ne',
    log_mul h.ne' (by positivity), log_sqrt h.le, log_div hp.ne' h.ne']
  ring

theorem scalar_kl {X Y : Dist Bool} (h : AbsCont X Y) :
    4 * B₀ (Y.p true) ≤ binEntropy (X.p true) + 3 * kl X Y := by
  let s := normalizer (Y.p true)
  have hs : 0 < s := norm_pos ⟨Y.nonneg _,Y.p_le_one _⟩
  have hn : tilted (Y.p true) + tilted (Y.p false) = s := by
    rw [bool_complement]
    rfl
  let Z : Dist Bool := {
    p := fun b => tilted (Y.p b)/s
    nonneg := fun b => div_nonneg (mul_nonneg (Y.nonneg _) (sqrt_nonneg _)) hs.le
    sum_eq_one := by rw [Fintype.sum_bool, ← add_div, hn, div_self hs.ne'] }
  have hz : AbsCont X Z := fun b hb =>
    div_pos (mul_pos (h b hb) (sqrt_pos_of_pos (h b hb))) hs
  have hk := kl_nonneg hz
  have h1 := tilt_term (X.nonneg true) (h true) hs
  have h2 := tilt_term (X.nonneg false) (h false) hs
  rw [← entropy_bool X, entropy_eq]
  unfold kl avg at hk ⊢
  simp only [Fintype.sum_bool] at hk ⊢
  change 0 ≤ X.p true * log (X.p true / (tilted (Y.p true)/s)) +
    X.p false * log (X.p false / (tilted (Y.p false)/s)) at hk
  change 4*(-log s / 2) ≤ _
  have ht := X.sum_eq_one
  rw [Fintype.sum_bool] at ht
  linarith [congrArg (fun u => u*log s) ht]

abbrev Outcome := Option (Fin 4)

def total (r : Dist Outcome) := ∑ i : Fin 4, r.p (some i)

lemma total_eq (r : Dist Outcome) : (r.map Option.isSome).p true = total r := by
  classical
  rw [Dist.map_p, sum_filter, Fintype.sum_option]
  simp [total]

lemma total_mem (r : Dist Outcome) : total r ∈ Set.Icc (0:ℝ) 1 := by
  rw [← total_eq]
  exact ⟨Dist.nonneg _ _, Dist.p_le_one _ _⟩

lemma entropy_chord {t x z : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hx : 0 ≤ x) (hxz : x ≤ z) (hp : 0 < z) :
    binEntropy t + x/z*((1-t)*binEntropy z - binEntropy t) ≤
    binEntropy (t+(1-t)*x) := by
  have hc := Real.strictConcave_binEntropy.concaveOn
  have a := hc.2 (show (1:ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one,le_rfl⟩) hz
    ht.1 (sub_nonneg.mpr ht.2) (by ring)
  simp only [smul_eq_mul, binEntropy_one, mul_zero, zero_add, mul_one] at a
  have hu : t + (1-t)*z ∈ Set.Icc (0:ℝ) 1 :=
    ⟨add_nonneg ht.1 (mul_nonneg (sub_nonneg.mpr ht.2) hz.1),
     by nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hz.2)]⟩
  have hq : 0 ≤ x/z := div_nonneg hx hp.le
  have b := hc.2 ht hu (sub_nonneg.mpr ((div_le_one hp).mpr hxz)) hq (by ring)
  simp only [smul_eq_mul] at b
  rw [show (1-x/z)*t + x/z*(t+(1-t)*z) = t+(1-t)*x by field_simp; ring] at b
  linarith [mul_le_mul_of_nonneg_left a hq]

def post (t : ℝ) (r y : Dist Outcome) (B : ℝ) : Prop :=
  4*(1-t)*B ≤ (∑ j : Fin 4, binEntropy (t+(1-t)*r.p (some j))) -
    3*binEntropy t + 3*(1-t)*kl r y

theorem scalar_posterior (r y : Dist Outcome) (h : AbsCont r y)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : post t r y (B₀ (total y)) := by
  have hz := total_mem r
  have hle (i : Fin 4) : r.p (some i) ≤ total r :=
    single_le_sum (f := fun i : Fin 4 => r.p (some i))
      (fun j _ => r.nonneg _) (mem_univ i)
  have hs : 3*binEntropy t + (1-t)*binEntropy (total r) ≤
      ∑ i : Fin 4, binEntropy (t+(1-t)*r.p (some i)) := by
    rcases hz.1.eq_or_lt with he|hp
    · have he' (i : Fin 4) : r.p (some i) = 0 :=
        le_antisymm ((hle i).trans he.ge) (r.nonneg _)
      simp [← he, he']
      linarith [Real.binEntropy_nonneg ht.1 ht.2]
    · have hh := sum_le_sum (s := (univ : Finset (Fin 4)))
        (fun i _ => entropy_chord ht hz (r.nonneg _) (hle i) hp)
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← sum_mul, ← sum_div, show (∑ i : Fin 4, r.p (some i)) = total r from rfl,
        div_self hp.ne'] at hh
      norm_num only [Nat.cast_ofNat] at hh
      linarith
  have hk := scalar_kl (h.push Option.isSome)
  rw [total_eq,total_eq] at hk
  have hl : 4*B₀ (total y) ≤ binEntropy (total r) + 3*kl r y := by
    linarith [kl_project h Option.isSome]
  unfold post
  linarith [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ht.2)]

end
end UnionClosed040111
