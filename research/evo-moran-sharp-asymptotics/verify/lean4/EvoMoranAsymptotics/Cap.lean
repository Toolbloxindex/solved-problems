module

public import EvoMoranAsymptotics.SharpScale

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

open Real
variable {R : ℝ}

def cap (r R : ℝ) : ℝ := arcosh R - arcosh (R / r)
def slopeAtZero (r : ℝ) : ℝ := sinh (arcosh r) / (2 * r)

lemma slopeAtZero_pos (hr : 1 < r) : 0 < slopeAtZero r :=
  div_pos (sinh_pos_iff.mpr (arcosh_pos hr)) (by linarith)

lemma cosh_tangent {x y : ℝ} (h : x ≤ y) : cosh y - cosh x ≤ sinh y * (y - x) := by
  rcases h.eq_or_lt with e|e
  · simp [e]
  obtain ⟨c,hc,d⟩ := exists_hasDerivAt_eq_slope cosh sinh e continuous_cosh.continuousOn
    (fun z _ => hasDerivAt_cosh z)
  exact (div_le_iff₀ (sub_pos.mpr e)).mp (d.ge.trans (sinh_le_sinh.mpr hc.2.le))

lemma log_A_tangent (hr : 1 < r) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    log (A r x) ≤ arcosh r - slopeAtZero r * x := by
  have hp := zero_lt_one.trans hr
  have s := sinh_pos_iff.mpr (arcosh_pos hr)
  obtain ⟨ha,hb⟩ := u_range hr hx
  have c := cosh_tangent ((arcosh_le_arcosh (zero_lt_one.trans ha) hp).mpr hb)
  rw [cosh_arcosh hr.le,cosh_arcosh ha.le] at c
  have eq : sinh (arcosh r) * (slopeAtZero r * x) = r - u r x := by
    unfold slopeAtZero u
    have d := sinh_sq (arcosh r)
    rw [cosh_arcosh hr.le] at d
    field_simp
    linarith only [congrArg (fun y : ℝ => y * x) d]
  rw [log_A]
  apply le_of_mul_le_mul_left _ s
  linarith only [c,eq]

lemma sinh_upper {x : ℝ} (hx : 0 < x) : sinh x < cosh x * x := by
  obtain ⟨c,hc,d⟩ := exists_hasDerivAt_eq_slope sinh cosh hx continuous_sinh.continuousOn
    (fun z _ => hasDerivAt_sinh z)
  rw [sinh_zero,sub_zero,sub_zero] at d
  exact (div_lt_iff₀ hx).mp (d.ge.trans_lt (cosh_strictMonoOn hc.1.le hx.le hc.2))

lemma cosh_quad {x : ℝ} (hx : 0 ≤ x) : x ^ 2 / 2 ≤ cosh x - 1 := by
  have h : 0 ≤ x / 2 := by positivity
  have p := pow_le_pow_left₀ h (self_le_sinh_iff.mpr h) 2
  have e := cosh_two_mul (x / 2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), cosh_sq] at e
  linarith

/-- The area removed under the tangent line is strictly less than the change
in the endpoint term of twice the suppression constant. -/
theorem cap_gap (hr : 1 < r) (hR : r < R) :
    0 < arcosh r - cap r R ∧
    (arcosh r - cap r R) ^ 2 < 4 * slopeAtZero r * (arcosh R - arcosh r) := by
  have hp := zero_lt_one.trans hr
  have ht := (one_lt_div hp).mpr hR
  let d := arcosh R - arcosh r
  let z := arcosh (R / r)
  have hd : 0 < d := sub_pos.mpr ((arcosh_lt_arcosh hp (hp.trans hR)).mpr hR)
  have hs := sinh_pos_iff.mpr hd
  have hb := sinh_pos_iff.mpr (arcosh_pos hr)
  have hq := slopeAtZero_pos hr
  have id : cosh z = cosh d + 2 * slopeAtZero r * sinh d := by
    have eq := cosh_add (arcosh r) d
    rw [show arcosh r + d = arcosh R by unfold d; ring,cosh_arcosh (hr.trans hR).le,
      cosh_arcosh hr.le] at eq
    unfold z slopeAtZero
    rw [cosh_arcosh ht.le]
    field_simp
    linarith only [eq]
  have lt : d < z := by
    apply (cosh_strictMonoOn.lt_iff_lt hd.le (arcosh_pos ht).le).mp
    rw [id]
    exact lt_add_of_pos_right _ (by positivity)
  have he : arcosh r - cap r R = z - d := by unfold cap z d; ring
  rw [he]
  refine ⟨sub_pos.mpr lt,?_⟩
  have e := cosh_add d (z - d)
  rw [add_sub_cancel, id] at e
  have low := mul_le_mul_of_nonneg_left (cosh_quad (sub_nonneg.mpr lt.le)) (cosh_pos d).le
  have hi := mul_lt_mul_of_pos_left (sinh_upper hd) hq
  have nn := mul_nonneg hs.le (sinh_nonneg_iff.mpr (sub_nonneg.mpr lt.le))
  change (z - d) ^ 2 < 4 * slopeAtZero r * d
  apply lt_of_mul_lt_mul_left _ (cosh_pos d).le
  linarith only [e,low,hi,nn]

end EvoMoranAsymptotics
