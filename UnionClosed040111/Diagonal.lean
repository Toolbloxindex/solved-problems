module

public import UnionClosed040111.Loss
public import UnionClosed040111.EntropyBounds

@[expose] public section

namespace UnionClosed040111
open Real Cert
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000

def perMass (x : ℝ) := binEntropy x / x
def logRatio (x : ℝ) :=
  ((1+x)*log (1+x) - negMulLog (1-x))/(1+x)

lemma perMass_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1) :
    perMass y ≤ perMass x := by
  have hp := hx.trans_le hxy
  have h := strictConcave_binEntropy.concaveOn.2 (show y ∈ Set.Icc (0:ℝ) 1 from ⟨hp.le,hy⟩)
    (show (0:ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
    (show 0 ≤ x/y by positivity) (sub_nonneg.mpr ((div_le_one hp).mpr hxy)) (by ring)
  simp only [smul_eq_mul,binEntropy_zero,mul_zero,add_zero,div_mul_cancel₀ _ hp.ne'] at h
  rw [perMass,perMass,div_le_div_iff₀ hp hx]
  rw [div_mul_eq_mul_div,div_le_iff₀ hp,mul_comm x] at h
  exact h

lemma logRatio_deriv {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt logRatio (-2*log (1-x)/(1+x)^2) x := by
  have hp : 0 < 1+x := by linarith [hx.1]
  have hm := sub_pos.mpr hx.2
  have h1 := (hasDerivAt_id' x).const_add (1:ℝ)
  have h2 := (hasDerivAt_id' x).const_sub (1:ℝ)
  have h := (((hasDerivAt_mul_log hp.ne').comp x h1).sub
    ((hasDerivAt_negMulLog hm.ne').comp x h2)).div h1 hp.ne'
  unfold logRatio
  convert! h using 1
  simp [Function.comp_def, negMulLog]
  field_simp
  ring

lemma logRatio_mono : MonotoneOn logRatio (Set.Icc (0:ℝ) 1) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => -2*log (1-x)/(1+x)^2)
    (convex_Icc 0 1)
  · intro x hx
    apply ContinuousAt.continuousWithinAt
    have hp : 1 + x ≠ 0 := by linarith [hx.1]
    unfold logRatio
    fun_prop (disch := assumption)
  · rw [interior_Icc]
    exact fun _ hx => (logRatio_deriv hx).hasDerivWithinAt
  · rw [interior_Icc]
    intro x hx
    exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (by norm_num)
      (log_nonpos (sub_nonneg.mpr hx.2.le) (sub_le_self _ hx.1.le))) (sq_nonneg _)

lemma diag_logRatio {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    diagLoss x = (1-x^2)*logRatio x := by
  have hp : 0 < 1+x := by linarith [hx.1]
  rw [diag_formula hx,logRatio,negMulLog]
  field_simp
  ring

lemma floor_h {k n : ℕ} (hk : k ≤ n) (hn : 0 < n) :
    (entropyFloor k n:ℝ) ≤ S*((n:ℝ)*binEntropy (k/(n:ℝ))) := by
  unfold entropyFloor
  rcases le_total (k*lnHi k + (n-k)*lnHi (n-k)) (n*lnLo n) with h|h
  · rw [Nat.cast_sub h,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
    linarith [(h_enclosure k n hn hk).1]
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero]
    exact mul_nonneg scale_pos.le (mul_nonneg (Nat.cast_nonneg _)
      (binEntropy_nonneg (by positivity) ((div_le_one (by positivity)).mpr
        (by exact_mod_cast hk))))

lemma logRatio_count {k : ℕ} (hk : k ≤ 200) :
    (200+(k:ℝ))*logRatio (k/200) =
      massLog (200+k) + massLog (200-k) - 400*log 200 := by
  have h1 := neg_mass_ratio (200+k) 200 (by decide)
  have h2 := neg_mass_ratio (200-k) 200 (by decide)
  rw [Nat.cast_sub hk] at h2
  push_cast at h1 h2
  rw [show (200+(k:ℝ))/200 = 1+k/200 by ring,log_inv] at h1
  rw [show (200-(k:ℝ))/200 = 1-k/200 by ring,log_inv] at h2
  have hp : 0 < 1+(k:ℝ)/200 := by positivity
  rw [logRatio,negMulLog, show 200+(k:ℝ) = 200*(1+k/200) by ring,mul_assoc,
    mul_div_cancel₀ _ hp.ne']
  linarith

lemma low_interval_sound (k : ℕ) (hl : 21 ≤ k) (hr : k ≤ 200) :
    logRatio (k/200) ≤ (((k:ℝ)-1)/200 * (21/25 + perMass (k/200)/12))^2 := by
  have hc := low_intervals (k-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hc
  simp only [lowInterval,Nat.ble_eq] at hc
  have hk : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  let a := (k-1)*(252*k*S + 25*entropyFloor k 200)
  let d := 200*300*k*S
  let p := (200+k)*lnHi (200+k) + (200-k)*lnHi (200-k)
  have hh : (p:ℝ)*(d:ℝ)^2 ≤ 400*lnLo 200*(d:ℝ)^2 +
      (S:ℝ)*(200+k)*(a:ℝ)^2 := by exact_mod_cast hc
  have hd : (0:ℝ) < d := by
    have := scale_pos
    unfold d
    push_cast
    positivity
  have hs : (S:ℝ)*(200+k)*logRatio (k/200) ≤ (p:ℝ) - 400*lnLo 200 := by
    have he := logRatio_count hr
    have h1 := (mass_bounds (200+k)).2
    have h2 := (mass_bounds (200-k)).2
    have h3 := (log_enclosure 200 (by decide)).1
    push_cast at h3
    unfold p
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
    linarith [congrArg (fun q : ℝ => (S:ℝ)*q) he]
  have ha : logRatio (k/200) ≤ ((a:ℝ)/d)^2 := by
    rw [div_pow,le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ (mul_pos scale_pos (show (0:ℝ) < 200+k by positivity))
    linarith [mul_le_mul_of_nonneg_right hs (sq_nonneg (d:ℝ))]
  refine ha.trans (pow_le_pow_left₀ (by positivity) ?_ _)
  have he := floor_h hr (by decide)
  have hS := scale_pos
  unfold a d perMass
  rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k)]
  push_cast at he ⊢
  field_simp
  have hl' : (21:ℝ) ≤ k := by exact_mod_cast hl
  linarith [mul_le_mul_of_nonneg_left he (show 0 ≤ (k:ℝ)-1 by linarith)]

lemma small_diag {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hs : x ≤ 1/10) :
    √(diagLoss x) ≤ 21/25*bonusShape x + binEntropy x/12 := by
  have hd : √(diagLoss x) ≤ x := (sqrt_le_iff).mpr ⟨hx.1,(diag_range hx).2⟩
  rcases hx.1.eq_or_lt with he|hp
  · rw [← he] at hd ⊢
    simpa [bonusShape] using hd
  have hl : (99:ℝ)/100 ≤ √(1-x^2) := by
    apply (le_sqrt (by norm_num) (by nlinarith)).mpr
    nlinarith
  have hc := low_constants
  simp only [lowConstants,Bool.and_eq_true,Nat.blt_eq] at hc
  have h10 : 1 ≤ 21/25*(99:ℝ)/100 + log 10/12 := by
    have he : 25*100*12*(S:ℝ) < 21*99*12*S + 25*100*lnLo 10 := by exact_mod_cast hc.2
    apply le_of_mul_le_mul_left _ scale_pos
    have hh := (log_enclosure 10 (by decide)).1
    push_cast at hh
    linarith
  have hlog : log 10 ≤ log x⁻¹ := log_le_log (by norm_num)
    ((le_inv_comm₀ (by norm_num) hp).mpr (by simpa [one_div] using hs))
  have hb : x*log 10 ≤ binEntropy x := by
    rw [binEntropy_log_inv,log_inv (1-x)]
    linarith [mul_le_mul_of_nonneg_left hlog hp.le,
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx.2)
        (log_nonpos (sub_nonneg.mpr hx.2) (sub_le_self _ hp.le))]
  unfold bonusShape
  linarith [mul_le_mul_of_nonneg_left hl hp.le, mul_le_mul_of_nonneg_left h10 hp.le]

theorem diag_estimate {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    √(diagLoss x) ≤ 21/25*bonusShape x + binEntropy x/12 := by
  rcases le_or_gt x (1/10) with h|h
  · exact small_diag hx h
  let k := ⌈200*x⌉₊
  have hxk : 200*x ≤ k := Nat.le_ceil _
  have hxk' : (k:ℝ) < 200*x+1 := Nat.ceil_lt_add_one (by linarith)
  have hk : 21 ≤ k := by
    by_contra! h'
    have hh : (k:ℝ) ≤ 20 := by exact_mod_cast (show k ≤ 20 by omega)
    linarith
  have hr : k ≤ 200 := Nat.ceil_le.mpr (by push_cast; linarith [hx.2])
  have hy : (k:ℝ)/200 ≤ 1 := by
    have : (k:ℝ) ≤ 200 := by exact_mod_cast hr
    linarith
  have hxy : x ≤ (k:ℝ)/200 := by linarith
  have hy0 := hx.1.trans hxy
  have hpa : 0 ≤ perMass (k/200) := div_nonneg (binEntropy_nonneg hy0 hy) (by positivity)
  have h1 := (logRatio_mono hx ⟨hy0,hy⟩ hxy).trans (low_interval_sound k hk hr)
  have h2 : logRatio x ≤ (x*(21/25+perMass x/12))^2 := by
    have hl : 0 ≤ ((k:ℝ)-1)/200 := by
      have : (21:ℝ) ≤ k := by exact_mod_cast hk
      linarith
    refine h1.trans (pow_le_pow_left₀ (mul_nonneg hl (by positivity)) ?_ 2)
    exact mul_le_mul (by linarith) (by linarith [perMass_anti (by linarith) hxy hy])
      (by positivity) hx.1
  have hx' : 0 < x := by linarith
  have h3 : x*(21/25+perMass x/12) = 21/25*x+binEntropy x/12 := by
    unfold perMass
    field_simp
  rw [h3] at h2
  have hn : 0 ≤ 1-x^2 := by nlinarith [hx.2]
  have hb := binEntropy_nonneg hx.1 hx.2
  rw [diag_logRatio hx,sqrt_mul hn]
  have hs : √(logRatio x) ≤ 21/25*x+binEntropy x/12 := (sqrt_le_iff).mpr ⟨by positivity,h2⟩
  have hu : √(1-x^2) ≤ 1 := (sqrt_le_iff).mpr ⟨zero_le_one,by nlinarith⟩
  unfold bonusShape
  linarith [mul_le_mul_of_nonneg_left hs (sqrt_nonneg (1-x^2)),
    mul_le_mul_of_nonneg_right hu hb]

end
end UnionClosed040111
