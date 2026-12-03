-- sprint: S70
-- model: gpt-6.2-astra
import OMAStatements.S_mo_487650
open OMA.S_mo_487650 Filter MeasureTheory
open scoped ENNReal Topology BigOperators
namespace Sparse

/-- Centered density zero gives finite windows with arbitrarily small linear counts. -/

theorem centered_count {A : Set ℝ}
    (hd : limsup (centeredCountingRatio A) atTop = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r ≥ r₀,
      (A ∩ Set.Icc (-r) r).Finite ∧ ((A ∩ Set.Icc (-r) r).ncard : ℝ) ≤ ε*r := by
  have he : ∀ᶠ r in atTop, centeredCountingRatio A r < ENNReal.ofReal (ε/2) :=
    eventually_lt_of_limsup_lt (by rw [hd]; exact ENNReal.ofReal_pos.mpr (by positivity))
  obtain ⟨r₀,hr₀⟩ := eventually_atTop.1 he
  refine ⟨r₀.val, r₀.property, ?_⟩
  intro r hr
  have rpos : 0 < r := lt_of_lt_of_le r₀.property hr
  have hh := hr₀ (⟨r,rpos⟩ : Set.Ioi (0 : ℝ)) hr
  change _ / ENNReal.ofReal (2*r) < ENNReal.ofReal (ε/2) at hh
  have hb := (ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr (by positivity : 0 < 2*r)))
    (Or.inl ENNReal.ofReal_ne_top)).mp hh
  rw [← ENNReal.ofReal_mul (by positivity), show ε / 2 * (2*r) = ε*r by ring] at hb
  have hfin : (A ∩ Set.Icc (-r) r).Finite :=
    Set.encard_lt_top_iff.mp (ENat.toENNReal_lt_top.mp (hb.trans ENNReal.ofReal_lt_top))
  refine ⟨hfin,?_⟩
  have hs := (ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hb).le
  rw [hfin.encard_eq_coe_toFinset_card, ENat.toENNReal_coe, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at hs
  rwa [Set.ncard_eq_toFinset_card _ hfin]

end Sparse
open Filter MeasureTheory
open scoped Topology BigOperators Interval
namespace Frequency
noncomputable def wave (b t : ℝ) : ℂ := Complex.exp (((b*t : ℝ) : ℂ)*Complex.I)
@[simp] lemma wave_add (b t h : ℝ) : wave b (t+h) = wave b t * wave b h := by
  simp [wave, mul_add, add_mul, Complex.exp_add]
@[simp] lemma norm_wave (b t : ℝ) : ‖wave b t‖ = 1 := by simp [wave, Complex.norm_exp]
@[simp] lemma wave_zero (b : ℝ) : wave b 0 = 1 := by simp [wave]
def Gap {ι : Type*} (b : ι → ℝ) (c : ι → ℂ) (L : ℝ) : Prop :=
  ∀ t : ℝ, |t| < L → HasSum (fun j => c j * wave (b j) t) 0

lemma diff {ι : Type*} {b : ι → ℝ} {c : ι → ℂ} {L : ℝ} (hg : Gap b c L) (z : ℂ) (h : ℝ) :
    Gap b (fun j => c j * (wave (b j) h - z)) (L-|h|) := by
  intro t ht
  have ht' : |t| < L := by linarith [abs_nonneg h]
  have hh : |t+h| < L := (abs_add_le ..).trans_lt (by linarith)
  have he := (hg _ hh).sub ((hg _ ht').mul_left z)
  simp only [mul_zero, sub_zero, wave_add] at he
  apply he.congr_fun
  intro j; ring

lemma wave_integral (b h : ℝ) :
    (∫ s in -h..h, wave b s) = (2 * h : ℝ) * (Real.sinc (h*b) : ℂ) := by
  by_cases hb : b = 0
  · subst b; simp [wave, sub_neg_eq_add, two_mul]
  have he := intervalIntegral.integral_comp_mul_right (a := -h) (b := h)
    (fun s : ℝ => Complex.exp ((s : ℂ)*Complex.I)) hb
  simp only [neg_mul, integral_exp_mul_I_eq_sinc] at he
  unfold wave
  simp_rw [mul_comm b _]
  rw [he, Complex.real_smul]
  push_cast
  field_simp [show (b : ℂ) ≠ 0 by exact_mod_cast hb]


lemma average {ι : Type*} [Countable ι] {b : ι → ℝ} {c : ι → ℂ} {L : ℝ}
    (hg : Gap b c L) (hc : Summable (fun j => ‖c j‖)) {h : ℝ} (hh : 0 < h) :
    Gap b (fun j => c j * (Real.sinc (h*b j) : ℂ)) (L-h) := by
  intro t ht
  let F (j : ι) (s : ℝ) := c j * wave (b j) (t+s)
  have he : HasSum (fun j => ∫ s in -h..h, F j s) (∫ _s in -h..h, (0 : ℂ)) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun j _ => ‖c j‖)
    · intro j; exact (show Continuous (F j) by dsimp [F,wave]; fun_prop).aestronglyMeasurable
    · intro j; filter_upwards with s hs; simp [F]
    · filter_upwards with s hs; exact hc
    · exact intervalIntegrable_const
    · filter_upwards with s hs
      rw [Set.uIoc_of_le (by linarith : -h ≤ h)] at hs
      have ha : |s| ≤ h := abs_le.mpr ⟨hs.1.le, hs.2⟩
      exact hg _ ((abs_add_le ..).trans_lt (by linarith))
  have hi (j : ι) : (∫ s in -h..h, F j s) =
      (2*h : ℝ) * (c j * (Real.sinc (h*b j) : ℂ) * wave (b j) t) := by
    simp_rw [F, wave_add, ← mul_assoc, intervalIntegral.integral_const_mul, wave_integral]
    ring
  simp only [hi, intervalIntegral.integral_zero] at he
  have hh' : ((2*h : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show 2*h ≠ 0 by positivity)
  simpa only [← mul_assoc, inv_mul_cancel₀ hh', one_mul, mul_zero] using he.mul_left (((2*h : ℝ) : ℂ)⁻¹)

end Frequency
namespace Frequency
open OMA.S_mo_487650
open scoped ContDiff
lemma wave_sub_left (b a t : ℝ) : wave (b-a) t = wave b t * wave (-a) t := by
  simp [wave, sub_eq_add_neg, add_mul, Complex.exp_add]

/-- Pair the distribution against translated and modulated bumps inside its gap. -/
theorem localize {A : Set ℝ} {a : A} {c : A → ℂ} {S : TemperedDistribution ℝ ℂ}
    {l u : ℝ} (hlu : l < u) (hS : HasExponentialSum c S) (hv : VanishesOn S (Set.Ioo l u)) :
    ∃ (L : ℝ) (d : A → ℂ), 0 < L ∧ Summable (fun j => ‖d j‖) ∧
      Gap (fun j : A => (j : ℝ) - a) d L ∧ (d a = 0 → c a = 0) := by
  let L := (u-l)/8
  let m := (u+l)/2
  have hL : 0 < L := by dsimp [L]; linarith
  let g : ContDiffBump m := ⟨L,2*L,hL,by linarith⟩
  let d (j : A) : ℂ := c j * ∫ x : ℝ, wave ((j : ℝ)-a) x * (g x : ℂ)
  have hg : Gap (fun j : A => (j : ℝ) - a) d L := by
    intro t ht
    let f (x : ℝ) : ℂ := wave (-a) x * (g (x-t) : ℂ)
    have hsup : tsupport f ⊆ Metric.closedBall (m+t) (2*L) := by
      apply closure_minimal _ Metric.isClosed_closedBall
      intro x hx
      have hnx : g (x-t) ≠ 0 := by
        intro he; exact hx (by simp [f,he])
      have hin : x - t ∈ Function.support g := hnx
      rw [g.support_eq, Metric.mem_ball, Real.dist_eq] at hin
      rw [Metric.mem_closedBall, Real.dist_eq]
      simpa only [show x - (m+t) = x-t-m by ring] using hin.le
    have hcompact : HasCompactSupport f := (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hsup
    have hsmooth : ContDiff ℝ ∞ f := by
      have hgsm : ContDiff ℝ ∞ (fun x : ℝ => g (x-t)) := g.contDiff.comp (contDiff_id.sub contDiff_const)
      dsimp [f,wave]
      have hcoe : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
      exact ((Complex.contDiff_exp (𝕜 := ℝ)).comp ((hcoe.comp (contDiff_const.mul contDiff_id)).mul contDiff_const)).mul (hcoe.comp hgsm)
    let ψ := hcompact.toSchwartzMap hsmooth
    have htest := hv ψ ⟨hcompact, fun x hx => by
      have hh := hsup hx
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hh
      obtain ⟨ht1,ht2⟩ := abs_lt.mp ht
      dsimp [m,L] at *
      exact ⟨by linarith, by linarith⟩⟩
    have hsum := hS ψ
    rw [htest] at hsum
    refine hsum.congr_fun ?_
    intro j
    let w := (j : ℝ) - a
    have hshift (x : ℝ) : wave w x = wave w (x-t) * wave w t := by
      simpa only [sub_add_cancel] using wave_add w (x-t) t
    have he (x : ℝ) : c j * Complex.exp (Complex.I * (j : ℂ) * x) * ψ x =
        (c j * wave w t) * (wave w (x-t) * (g (x-t) : ℂ)) := by
      have ha : Complex.exp (Complex.I * (j : ℂ) * x) = wave j x := by unfold wave; push_cast; ring_nf
      change _ * (wave (-a) x * (g (x-t) : ℂ)) = _
      rw [ha]
      calc
        _ = c j * (wave w x) * (g (x-t) : ℂ) := by rw [show wave w x = _ from wave_sub_left j a x]; ring
        _ = _ := by rw [hshift]; ring
    simp_rw [he]
    rw [integral_const_mul, integral_sub_right_eq_self (fun x : ℝ => wave w x * (g x : ℂ)) t]
    dsimp [d,w]; ring
  refine ⟨L,d,hL,?_,hg,?_⟩
  · have hh := (hg 0 (by simpa using hL)).summable.norm
    simpa using hh
  · intro he
    have hp : (∫ x : ℝ, (g x : ℂ)) ≠ 0 := by
      rw [integral_complex_ofReal]; exact_mod_cast (g.integral_pos (μ := volume)).ne'
    simpa [d, wave, hp] using he
end Frequency
namespace Frequency
open OMA.S_mo_487650
open scoped ENNReal
lemma wave_lower {r R : ℝ} (hR : 0 < R) (hr : |r| ≤ R) :
    2 / Real.pi * (|r| / R) ≤ ‖1 - wave r R⁻¹‖ := by
  have hh : |r * R⁻¹| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_inv, abs_of_pos hR, ← div_eq_mul_inv]
    linarith [(div_le_one hR).mpr hr, Real.pi_gt_three]
  have hs := Real.mul_abs_le_abs_sin hh
  have hi := Complex.abs_im_le_norm (1 - wave r R⁻¹)
  have he : (1 - wave r R⁻¹).im = -Real.sin (r*R⁻¹) := by
    simp only [wave, Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, zero_sub]
  rw [he, abs_neg] at hi
  simpa only [abs_mul, abs_inv, abs_of_pos hR, div_eq_mul_inv] using hs.trans hi

/-- Removing the largest distance successively bounds the product by an exponential series term. -/
lemma prod_of_rank {ι : Type*} (w : ι → ℝ) (P : ι → ℝ) (X : ℝ) (hX : 0 ≤ X)
    (s : Finset ι) (hP : ∀ i ∈ s, 0 ≤ P i)
    (hstep : ∀ (T : Finset ι), T ⊆ s → ∀ i ∈ T, (∀ j ∈ T, w j ≤ w i) →
        P i * T.card ≤ X) :
    (∏ i ∈ s, P i) ≤ Real.exp X := by
  classical
  suffices hh : ∀ (T : Finset ι), T ⊆ s → (∏ i ∈ T, P i) ≤ X^T.card / T.card.factorial from
    (hh s (by rfl)).trans (Real.pow_div_factorial_le_exp X hX _)
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro hTs
    rcases T.eq_empty_or_nonempty with h|h
    · simp [h]
    obtain ⟨i,hi,hm⟩ := T.exists_max_image w h
    let T' := T.erase i
    have ih' := ih T' (Finset.erase_ssubset hi) ((Finset.erase_subset _ _).trans hTs)
    have hcard : T.card = T'.card + 1 := (Finset.card_erase_add_one hi).symm
    have hmul := hstep T hTs i hi hm
    rw [hcard, Nat.cast_add, Nat.cast_one] at hmul
    have hPi := (le_div_iff₀ (by positivity : 0 < (T'.card : ℝ)+1)).mpr hmul
    rw [← Finset.mul_prod_erase T P hi, hcard, pow_succ, Nat.factorial_succ]
    have hb := mul_le_mul hPi ih' (Finset.prod_nonneg (fun j hj => hP j (hTs (Finset.mem_of_mem_erase hj))))
      (div_nonneg hX (by positivity))
    refine hb.trans_eq ?_
    push_cast
    rw [div_mul_div_comm]
    congr 1; ring

lemma count_shifted {A : Set ℝ} (a : A)
    (hd : limsup (centeredCountingRatio A) atTop = 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ r ≥ B,
      (A ∩ Set.Icc (a.val-r) (a.val+r)).Finite ∧
      ∀ (T : Finset A), (∀ j ∈ T, |j.val-a.val| ≤ r) → (T.card : ℝ) ≤ ε*r := by
  obtain ⟨r₀,hr₀,hc⟩ := Sparse.centered_count hd (ε/2) (by positivity)
  refine ⟨max r₀ |a.val|, lt_of_lt_of_le hr₀ (le_max_left ..), ?_⟩
  intro r hr
  have hr₀' := (le_max_left r₀ |a.val|).trans hr
  have har := (le_max_right r₀ |a.val|).trans hr
  have hrad : r₀ ≤ 2*r := by linarith
  obtain ⟨hf,hh⟩ := hc _ hrad
  have hin : A ∩ Set.Icc (a.val-r) (a.val+r) ⊆ A ∩ Set.Icc (-(2*r)) (2*r) := by
    rintro x ⟨hx,hxl,hxu⟩
    exact ⟨hx,by linarith [(abs_le.mp har).1], by linarith [(abs_le.mp har).2]⟩
  refine ⟨hf.subset hin,?_⟩
  intro T hT
  have hcard : T.card ≤ hf.toFinset.card := by
    apply Finset.card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    intro x hx
    apply hf.mem_toFinset.mpr
    have h := abs_le.mp (hT x hx)
    apply hin; exact ⟨x.property,by linarith [h.1],by linarith [h.2]⟩
  rw [Set.ncard_eq_toFinset_card _ hf] at hh
  exact (Nat.cast_le.mpr hcard).trans (hh.trans (by linarith))
end Frequency
namespace Frequency

lemma avg_many {ι : Type*} [Countable ι] {b : ι → ℝ} {c : ι → ℂ} {L h : ℝ} (hh : 0 < h)
    (hg : Gap b c L) (hc : Summable (fun j => ‖c j‖)) (n : ℕ) :
    Gap b (fun j => c j * (Real.sinc (h*b j) : ℂ)^n) (L-n*h) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    have hsum : Summable (fun j => ‖c j * (Real.sinc (h*b j) : ℂ)^n‖) := by
      apply hc.of_nonneg_of_le (fun _ => norm_nonneg _)
      intro j
      rw [norm_mul, norm_pow, Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one _))
    simpa only [Nat.cast_succ, add_mul, one_mul, sub_add_eq_sub_sub, pow_succ, mul_assoc]
      using average ih hsum hh

lemma diff_many {ι : Type*} {b : ι → ℝ} {c : ι → ℂ} {L h : ℝ}
    (hg : Gap b c L) (T : Finset ι) :
    Gap b (fun j => c j * ∏ k ∈ T, (wave (b j) h - wave (b k) h)) (L-T.card*|h|) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa
  | @insert k T hk ih =>
    have hh := diff ih (wave (b k) h) h
    simpa only [Finset.prod_insert hk, Finset.card_insert_of_notMem hk, Nat.cast_add, Nat.cast_one,
      add_mul,mul_add,one_mul,mul_one,sub_add_eq_sub_sub,mul_assoc,mul_left_comm,mul_comm] using hh

/-- Average repeatedly to damp distant frequencies, then annihilate the finite inner window by differences. -/
lemma estimate {ι : Type*} [Countable ι] {b : ι → ℝ} {c : ι → ℂ} {L : ℝ}
    (hg : Gap b c L) (hc : Summable (fun j => ‖c j‖)) (a : ι) (ha : b a = 0)
    {R : ℝ} (hR : 0 < R) (n : ℕ) (T : Finset ι)
    (hcover : ∀ j, j ≠ a → j ∉ T → R < |b j|)
    (hwidth : n*(2/R) + T.card*(1/R) < L)
    (hne : ∀ k ∈ T, 1 - wave (b k) R⁻¹ ≠ 0) :
    ‖c a‖ ≤ (∑' j, ‖c j‖) * ((1/2 : ℝ)^n * ∏ k ∈ T, (2 / ‖1-wave (b k) R⁻¹‖)) := by
  classical
  let D := ∏ k ∈ T, (1-wave (b k) R⁻¹)
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr hne
  let p (j : ι) : ℂ := (Real.sinc ((2/R)*b j) : ℂ)^n *
      (∏ k ∈ T, (wave (b j) R⁻¹ - wave (b k) R⁻¹)) / D
  let B := (1/2 : ℝ)^n * ∏ k ∈ T, (2 / ‖1-wave (b k) R⁻¹‖)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hv := diff_many (h := R⁻¹) (avg_many (h := 2/R) (by positivity) hg hc n) T
  rw [one_div] at hwidth
  have H := hv 0 (by rw [abs_zero, abs_of_pos (inv_pos.mpr hR)]; linarith only [hwidth])
  have hz : HasSum (fun j => c j * p j) 0 := by
    have H' := H.mul_right D⁻¹
    simp only [wave_zero, mul_one, zero_mul] at H'
    simpa [p, div_eq_mul_inv, mul_assoc] using H'
  have hpa : p a = 1 := by
    have w0 : wave 0 R⁻¹ = 1 := by simp [wave]
    simpa only [p,ha,mul_zero,Real.sinc_zero,Complex.ofReal_one,one_pow,w0,one_mul] using div_self hD
  have hu (j : ι) (hja : j ≠ a) : ‖p j‖ ≤ B := by
    by_cases hj : j ∈ T
    · have hp : (∏ k ∈ T, (wave (b j) R⁻¹ - wave (b k) R⁻¹)) = 0 :=
        Finset.prod_eq_zero hj (by simp)
      simpa [p,hp] using hB
    have hw := hcover j hja hj
    have harg : 2 ≤ |(2/R)*b j| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2/R)]
      calc
        2 = (2/R)*R := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hw.le (by positivity)
    have hpos : (2/R)*b j ≠ 0 := by intro he; simp [he] at harg; linarith
    have hsn : |Real.sinc ((2/R)*b j)| ≤ 1/2 := by
      rw [Real.sinc_of_ne_zero hpos, abs_div]
      exact (div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith [Real.abs_sin_le_one ((2/R)*b j)])
    dsimp [p,B,D]
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_prod, norm_prod,
      mul_div_assoc, ← Finset.prod_div_distrib]
    apply mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hsn _) _ (by positivity) (by positivity)
    apply Finset.prod_le_prod (fun _ _ => by positivity)
    intro k hk
    apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    exact (norm_sub_le ..).trans (by simp only [norm_wave]; norm_num)
  have hsum := hz.summable.tsum_eq_add_tsum_ite a
  rw [hz.tsum_eq, hpa, mul_one] at hsum
  have he : c a = -∑' j, (if j = a then 0 else c j * p j) := by
    rw [eq_neg_iff_add_eq_zero]; simpa [eq_comm] using hsum.symm
  have hp (j : ι) : ‖(if j = a then 0 else c j * p j)‖ ≤ ‖c j‖*B := by
    split_ifs with h
    · simp [mul_nonneg (norm_nonneg _) hB]
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hu j h) (norm_nonneg _)
  have ht := norm_tsum_le_tsum_norm ((hc.mul_right B).of_nonneg_of_le (fun _ => norm_nonneg _) hp)
  calc
    ‖c a‖ = ‖∑' j, (if j = a then 0 else c j * p j)‖ := by rw [he,norm_neg]
    _ ≤ _ := ht
    _ ≤ ∑' j, ‖c j‖*B := Summable.tsum_le_tsum hp ((hc.mul_right B).of_nonneg_of_le (fun _ => norm_nonneg _) hp) (hc.mul_right B)
    _ = _ := tsum_mul_right
end Frequency
namespace Frequency
open OMA.S_mo_487650
lemma window {A : Set ℝ} (a : A) (r : ℝ)
    (hf : (A ∩ Set.Icc (a.val-r) (a.val+r)).Finite) :
    ∃ T : Finset A, ∀ j, j ∈ T ↔ j ≠ a ∧ |j.val-a.val| ≤ r := by
  classical
  let U := (hf.preimage (f := Subtype.val) (Subtype.val_injective.injOn (s := _)) : (Subtype.val ⁻¹' (A ∩ Set.Icc (a.val-r) (a.val+r)) : Set A).Finite).toFinset
  refine ⟨U.erase a,?_⟩
  intro j
  simp only [U,Finset.mem_erase, Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_inter_iff,
    Set.mem_Icc, j.property, true_and, abs_le]
  constructor <;> rintro ⟨ha,h₁,h₂⟩ <;> exact ⟨ha,by linarith,by linarith⟩

lemma factor_bound {v R : ℝ} (hR : 0 < R) (hv : v ≠ 0) (hr : |v| ≤ R) :
    1-wave v R⁻¹ ≠ 0 ∧ 2 / ‖1-wave v R⁻¹‖ ≤ (Real.pi / |v|)*R := by
  have he := wave_lower hR hr
  have hp := abs_pos.mpr hv
  have hn : 0 < ‖1-wave v R⁻¹‖ := lt_of_lt_of_le (by positivity) he
  refine ⟨norm_pos_iff.mp hn, (div_le_iff₀ hn).mpr ?_⟩
  calc
    2 = Real.pi / |v| * R * (2/Real.pi * (|v| / R)) := by field_simp [Real.pi_ne_zero,hp.ne',hR.ne']
    _ ≤ _ := by gcongr

/-- The normalized price of annihilating the inner window grows subexponentially. -/
lemma bounds {A : Set ℝ} (a : A)
    (hd : limsup (centeredCountingRatio A) atTop = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (B C : ℝ) (m : ℕ), 0 < B ∧ 0 ≤ C ∧ ∀ R ≥ B,
      ∃ T : Finset A, (∀ j, j ∈ T ↔ j ≠ a ∧ |j.val-a.val| ≤ R) ∧
        (T.card : ℝ) ≤ ε*R ∧
        (∏ k ∈ T, (2 / ‖1-wave (k.val-a.val) R⁻¹‖)) ≤ Real.exp (Real.pi * R * ε) * (C * R^m) := by
  classical
  let w (j : A) := j.val-a.val
  obtain ⟨B,hB,hcount⟩ := count_shifted a hd ε hε
  obtain ⟨K,hK⟩ := window a B (hcount B le_rfl).1
  let C := ∏ k ∈ K, Real.pi / |w k|
  refine ⟨B,C,K.card,hB,by dsimp [C]; positivity,?_⟩
  intro R hBR
  have hR : 0 < R := hB.trans_le hBR
  obtain ⟨T,hT⟩ := window a R (hcount R hBR).1
  have hKR : K ⊆ T := fun j hj => (hT j).mpr ⟨((hK j).mp hj).1, ((hK j).mp hj).2.trans hBR⟩
  let P (j : A) := 2 / ‖1-wave (w j) R⁻¹‖
  have hP (j : A) : 0 ≤ P j := by dsimp [P]; positivity
  have hfactor (j : A) (hj : j ∈ T) : P j ≤ (Real.pi / |w j|) * R :=
    (factor_bound hR (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr ((hT j).mp hj).1)) ((hT j).mp hj).2).2
  have hlo : (∏ k ∈ K, P k) ≤ C*R^K.card := by
    calc
      _ ≤ ∏ k ∈ K, ((Real.pi / |w k|) * R) := Finset.prod_le_prod (fun j _ => hP j)
        (fun j hj => hfactor j (hKR hj))
      _ = _ := by rw [Finset.prod_mul_distrib]; simp [C]
  have hhi : (∏ k ∈ T \ K, P k) ≤ Real.exp (Real.pi * R * ε) := by
    apply prod_of_rank (fun j => |w j|) P _ (by positivity) _ (fun j _ => hP j)
    intro U hU i hi hm
    have hi' := Finset.mem_sdiff.mp (hU hi)
    have hlarge : B ≤ |w i| := by
      by_contra! h
      exact hi'.2 ((hK i).mpr ⟨((hT i).mp hi'.1).1, h.le⟩)
    have hcnt := (hcount _ hlarge).2 U hm
    have dpos : 0 < |w i| := hB.trans_le hlarge
    calc
      _ ≤ (Real.pi / |w i| * R) * (ε * |w i|) := mul_le_mul (hfactor i hi'.1) hcnt
          (by positivity) (by positivity)
      _ = _ := by field_simp [dpos.ne']
  refine ⟨T,hT,(hcount _ hBR).2 T (fun j hj => ((hT _).mp hj).2),?_⟩
  change (∏ k ∈ T, P k) ≤ _
  rw [← Finset.prod_sdiff hKR]
  exact mul_le_mul hhi hlo (Finset.prod_nonneg (fun j _ => hP j)) (Real.exp_pos _).le
end Frequency
namespace Frequency
open OMA.S_mo_487650
/-- The powers of the sinc multiplier dominate the cost of the finite differences. -/
lemma sparse_gap {A : Set ℝ} [Countable A] (a : A)
    (hd : limsup (centeredCountingRatio A) atTop = 0)
    {L : ℝ} (hL : 0 < L) {c : A → ℂ}
    (hc : Summable (fun j => ‖c j‖)) (hg : Gap (fun j : A => j.val-a.val) c L) : c a = 0 := by
  let K := 8/L
  have hK : 0 < K := by dsimp [K]; positivity
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let ε := min (L/4) (Real.log 2 / (2 * Real.pi * K))
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have heL : ε ≤ L/4 := min_le_left .. 
  have heK : ε * (2 * Real.pi * K) ≤ Real.log 2 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  let ρ := Real.exp (Real.pi*K*ε)/2
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρ1 : ρ < 1 := by
    apply (div_lt_one (by norm_num : (0 : ℝ) < 2)).mpr
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_lt_exp.mpr (by nlinarith only [heK,hlog])
  obtain ⟨B,C,m,hB,hC,hbound⟩ := bounds a hd hε
  let S := ∑' j, ‖c j‖
  have hS : 0 ≤ S := tsum_nonneg fun _ => norm_nonneg _
  have hlim : Tendsto (fun n : ℕ => (S*C*K^m) * ((n:ℝ)^m * ρ^n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_const_mul_const_pow_of_lt_one m hρ hρ1).const_mul (S*C*K^m)
  have hfinal : ‖c a‖ ≤ 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    have hev : ∀ᶠ n : ℕ in atTop, B ≤ K*n := ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hK).eventually (eventually_ge_atTop B)
    filter_upwards [hev] with n hr
    have hR : 0 < K*n := hB.trans_le hr
    have hn : (n : ℝ) ≠ 0 := by intro h; rw [h,mul_zero] at hR; exact lt_irrefl _ hR
    obtain ⟨T,hm,ht,hp⟩ := hbound _ hr
    have hwidth : (n:ℝ)*(2/(K*n)) + T.card*(1/(K*n)) < L := by
      have h1 : (n:ℝ)*(2/(K*n)) = L/4 := by dsimp [K]; field_simp; ring
      rw [h1]
      have h2 := mul_le_mul_of_nonneg_right ht (show 0 ≤ 1/(K*n) by positivity)
      have h3 : ε*(K*n)*(1/(K*n)) = ε := by field_simp
      rw [h3] at h2
      linarith
    have hh := estimate hg hc a (sub_self _) hR n T
      (fun j hj hjT => lt_of_not_ge (fun h => hjT ((hm j).mpr ⟨hj,h⟩))) hwidth
      (fun k hk => (factor_bound hR (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr ((hm k).mp hk).1)) ((hm k).mp hk).2).1)
    calc
      ‖c a‖ ≤ _ := hh
      _ ≤ S * ((1/2 : ℝ)^n * (Real.exp (Real.pi * (K*n) * ε) * (C * (K*n)^m))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (by positivity)) hS
      _ = _ := by
        rw [show Real.pi*(K*n)*ε = n*(Real.pi*K*ε) by ring, Real.exp_nat_mul, mul_pow]
        dsimp [ρ]; simp only [div_eq_mul_inv, mul_pow, one_mul]; ring
  exact norm_le_zero_iff.mp hfinal
end Frequency

open OMA.S_mo_487650
theorem OMA.solution : type_of% @OMA.S_mo_487650.main := by
  intro A hdiscrete hd c _ hex a
  obtain ⟨S,hs,l,u,hlu,hv⟩ := hex
  obtain ⟨L,d,hL,hc,hg,ha⟩ := Frequency.localize (a := a) hlu hs hv
  letI : DiscreteTopology A := hdiscrete
  letI : Countable A := countable_of_Lindelof_of_discrete
  exact ha (Frequency.sparse_gap a hd hL hc hg)
