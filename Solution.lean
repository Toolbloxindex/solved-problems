module

public import Mathlib

/-!
# No bounded Hilbert transform extension below exponent one

For exponents p and q strictly between zero and one there is no complex-linear map from Lp to Lq with a uniform norm bound that agrees almost everywhere with the Hilbert transform on the input intersection with L².

Mathematical source: https://mathoverflow.net/questions/262378
-/

@[expose] public section

namespace OMA.S_mo_262378

open MeasureTheory
open scoped ENNReal NNReal FourierTransform

/-- The output `v` of the sign Fourier multiplier on the `L²` input `u`. -/
def IsHilbertTransform (u v : Lp ℂ 2 (volume : Measure ℝ)) : Prop :=
  ∀ᵐ ξ ∂(volume : Measure ℝ), (𝓕 v) ξ = (Real.sign ξ : ℂ) * (𝓕 u) ξ

/-- The proposition from the audited LeftToSolve statement. -/
abbrev claim : Prop :=
    ∃ p q : ℝ≥0∞, 0 < p ∧ p < 1 ∧ 0 < q ∧ q < 1 ∧
      ∃ (T : Lp ℂ p (volume : Measure ℝ) →ₗ[ℂ] Lp ℂ q volume) (C : ℝ≥0),
        (∀ u : Lp ℂ p volume,
          eLpNorm (T u : ℝ → ℂ) q volume ≤ (C : ℝ≥0∞) * eLpNorm (u : ℝ → ℂ) p volume) ∧
        (∀ (u : Lp ℂ 2 volume) (hu : MemLp (u : ℝ → ℂ) p volume),
          ∃ v : Lp ℂ 2 volume,
            IsHilbertTransform u v ∧ (T (hu.toLp (u : ℝ → ℂ)) : ℝ → ℂ) =ᵐ[volume] (v : ℝ → ℂ))

end OMA.S_mo_262378

-- sprint: S118
-- model: gpt-6.2-sol
-- The integrability and jump arguments build on the earlier factory attempt.

open MeasureTheory Set
open scoped ENNReal NNReal FourierTransform SchwartzMap ContDiff
open OMA.S_mo_262378

private theorem mo262378_integrable {q : ℝ≥0∞} (hq : 0 < q) (hq1 : q < 1)
    {f : ℝ → ℂ} (h : MemLp f q) (h₂ : MemLp f 2) : Integrable f := by
  have hqt : q ≠ ⊤ := ne_of_lt (hq1.trans ENNReal.one_lt_top)
  have ha := memLp_one_iff_integrable.mp (h.norm_rpow hq.ne' hqt)
  have hb := memLp_one_iff_integrable.mp (h₂.norm_rpow (by norm_num) (by norm_num))
  apply (ha.add hb).mono' h.aestronglyMeasurable
  filter_upwards with x
  have hqreal : q.toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hq1.le
  change ‖f x‖ ≤ ‖f x‖ ^ q.toReal + ‖f x‖ ^ (2 : ℝ≥0∞).toReal
  have htwo : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [htwo, ← Nat.cast_ofNat (R := ℝ) (n := 2), Real.rpow_natCast]
  rcases le_or_gt ‖f x‖ 1 with hx | hx
  · by_cases hz : f x = 0
    · simp only [hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
      exact Real.rpow_nonneg (by norm_num) _
    have hh := Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr hz) hx hqreal
    rw [Real.rpow_one] at hh
    nlinarith
  · have hh : 0 ≤ ‖f x‖ ^ q.toReal := Real.rpow_nonneg (norm_nonneg _) _
    nlinarith [mul_nonneg (norm_nonneg (f x)) (sub_nonneg.mpr hx.le)]

private theorem mo262378_fourier_continuous {f : ℝ → ℂ} (hf : Integrable f) :
    Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    continuous_inner hf

private theorem mo262378_fourier_agree (f : Lp ℂ 2 (volume : Measure ℝ))
    (hf : Integrable (f : ℝ → ℂ)) :
    ((𝓕 f : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume] 𝓕 (f : ℝ → ℂ) := by
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp (𝓕 f)).locallyIntegrable (by norm_num))
    (mo262378_fourier_continuous hf).locallyIntegrable
  intro g hg hgc
  let G : 𝓢(ℝ, ℂ) := (hgc.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hg)
  have he := congrArg (fun D : 𝓢'(ℝ, ℂ) => D G) (Lp.fourier_toTemperedDistribution_eq f)
  rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply] at he
  have swapIntegral := VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (ContinuousLinearMap.mul ℂ ℂ) (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner hf (G.integrable (μ := volume))
  have hs : (∫ x, (𝓕 (f : ℝ → ℂ)) x * G x) =
      ∫ x, f x * (𝓕 G) x := by
    simpa only [SchwartzMap.fourier_coe, Real.fourier_eq, VectorFourier.fourierIntegral,
      ContinuousLinearMap.mul_apply', innerSL_apply_apply, innerₗ_apply_apply,
      LinearMap.flip_apply, real_inner_comm] using swapIntegral
  simp only [smul_eq_mul] at he
  simp only [Complex.real_smul]
  change (∫ x, G x * (𝓕 f : Lp ℂ 2 volume) x) = ∫ x, G x * (𝓕 (f : ℝ → ℂ)) x
  exact he.symm.trans (by simpa only [mul_comm] using hs.symm)

private theorem mo262378_jump {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ᵐ x ∂(volume : Measure ℝ), g x = (Real.sign x : ℂ) * f x) :
    f 0 = 0 := by
  have agree (a b : ℝ → ℂ) (ha : Continuous a) (hb : Continuous b)
      (s : Set ℝ) (hs : IsOpen s)
      (hab : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ s → a x = b x) :
      closure s ⊆ {x | a x = b x} := by
    apply closure_minimal _ (isClosed_eq ha hb)
    intro x hx
    by_contra hn
    have hopen : IsOpen (s ∩ {y | a y ≠ b y}) := hs.inter (isClosed_eq ha hb).isOpen_compl
    have hx' : x ∈ s ∩ {y | a y ≠ b y} := ⟨hx, hn⟩
    have hpos := hopen.measure_pos (μ := (volume : Measure ℝ)) ⟨x, hx'⟩
    have hnull : (volume : Measure ℝ) (s ∩ {y | a y ≠ b y}) = 0 := by
      apply measure_mono_null _ (ae_iff.mp hab)
      intro y hy hc
      exact hy.2 (hc hy.1)
    exact hpos.ne' hnull
  have hp := agree g f hg hf (Ioi 0) isOpen_Ioi (by
    filter_upwards [h] with x hx hpos
    simpa [Real.sign_of_pos (show 0 < x from hpos)] using hx)
  have hn := agree g (fun x => -f x) hg hf.neg (Iio 0) isOpen_Iio (by
    filter_upwards [h] with x hx hneg
    simpa [Real.sign_of_neg (show x < 0 from hneg)] using hx)
  have hp₀ : g 0 = f 0 := hp (by simp [closure_Ioi])
  have hn₀ : g 0 = -f 0 := hn (by simp [closure_Iio])
  linear_combination hp₀ / (-2) + hn₀ / 2

theorem OMA.disproof : ¬ (@OMA.S_mo_262378.claim) := by
  rintro ⟨p, q, hp, hp₁, hq, hq₁, T, C, hbound, hT⟩
  let f : ℝ → ℂ := (Icc (0 : ℝ) 1).indicator (fun _ => 1)
  have hmem (r : ℝ≥0∞) : MemLp f r := by
    apply memLp_indicator_const _ (measurableSet_Icc (a := (0 : ℝ)) (b := 1)).nullMeasurableSet
    right
    simp [Real.volume_Icc]
  let u := (hmem 2).toLp f
  have hu : (u : ℝ → ℂ) =ᵐ[volume] f := (hmem 2).coeFn_toLp
  have hui : Integrable (u : ℝ → ℂ) :=
    (memLp_one_iff_integrable.mp (hmem 1)).congr hu.symm
  obtain ⟨v, hFourier, hv⟩ := hT u ((hmem p).ae_eq hu.symm)
  have hvq : MemLp (v : ℝ → ℂ) q := (Lp.memLp _).ae_eq hv
  have hvi := mo262378_integrable hq hq₁ hvq (Lp.memLp v)
  have hfu := mo262378_fourier_agree u hui
  have hfv := mo262378_fourier_agree v hvi
  have huc : Continuous (𝓕 (u : ℝ → ℂ)) := mo262378_fourier_continuous hui
  have hvc : Continuous (𝓕 (v : ℝ → ℂ)) := mo262378_fourier_continuous hvi
  have hz := mo262378_jump huc hvc (by
    filter_upwards [hFourier, hfu, hfv] with x hh ha hb
    rw [← ha, ← hb, hh])
  have hzero : (𝓕 (u : ℝ → ℂ)) 0 = ∫ x, u x := by simp [Real.fourier_eq]
  rw [hzero, integral_congr_ae hu] at hz
  simp [f, integral_indicator, measurableSet_Icc] at hz
