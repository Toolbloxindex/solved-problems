-- sprint: S118
-- model: gpt-6.2-sol
-- This disproof completes the earlier factory attempt at the interval counterexample.
import OMAStatements.S_mo_145067

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace HeatLeak145067

open OMA.S_mo_145067

abbrev Line := EuclideanSpace ℝ (Fin 1)

def coord (x : Line) : ℝ := x.ofLp 0

lemma coord_continuous : Continuous coord :=
  PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0

lemma norm_eq_coord (x : Line) : ‖x‖ = |coord x| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]
  rfl

noncomputable def coordIsometry : Line ≃ₗᵢ[ℝ] ℝ where
  toFun := coord
  invFun x := WithLp.toLp 2 (fun _ : Fin 1 => x)
  left_inv x := by
    apply WithLp.ofLp_injective
    funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := (norm_eq_coord x).symm

lemma coord_preserving : MeasurePreserving coord volume volume :=
  coordIsometry.measurePreserving

lemma coord_sub (x y : Line) : coord (x - y) = coord x - coord y := by
  simp only [coord, WithLp.ofLp_sub, Pi.sub_apply]

lemma vol_Icc (a b : ℝ) :
    volume (coord ⁻¹' Icc a b) = ENNReal.ofReal (b - a) :=
  (coord_preserving.measure_preimage measurableSet_Icc.nullMeasurableSet).trans Real.volume_Icc

lemma vol_Ioc (a b : ℝ) :
    volume (coord ⁻¹' Ioc a b) = ENNReal.ofReal (b - a) :=
  (coord_preserving.measure_preimage measurableSet_Ioc.nullMeasurableSet).trans Real.volume_Ioc

lemma vol_Ioo (a b : ℝ) :
    volume (coord ⁻¹' Ioo a b) = ENNReal.ofReal (b - a) :=
  (coord_preserving.measure_preimage measurableSet_Ioo.nullMeasurableSet).trans Real.volume_Ioo

def initialInterval : Set Line := coord ⁻¹' Icc (-1) 0

lemma initialInterval_closed : IsClosed initialInterval :=
  isClosed_Icc.preimage coord_continuous

noncomputable def datum : Line → ℝ := initialInterval.indicator (fun _ => 1)

lemma datum_nonneg (x : Line) : 0 ≤ datum x :=
  indicator_nonneg (fun _ _ => zero_le_one) x

lemma datum_Lp (p : ℝ≥0∞) : MemLp datum p volume :=
  memLp_indicator_const p initialInterval_closed.measurableSet 1
    (Or.inr (by rw [initialInterval, vol_Icc]; exact ENNReal.ofReal_ne_top))

def support : Set Line := essentialSupport datum

lemma support_eq : support = (volume.restrict initialInterval).support := by
  have hn : {x | datum x ≠ 0} = initialInterval := by
    ext x
    by_cases hx : x ∈ initialInterval <;> simp [datum, hx]
  simp only [support, essentialSupport, hn]

lemma support_closed : IsClosed support := by
  rw [support_eq]
  exact Measure.isClosed_support

lemma support_subset : support ⊆ initialInterval := by
  rw [support_eq]
  exact Measure.support_restrict_subset.trans (by
    rw [initialInterval_closed.closure_eq]
    exact inter_subset_left)

lemma openInterval_subset_support : coord ⁻¹' Ioo (-1) 0 ⊆ support := by
  intro x hx
  rw [support_eq, Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.mp hU
  let W := V ∩ (coord ⁻¹' Ioo (-1) 0)
  have hW : IsOpen W := hV.inter (isOpen_Ioo.preimage coord_continuous)
  have hWI : W ⊆ initialInterval := fun y hy => Ioo_subset_Icc_self hy.2
  have hwpos : 0 < (volume.restrict initialInterval) W := by
    rw [Measure.restrict_apply hW.measurableSet, inter_eq_left.mpr hWI]
    exact hW.measure_pos volume ⟨x, hxV, hx⟩
  exact hwpos.trans_le (measure_mono (inter_subset_left.trans hVU))

lemma support_volume_pos : 0 < volume support := by
  apply lt_of_lt_of_le _ (measure_mono openInterval_subset_support)
  rw [vol_Ioo, ENNReal.ofReal_pos]
  norm_num

lemma support_volume_finite : volume support < ∞ := by
  apply lt_of_le_of_lt (measure_mono support_subset)
  rw [initialInterval, vol_Icc]
  exact ENNReal.ofReal_lt_top

noncomputable def lowerConstant : ℝ := (√(4 * Real.pi))⁻¹ * Real.exp (-1)

lemma lowerConstant_pos : 0 < lowerConstant := by
  unfold lowerConstant
  positivity

lemma kernel_nonneg (t : Ioi (0 : ℝ)) (z : Line) : 0 ≤ heatKernel t z := by
  have ht0 : 0 < (t : ℝ) := t.property
  unfold heatKernel
  exact mul_nonneg (inv_nonneg.mpr (Real.rpow_nonneg (by positivity) _)) (Real.exp_pos _).le

lemma kernel_bounded (t : Ioi (0 : ℝ)) (z : Line) :
    ‖heatKernel t z‖ ≤ ((4 * Real.pi * (t : ℝ)) ^ ((1 : ℝ) / 2))⁻¹ := by
  have ht0 : 0 < (t : ℝ) := t.property
  rw [Real.norm_of_nonneg (kernel_nonneg t z)]
  unfold heatKernel
  rw [Nat.cast_one]
  apply mul_le_of_le_one_right (inv_nonneg.mpr (Real.rpow_nonneg (by positivity) _))
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

lemma kernel_lower (t : Ioi (0 : ℝ)) (ht : (t : ℝ) ≤ 1)
    (z : Line) (hz : ‖z‖ ≤ 2 * (t : ℝ)) :
    lowerConstant / √(t : ℝ) ≤ heatKernel t z := by
  have ht0 : 0 < (t : ℝ) := t.property
  have hsq : ‖z‖ ^ 2 ≤ 4 * (t : ℝ) := calc
    ‖z‖ ^ 2 ≤ (2 * (t : ℝ)) ^ 2 := by gcongr
    _ = 4 * ((t : ℝ) * (t : ℝ)) := by ring
    _ ≤ 4 * (t : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left ht ht0.le]
  have hExp : (-1 : ℝ) ≤ -(‖z‖ ^ 2) / (4 * (t : ℝ)) :=
    (le_div_iff₀ (by positivity)).2 (by linarith)
  unfold heatKernel
  rw [Nat.cast_one]
  change _ ≤ ((4 * Real.pi * (t : ℝ)) ^ ((1 : ℝ) / 2))⁻¹ * _
  rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity : 0 ≤ 4 * Real.pi), mul_inv]
  calc
    lowerConstant / √(t : ℝ) =
        (√(4 * Real.pi))⁻¹ * (√(t : ℝ))⁻¹ * Real.exp (-1) := by
      unfold lowerConstant
      rw [div_eq_mul_inv]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) (by positivity)

lemma evolution_lower (t : Ioi (0 : ℝ)) (ht : (t : ℝ) ≤ 1)
    (x : Line) (hx : coord x ∈ Ioc 0 (t : ℝ)) :
    lowerConstant * √(t : ℝ) ≤ heatEvolution datum t x := by
  let J := coord ⁻¹' Icc (-(t : ℝ)) 0
  have hJ : MeasurableSet J := coord_continuous.measurable measurableSet_Icc
  have hvol : volume J = ENNReal.ofReal (t : ℝ) := by
    dsimp [J]
    rw [vol_Icc, zero_sub, neg_neg]
  have ht0 : 0 < (t : ℝ) := t.property
  have hJsub : J ⊆ initialInterval := by
    intro y hy
    exact ⟨by linarith [hy.1], hy.2⟩
  have h_cont : Continuous (fun y : Line => heatKernel t (x - y)) := by
    unfold heatKernel
    fun_prop
  have h_integrable : Integrable (fun y => heatKernel t (x - y) * datum y) volume :=
    (memLp_one_iff_integrable.mp (datum_Lp 1)).bdd_mul h_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun y => kernel_bounded t (x - y)))
  have h_test :
      Integrable (J.indicator (fun _ => lowerConstant / √(t : ℝ))) volume :=
    (integrable_indicator_iff hJ).2
      (integrableOn_const (by rw [hvol]; exact ENNReal.ofReal_ne_top))
  have h_pointwise (y : Line) :
      J.indicator (fun _ => lowerConstant / √(t : ℝ)) y ≤
        heatKernel t (x - y) * datum y := by
    by_cases hy : y ∈ J
    · have h_dist : ‖x - y‖ ≤ 2 * (t : ℝ) := by
        rw [norm_eq_coord, coord_sub, abs_le]
        exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
      simpa only [indicator_of_mem hy, datum, indicator_of_mem (hJsub hy), mul_one]
        using kernel_lower t ht (x - y) h_dist
    · rw [indicator_of_notMem hy]
      exact mul_nonneg (kernel_nonneg t _) (datum_nonneg _)
  have h_int := integral_mono_ae h_test h_integrable (Filter.Eventually.of_forall h_pointwise)
  rw [integral_indicator hJ, setIntegral_const] at h_int
  unfold heatEvolution
  rw [convolution_eq_swap]
  simp only [ContinuousLinearMap.mul_apply']
  refine le_trans ?_ h_int
  change lowerConstant * √(t : ℝ) ≤ (volume J).toReal * (lowerConstant / √(t : ℝ))
  rw [hvol, ENNReal.toReal_ofReal ht0.le]
  apply le_of_eq
  calc
    lowerConstant * √(t : ℝ) =
        (√(t : ℝ) * √(t : ℝ)) * (lowerConstant / √(t : ℝ)) := by
      field_simp [Real.sqrt_ne_zero'.mpr ht0]
    _ = (t : ℝ) * (lowerConstant / √(t : ℝ)) := by rw [Real.mul_self_sqrt ht0.le]

lemma norm_lower (t : Ioi (0 : ℝ)) (ht : (t : ℝ) ≤ 1) :
    ENNReal.ofReal lowerConstant * ENNReal.ofReal (t : ℝ) ≤
      eLpNorm (heatEvolution datum t) (ENNReal.ofReal 2) (volume.restrict supportᶜ) := by
  let W := coord ⁻¹' Ioc 0 (t : ℝ)
  let c := lowerConstant * √(t : ℝ)
  let μ : Measure Line := volume.restrict supportᶜ
  have ht0 : 0 < (t : ℝ) := t.property
  have hc : 0 ≤ c := mul_nonneg lowerConstant_pos.le (Real.sqrt_nonneg _)
  have hW : MeasurableSet W := coord_continuous.measurable measurableSet_Ioc
  have hWsub : W ⊆ supportᶜ := by
    intro x hx hxs
    exact (not_lt_of_ge (support_subset hxs).2) hx.1
  have hvol : μ W = ENNReal.ofReal (t : ℝ) := by
    change (volume.restrict supportᶜ) W = _
    rw [Measure.restrict_apply hW, inter_eq_left.mpr hWsub]
    dsimp [W]
    rw [vol_Ioc, sub_zero]
  have hnorm :
      eLpNorm (W.indicator (fun _ => c)) (ENNReal.ofReal 2) μ ≤
        eLpNorm (heatEvolution datum t) (ENNReal.ofReal 2) μ := by
    apply eLpNorm_mono
    intro x
    by_cases hx : x ∈ W
    · rw [indicator_of_mem hx, Real.norm_of_nonneg hc]
      exact (evolution_lower t ht x hx).trans (le_abs_self _)
    · rw [indicator_of_notMem hx, norm_zero]
      exact norm_nonneg _
  refine le_trans ?_ hnorm
  rw [eLpNorm_indicator_const hW (by norm_num) ENNReal.ofReal_ne_top, hvol,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_rpow_of_nonneg ht0.le (by norm_num), ← Real.sqrt_eq_rpow,
    Real.enorm_of_nonneg hc, ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul lowerConstant_pos.le]
  dsimp [c]
  rw [mul_assoc, Real.mul_self_sqrt ht0.le]

end HeatLeak145067

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_145067.main) := by
  open HeatLeak145067 in
  intro h
  open HeatLeak145067 in
  have hlim := h 1 (by omega) support support_closed support_volume_pos support_volume_finite
    datum (Filter.Eventually.of_forall datum_nonneg) 2 (by norm_num) (datum_Lp 1)
    (datum_Lp _) rfl
  let F := comap (fun t : Ioi (0 : ℝ) => (t : ℝ)) (𝓝[>] (0 : ℝ))
  have : F.NeBot := by
    apply Filter.comap_neBot
    intro s hs
    obtain ⟨t, ht, htpos⟩ := Filter.nonempty_of_mem (inter_mem hs self_mem_nhdsWithin)
    exact ⟨⟨t, htpos⟩, ht⟩
  have hevent : ∀ᶠ (t : Ioi (0 : ℝ)) in F, (t : ℝ) ≤ 1 := by
    apply Filter.mem_comap.2
    exact ⟨Iio 1, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one), fun t ht => show (t : ℝ) ≤ 1 from le_of_lt (show (t : ℝ) < 1 from ht)⟩
  open HeatLeak145067 in
  have hnonpos : ENNReal.ofReal lowerConstant ≤ 0 := by
    apply ge_of_tendsto (x := F) hlim
    filter_upwards [hevent] with t ht
    apply (ENNReal.le_div_iff_mul_le (Or.inl (ne_of_gt (ENNReal.ofReal_pos.2 t.property)))
      (Or.inl ENNReal.ofReal_ne_top)).2
    exact norm_lower t ht
  exact (not_le_of_gt (ENNReal.ofReal_pos.2 HeatLeak145067.lowerConstant_pos)) hnonpos
