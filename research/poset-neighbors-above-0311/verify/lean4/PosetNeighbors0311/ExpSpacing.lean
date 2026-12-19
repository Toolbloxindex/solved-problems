module

public import PosetNeighbors0311.Defs
public import PosetNeighbors0311.MeasureTools
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

namespace PosetNeighbors0311

open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology BigOperators

/-!
## Helper lemmas for finite sums of limits and integrals
-/

lemma tendsto_finset_sum_aux {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (h i (Finset.mem_insert_self i s)).add
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma integrable_finset_sum_aux {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (h : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (h i (Finset.mem_insert_self i s)).add
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma integral_finset_sum_aux {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (h : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      rw [integral_add (h i (Finset.mem_insert_self i s))
        (integrable_finset_sum_aux s fun j hj => h j (Finset.mem_insert_of_mem hj)),
        ih fun j hj => h j (Finset.mem_insert_of_mem hj)]

lemma lintegral_finset_sum_aux {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (h : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      rw [lintegral_add_left (h i (Finset.mem_insert_self i s)),
        ih fun j hj => h j (Finset.mem_insert_of_mem hj)]

private lemma intervalIntegral_finset_sum_aux {ι : Type*} (s : Finset ι) {a b : ℝ}
    {f : ι → ℝ → ℝ} (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      have hs : IntervalIntegrable (fun x => ∑ j ∈ s, f j x) volume a b := by
        simpa only [← Finset.sum_apply] using
          IntervalIntegrable.sum s fun j hj => h j (Finset.mem_insert_of_mem hj)
      rw [intervalIntegral.integral_add (h i (Finset.mem_insert_self i s)) hs,
        ih fun j hj => h j (Finset.mem_insert_of_mem hj)]

/-!
## Part 1: Exponential Gap Weights, Hyperplanes, and Erlang CDF
-/

/-- Positive-orthant exponential gap density on `Fin m → ℝ`. -/
noncomputable def expWeight (m : ℕ) (g : Fin m → ℝ) : ℝ≥0∞ :=
  (Set.pi Set.univ fun _ : Fin m => Set.Ioi (0 : ℝ)).indicator
    (fun g => ENNReal.ofReal (Real.exp (- ∑ i : Fin m, g i))) g

lemma measurable_expWeight (m : ℕ) : Measurable (expWeight m) := by
  have hS : MeasurableSet (Set.pi Set.univ fun _ : Fin m => Set.Ioi (0 : ℝ)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioi
  refine Measurable.indicator ?_ hS
  refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ?_)
  exact (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i).neg

lemma lintegral_exp_neg_Ioi_zero :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) ∂volume = 1 := by
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Set.Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).congr_fun
      (fun t _ => by simp) measurableSet_Ioi
  have h1 : (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) ∂volume).toReal =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) ∂volume :=
    (integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun t => le_of_lt (Real.exp_pos _))
      hint.aestronglyMeasurable).symm
  rw [integral_exp_neg_Ioi_zero] at h1
  have hne : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) ∂volume ≠ ⊤ :=
    hint.lintegral_lt_top.ne
  rw [← ENNReal.ofReal_toReal hne, h1, ENNReal.ofReal_one]

lemma lintegral_expWeight : ∀ m : ℕ, ∫⁻ g : Fin m → ℝ, expWeight m g ∂volume = 1
  | 0 => by
      have hvol : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac 0 :=
        Measure.volume_pi_eq_dirac 0
      rw [hvol, lintegral_dirac]
      simp [expWeight]
  | m + 1 => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
      have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
      rw [← hmp.symm.lintegral_comp (measurable_expWeight (m + 1))]
      have hm_comp : Measurable fun p : ℝ × (Fin m → ℝ) => expWeight (m + 1) (e.symm p) :=
        (measurable_expWeight (m + 1)).comp e.symm.measurable
      rw [Measure.volume_eq_prod, lintegral_prod _ hm_comp.aemeasurable]
      have hfac : ∀ (s : ℝ) (u : Fin m → ℝ),
          expWeight (m + 1) (e.symm (s, u)) =
            (Set.Ioi (0 : ℝ)).indicator (fun t => ENNReal.ofReal (Real.exp (-t))) s *
              expWeight m u := by
        intro s u
        by_cases hs : 0 < s <;> by_cases hu : ∀ j : Fin m, 0 < u j
        · have hall : e.symm (s, u) ∈ Set.pi Set.univ fun _ : Fin (m + 1) => Set.Ioi (0 : ℝ) := by
            intro i _
            refine Fin.cases ?_ ?_ i
            · simpa [e, MeasurableEquiv.piFinSuccAbove] using hs
            · intro j
              simpa [e, MeasurableEquiv.piFinSuccAbove] using hu j
          have hu' : u ∈ Set.pi Set.univ fun _ : Fin m => Set.Ioi (0 : ℝ) := fun j _ => hu j
          have hsum : ∑ i : Fin (m + 1), e.symm (s, u) i = s + ∑ j : Fin m, u j := by
            rw [Fin.sum_univ_succ]
            simp [e, MeasurableEquiv.piFinSuccAbove]
          have hs_mem : s ∈ Set.Ioi (0 : ℝ) := hs
          simp only [expWeight, Set.indicator_of_mem hall, Set.indicator_of_mem hs_mem,
            Set.indicator_of_mem hu', hsum, neg_add, Real.exp_add,
            ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _))]
        · have hnot : e.symm (s, u) ∉ Set.pi Set.univ fun _ : Fin (m + 1) => Set.Ioi (0 : ℝ) := by
            intro h; apply hu; intro j
            simpa [e, MeasurableEquiv.piFinSuccAbove] using h j.succ (Set.mem_univ _)
          have hnotu : u ∉ Set.pi Set.univ fun _ : Fin m => Set.Ioi (0 : ℝ) := fun h =>
            hu fun j => h j (Set.mem_univ _)
          simp [expWeight, Set.indicator_of_notMem hnot, Set.indicator_of_notMem hnotu]
        · have hnot : e.symm (s, u) ∉ Set.pi Set.univ fun _ : Fin (m + 1) => Set.Ioi (0 : ℝ) := by
            intro h; exact hs (by simpa [e, MeasurableEquiv.piFinSuccAbove] using h 0 (Set.mem_univ _))
          have hns : s ∉ Set.Ioi (0 : ℝ) := hs
          simp [expWeight, Set.indicator_of_notMem hnot, Set.indicator_of_notMem hns]
        · have hnot : e.symm (s, u) ∉ Set.pi Set.univ fun _ : Fin (m + 1) => Set.Ioi (0 : ℝ) := by
            intro h; exact hs (by simpa [e, MeasurableEquiv.piFinSuccAbove] using h 0 (Set.mem_univ _))
          have hns : s ∉ Set.Ioi (0 : ℝ) := hs
          simp [expWeight, Set.indicator_of_notMem hnot, Set.indicator_of_notMem hns]
      simp_rw [hfac, lintegral_const_mul _ (measurable_expWeight m), lintegral_expWeight m, mul_one]
      rw [lintegral_indicator measurableSet_Ioi]
      exact lintegral_exp_neg_Ioi_zero

/-- Any affine hyperplane `{g : ι → ℝ | ∑ i, a i * g i = c}` with `a i₀ ≠ 0` has Lebesgue measure `0`. -/
lemma volume_linear_eq_zero {ι : Type*} [Fintype ι]
    (a : ι → ℝ) {i₀ : ι} (ha : a i₀ ≠ 0) (c : ℝ) :
    volume {g : ι → ℝ | ∑ i : ι, a i * g i = c} = 0 := by
  classical
  let m := Fintype.card {i : ι // i ≠ i₀}
  let eRest : {i : ι // i ≠ i₀} ≃ Fin m := Fintype.equivFin _
  let eAll : Fin (m + 1) ≃ ι :=
    { toFun := Fin.cases i₀ (fun j => (eRest.symm j).1)
      invFun := fun i => if h : i = i₀ then 0 else (eRest ⟨i, h⟩).succ
      left_inv := fun k => by
        refine Fin.cases ?_ ?_ k
        · simp
        · intro j
          have hne : (eRest.symm j).1 ≠ i₀ := (eRest.symm j).2
          simp [hne]
      right_inv := fun i => by
        by_cases h : i = i₀
        · simp [h]
        · simp [h] }
  let e1 : (ι → ℝ) ≃ᵐ (Fin (m + 1) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) => ℝ) eAll.symm
  have hmp1 := volume_measurePreserving_piCongrLeft (fun _ : Fin (m + 1) => ℝ) eAll.symm
  let eSplit := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  have hmpSplit := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  have hmpSplit' : MeasurePreserving eSplit volume (volume.prod volume) := by
    rwa [Measure.volume_eq_prod] at hmpSplit
  let e : (ι → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) := e1.trans eSplit
  have hmp : MeasurePreserving e volume (volume.prod volume) := hmpSplit'.comp hmp1
  have hmeas : MeasurableSet {g : ι → ℝ | ∑ i : ι, a i * g i = c} :=
    measurableSet_eq_fun
      (Finset.measurable_sum Finset.univ fun i _ => measurable_const.mul (measurable_pi_apply i))
      measurable_const
  rw [← hmp.symm.measure_preimage hmeas.nullMeasurableSet]
  rw [Measure.prod_apply_symm (hmeas.preimage e.symm.measurable)]
  have hzero : ∀ v : Fin m → ℝ,
      volume ((fun u : ℝ => (u, v)) ⁻¹'
        (e.symm ⁻¹' {g : ι → ℝ | ∑ i : ι, a i * g i = c})) = 0 := by
    intro v
    let c' : ℝ :=
      (c - ∑ i ∈ Finset.univ.erase i₀, a i * (if h : i = i₀ then 0 else v (eRest ⟨i, h⟩))) / a i₀
    have hsub : (fun u : ℝ => (u, v)) ⁻¹'
        (e.symm ⁻¹' {g : ι → ℝ | ∑ i : ι, a i * g i = c}) ⊆ {c'} := by
      intro u hu
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff] at hu ⊢
      have hsplit : ∑ i : ι, a i * e.symm (u, v) i =
          a i₀ * e.symm (u, v) i₀ + ∑ i ∈ Finset.univ.erase i₀, a i * e.symm (u, v) i :=
        (Finset.add_sum_erase Finset.univ (fun i => a i * e.symm (u, v) i) (Finset.mem_univ i₀)).symm
      have h1 : e.symm (u, v) i₀ = u := by
        have h0 : eAll.symm i₀ = 0 := by simp [eAll]
        simp [e, e1, eSplit, MeasurableEquiv.piCongrLeft, MeasurableEquiv.piFinSuccAbove, h0]
      have h2 : ∑ i ∈ Finset.univ.erase i₀, a i * e.symm (u, v) i =
          ∑ i ∈ Finset.univ.erase i₀, a i * (if h : i = i₀ then 0 else v (eRest ⟨i, h⟩)) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
        have hk : eAll.symm i = (eRest ⟨i, hne⟩).succ := by simp [eAll, hne]
        simp [e, e1, eSplit, MeasurableEquiv.piCongrLeft, MeasurableEquiv.piFinSuccAbove, hk, hne]
      rw [hsplit, h1, h2] at hu
      dsimp only [c']
      exact eq_div_of_mul_eq ha (by rw [mul_comm]; linarith)
    refine le_antisymm ((measure_mono hsub).trans ?_) zero_le
    simp
  simp_rw [hzero]
  exact lintegral_zero

lemma volume_coord_eq_zero {ι : Type*} [Fintype ι] (i₀ : ι) (c : ℝ) :
    volume {g : ι → ℝ | g i₀ = c} = 0 := by
  classical
  have h := volume_linear_eq_zero (fun i : ι => if i = i₀ then (1 : ℝ) else 0)
    (i₀ := i₀) (by simp) c
  convert h using 2
  ext g
  simp

lemma volume_coord_eq_coord_zero {ι : Type*} [Fintype ι] {i j : ι} (hij : i ≠ j) :
    volume {g : ι → ℝ | g i = g j} = 0 := by
  classical
  have h := volume_linear_eq_zero
    (fun k : ι => (if k = i then (1 : ℝ) else 0) - (if k = j then (1 : ℝ) else 0))
    (i₀ := i) (by simp [hij]) 0
  convert h using 2
  ext g
  simp [sub_mul, Finset.sum_sub_distrib, sub_eq_zero]

lemma volume_sum_eq_zero {ι : Type*} [Fintype ι] {S : Finset ι} (hS : S.Nonempty) (c : ℝ) :
    volume {g : ι → ℝ | ∑ i ∈ S, g i = c} = 0 := by
  classical
  obtain ⟨i₀, hi₀⟩ := hS
  have h := volume_linear_eq_zero (fun i : ι => if i ∈ S then (1 : ℝ) else 0)
    (i₀ := i₀) (by simp [hi₀]) c
  convert h using 2
  ext g
  simp

/-- The Erlang-`k` cumulative distribution function (for `k ≥ 1`). -/
noncomputable def erlangCDF (k : ℕ) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else 1 - Real.exp (-t) * ∑ i ∈ Finset.range k, t ^ i / (i.factorial : ℝ)

lemma erlangCDF_of_nonpos (k : ℕ) {t : ℝ} (ht : t ≤ 0) : erlangCDF k t = 0 := by
  simp [erlangCDF, ht]

lemma erlangCDF_of_pos (k : ℕ) {t : ℝ} (ht : 0 < t) :
    erlangCDF k t = 1 - Real.exp (-t) * ∑ i ∈ Finset.range k, t ^ i / (i.factorial : ℝ) := by
  simp [erlangCDF, not_le.mpr ht]

lemma erlangCDF_of_nonneg (k : ℕ) (hk : 1 ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    erlangCDF k t = 1 - Real.exp (-t) * ∑ i ∈ Finset.range k, t ^ i / (i.factorial : ℝ) := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [erlangCDF_of_nonpos k le_rfl]
    have hsum : ∑ i ∈ Finset.range k, (0 : ℝ) ^ i / (i.factorial : ℝ) = 1 := by
      cases k with
      | zero => omega
      | succ m =>
          rw [Finset.sum_range_succ']
          simp
    simp [hsum]
  · exact erlangCDF_of_pos k hpos

lemma erlangCDF_one {t : ℝ} (ht : 0 ≤ t) : erlangCDF 1 t = 1 - Real.exp (-t) := by
  rw [erlangCDF_of_nonneg 1 le_rfl ht]
  simp

lemma erlangCDF_two {t : ℝ} (ht : 0 ≤ t) :
    erlangCDF 2 t = 1 - Real.exp (-t) * (1 + t) := by
  rw [erlangCDF_of_nonneg 2 (by norm_num) ht]
  simp [Finset.sum_range_succ]

lemma erlangCDF_le_one (k : ℕ) (t : ℝ) : erlangCDF k t ≤ 1 := by
  by_cases ht : t ≤ 0
  · rw [erlangCDF_of_nonpos k ht]; norm_num
  · push Not at ht
    rw [erlangCDF_of_pos k ht]
    have hsum : 0 ≤ ∑ i ∈ Finset.range k, t ^ i / (i.factorial : ℝ) :=
      Finset.sum_nonneg fun i _ => div_nonneg (pow_nonneg (le_of_lt ht) _) (Nat.cast_nonneg _)
    have hmul : 0 ≤ Real.exp (-t) * ∑ i ∈ Finset.range k, t ^ i / (i.factorial : ℝ) :=
      mul_nonneg (le_of_lt (Real.exp_pos _)) hsum
    linarith

lemma erlangCDF_nonneg (k : ℕ) (t : ℝ) : 0 ≤ erlangCDF k t := by
  by_cases ht : t ≤ 0
  · rw [erlangCDF_of_nonpos k ht]
  · push Not at ht
    rw [erlangCDF_of_pos k ht]
    have hexp : ∑ i ∈ Finset.range k, t ^ i / (i.factorial : ℝ) ≤ Real.exp t :=
      Real.sum_le_exp_of_nonneg (le_of_lt ht) k
    have hmul : Real.exp (-t) * ∑ i ∈ Finset.range k, t ^ i / (i.factorial : ℝ) ≤ 1 := by
      calc
        Real.exp (-t) * ∑ i ∈ Finset.range k, t ^ i / (i.factorial : ℝ)
            ≤ Real.exp (-t) * Real.exp t :=
              mul_le_mul_of_nonneg_left hexp (le_of_lt (Real.exp_pos _))
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linarith

lemma erlangCDF_lt_one (k : ℕ) (hk : 1 ≤ k) (t : ℝ) : erlangCDF k t < 1 := by
  by_cases ht : t ≤ 0
  · rw [erlangCDF_of_nonpos k ht]; norm_num
  · push Not at ht
    rw [erlangCDF_of_pos k ht]
    have h0 : 0 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
    have hsum : 1 ≤ ∑ i ∈ Finset.range k, t ^ i / (i.factorial : ℝ) := by
      calc
        (1 : ℝ) = t ^ 0 / ((0 : ℕ).factorial : ℝ) := by simp
        _ ≤ ∑ i ∈ Finset.range k, t ^ i / (i.factorial : ℝ) :=
          Finset.single_le_sum (f := fun i : ℕ => t ^ i / (i.factorial : ℝ))
            (fun i _ => div_nonneg (pow_nonneg (le_of_lt ht) _) (Nat.cast_nonneg _)) h0
    have hpos : 0 < Real.exp (-t) * ∑ i ∈ Finset.range k, t ^ i / (i.factorial : ℝ) :=
      mul_pos (Real.exp_pos _) (lt_of_lt_of_le zero_lt_one hsum)
    linarith

lemma integral_erlangCDF_step (k : ℕ) (hk : 1 ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in Set.Ioo (0 : ℝ) t, Real.exp (-s) * erlangCDF k (t - s) ∂volume =
      erlangCDF (k + 1) t := by
  have hcongr : Set.EqOn (fun s => Real.exp (-s) * erlangCDF k (t - s))
      (fun s => Real.exp (-s) -
        Real.exp (-t) * ∑ i ∈ Finset.range k, (t - s) ^ i / (i.factorial : ℝ)) (Set.Ioo 0 t) := by
    intro s hs
    dsimp only
    have hts : 0 < t - s := sub_pos.mpr hs.2
    rw [erlangCDF_of_pos k hts]
    have hexp : Real.exp (-s) * Real.exp (-(t - s)) = Real.exp (-t) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      Real.exp (-s) * (1 - Real.exp (-(t - s)) * ∑ i ∈ Finset.range k, (t - s) ^ i / (i.factorial : ℝ))
          = Real.exp (-s) - (Real.exp (-s) * Real.exp (-(t - s))) *
              ∑ i ∈ Finset.range k, (t - s) ^ i / (i.factorial : ℝ) := by ring
      _ = Real.exp (-s) - Real.exp (-t) *
              ∑ i ∈ Finset.range k, (t - s) ^ i / (i.factorial : ℝ) := by rw [hexp]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ht]
  have hint_exp : IntervalIntegrable (fun s => Real.exp (-s)) volume 0 t :=
    (Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 t
  have hint_poly : ∀ i ∈ Finset.range k,
      IntervalIntegrable (fun s => (t - s) ^ i / (i.factorial : ℝ)) volume 0 t := fun i _ =>
    (((continuous_const.sub continuous_id).pow i).div_const _).intervalIntegrable 0 t
  have hint_sum : IntervalIntegrable
      (fun s => Real.exp (-t) * ∑ i ∈ Finset.range k, (t - s) ^ i / (i.factorial : ℝ)) volume 0 t := by
    have h0 : IntervalIntegrable (fun s => ∑ i ∈ Finset.range k, (t - s) ^ i / (i.factorial : ℝ)) volume 0 t := by
      have h1 := IntervalIntegrable.sum (Finset.range k) hint_poly
      have hfun : (∑ i ∈ Finset.range k, fun s : ℝ => (t - s) ^ i / (i.factorial : ℝ)) =
          fun s : ℝ => ∑ i ∈ Finset.range k, (t - s) ^ i / (i.factorial : ℝ) := by
        ext s; simp
      rwa [hfun] at h1
    exact h0.const_mul _
  rw [intervalIntegral.integral_sub hint_exp hint_sum]
  have h1 : ∫ s in (0 : ℝ)..t, Real.exp (-s) = 1 - Real.exp (-t) := by
    have hcomp := intervalIntegral.integral_comp_neg (f := Real.exp) (a := (0 : ℝ)) (b := t)
    rw [integral_exp] at hcomp
    simp only [neg_zero, Real.exp_zero] at hcomp
    linarith [hcomp]
  have hterm : ∀ i : ℕ,
      ∫ s in (0 : ℝ)..t, (t - s) ^ i / (i.factorial : ℝ) = t ^ (i + 1) / ((i + 1).factorial : ℝ) := by
    intro i
    rw [intervalIntegral.integral_div]
    have hcomp := intervalIntegral.integral_comp_sub_left (fun u => u ^ i) t (a := (0 : ℝ)) (b := t)
    simp only [sub_self, sub_zero, integral_pow, zero_pow (Nat.succ_ne_zero i), sub_zero] at hcomp
    rw [hcomp, div_div, Nat.factorial_succ]
    push_cast
    ring
  rw [h1, intervalIntegral.integral_const_mul, intervalIntegral_finset_sum_aux (Finset.range k) hint_poly]
  simp_rw [hterm]
  rw [erlangCDF_of_nonneg (k + 1) (by omega) ht, Finset.sum_range_succ']
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  ring

lemma erlangCDF_le_pow_div_factorial : ∀ (k : ℕ), 1 ≤ k → ∀ {t : ℝ}, 0 ≤ t →
    erlangCDF k t ≤ t ^ k / (k.factorial : ℝ)
  | 0, hk, _, _ => by omega
  | 1, _, t, ht => by
      rw [erlangCDF_one ht]
      simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
      linarith [Real.add_one_le_exp (-t)]
  | k + 2, _, t, ht => by
      rw [← integral_erlangCDF_step (k + 1) (by omega) ht]
      have hdom : ∀ s ∈ Set.Ioo (0 : ℝ) t,
          Real.exp (-s) * erlangCDF (k + 1) (t - s) ≤
            (t - s) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
        intro s hs
        have hexp : Real.exp (-s) ≤ 1 := by
          rw [← Real.exp_zero]
          exact Real.exp_le_exp.mpr (by linarith [hs.1])
        have hih := erlangCDF_le_pow_div_factorial (k + 1) (by omega) (le_of_lt (sub_pos.mpr hs.2))
        calc
          Real.exp (-s) * erlangCDF (k + 1) (t - s)
              ≤ 1 * erlangCDF (k + 1) (t - s) :=
                mul_le_mul_of_nonneg_right hexp (erlangCDF_nonneg _ _)
          _ = erlangCDF (k + 1) (t - s) := one_mul _
          _ ≤ (t - s) ^ (k + 1) / ((k + 1).factorial : ℝ) := hih
      have hint1 : IntegrableOn (fun s => Real.exp (-s) * erlangCDF (k + 1) (t - s))
          (Set.Ioo 0 t) volume := by
        have hcont : ContinuousOn (fun s => Real.exp (-s) *
            (1 - Real.exp (-(t - s)) * ∑ i ∈ Finset.range (k + 1), (t - s) ^ i / (i.factorial : ℝ)))
            (Set.Icc 0 t) := by fun_prop
        exact (hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun
          (fun s hs => by rw [erlangCDF_of_pos (k + 1) (sub_pos.mpr hs.2)]) measurableSet_Ioo
      have hint2 : IntegrableOn (fun s => (t - s) ^ (k + 1) / ((k + 1).factorial : ℝ))
          (Set.Ioo 0 t) volume :=
        (((continuous_const.sub continuous_id).pow (k + 1)).div_const _).continuousOn.integrableOn_Icc.mono_set
          Set.Ioo_subset_Icc_self
      have hle := setIntegral_mono_on hint1 hint2 measurableSet_Ioo hdom
      have heval : ∫ s in Set.Ioo (0 : ℝ) t, (t - s) ^ (k + 1) / ((k + 1).factorial : ℝ) ∂volume =
          t ^ (k + 2) / ((k + 2).factorial : ℝ) := by
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le ht, intervalIntegral.integral_div]
        have hcomp := intervalIntegral.integral_comp_sub_left
          (fun u => u ^ (k + 1)) t (a := (0 : ℝ)) (b := t)
        simp only [sub_self, sub_zero, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero] at hcomp
        rw [hcomp, div_div, show (k + 2).factorial = (k + 2) * (k + 1).factorial from
          Nat.factorial_succ (k + 1)]
        push_cast
        ring
      exact hle.trans_eq heval

lemma tendsto_erlangCDF_div_t_one :
    Tendsto (fun t : ℝ => erlangCDF 1 t / t) (𝓝[>] 0) (𝓝 1) := by
  have hderiv : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t)) 1 (0 : ℝ) := by
    have h1 : HasDerivAt (fun t : ℝ => -t) (-1) (0 : ℝ) := hasDerivAt_neg (0 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-(0 : ℝ)) * (-1)) (0 : ℝ) :=
      h1.exp
    have h3 : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t)) (-(Real.exp (-(0 : ℝ)) * (-1))) (0 : ℝ) :=
      h2.const_sub 1
    simpa using h3
  have ht := hderiv.tendsto_slope_zero_right
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Set.mem_Ioi] at ht
  rw [erlangCDF_one (le_of_lt ht)]
  simp [smul_eq_mul, div_eq_inv_mul]

lemma tendsto_erlangCDF_div_t_ge_two {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun t : ℝ => erlangCDF k t / t) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h := fun t : ℝ => t ^ (k - 1) / (k.factorial : ℝ)) ?_ ?_ ?_
  · have hk1 : k - 1 ≠ 0 := by omega
    have hpow : Tendsto (fun t : ℝ => t ^ (k - 1) / (k.factorial : ℝ)) (𝓝 0) (𝓝 0) := by
      simpa [zero_pow hk1] using
        ((continuous_pow (k - 1)).div_const (k.factorial : ℝ)).tendsto 0
    exact hpow.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact div_nonneg (erlangCDF_nonneg k t) (le_of_lt ht)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have hle := erlangCDF_le_pow_div_factorial k (by omega) (le_of_lt ht)
    have hdiv : erlangCDF k t / t ≤ (t ^ k / (k.factorial : ℝ)) / t :=
      div_le_div_of_nonneg_right hle (le_of_lt ht)
    refine hdiv.trans_eq ?_
    have hpow : t ^ k = t ^ (k - 1) * t := by
      rw [← pow_succ, show k - 1 + 1 = k by omega]
    rw [hpow]
    field_simp [ne_of_gt ht]

lemma tendsto_erlangCDF_one_sub_t_div_sq :
    Tendsto (fun t : ℝ => (erlangCDF 1 t - t) / t ^ 2) (𝓝[>] 0) (𝓝 (-(1 / 2 : ℝ))) := by
  have h3 : Tendsto (fun t : ℝ => erlangCDF 3 t / t ^ 2) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h := fun t : ℝ => t / (6 : ℝ)) ?_ ?_ ?_
    · have hlin : Tendsto (fun t : ℝ => t / (6 : ℝ)) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_id.div_const (6 : ℝ)).tendsto 0
      exact hlin.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact div_nonneg (erlangCDF_nonneg 3 t) (sq_nonneg t)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have hle := erlangCDF_le_pow_div_factorial 3 (by norm_num) (le_of_lt ht)
      have hdiv := div_le_div_of_nonneg_right hle (sq_nonneg t)
      refine hdiv.trans_eq ?_
      have hne : t ≠ 0 := ne_of_gt ht
      have hfac : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
      rw [hfac]
      field_simp [hne]
  have h1 := tendsto_erlangCDF_div_t_one
  have h10 : Tendsto (fun t : ℝ => erlangCDF 1 t) (𝓝[>] 0) (𝓝 0) := by
    have hc : Tendsto (fun t : ℝ => 1 - Real.exp (-t)) (𝓝 0) (𝓝 0) := by
      have hcont : Continuous (fun t : ℝ => (1 : ℝ) - Real.exp (-t)) := by fun_prop
      simpa using hcont.tendsto 0
    refine (hc.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (erlangCDF_one (le_of_lt ht)).symm
  have hlim : Tendsto
      (fun t : ℝ => (1 / 2 : ℝ) + erlangCDF 3 t / t ^ 2 - erlangCDF 1 t / t - erlangCDF 1 t / 2)
      (𝓝[>] 0) (𝓝 (-(1 / 2 : ℝ))) := by
    have h0 := (((tendsto_const_nhds (x := (1 / 2 : ℝ))).add h3).sub h1).sub (h10.div_const 2)
    have hval : (1 / 2 : ℝ) + 0 - 1 - 0 / 2 = -(1 / 2 : ℝ) := by ring
    rwa [hval] at h0
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hne : t ≠ 0 := ne_of_gt ht
  rw [erlangCDF_one (le_of_lt ht), erlangCDF_of_pos 3 ht]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat]
  field_simp [hne]
  ring

lemma tendsto_erlangCDF_two_div_sq :
    Tendsto (fun t : ℝ => erlangCDF 2 t / t ^ 2) (𝓝[>] 0) (𝓝 (1 / 2 : ℝ)) := by
  have h := tendsto_erlangCDF_one_sub_t_div_sq.add tendsto_erlangCDF_div_t_one
  have htarget : -(1 / 2 : ℝ) + 1 = (1 / 2 : ℝ) := by ring
  rw [htarget] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hne : t ≠ 0 := ne_of_gt ht
  rw [erlangCDF_one (le_of_lt ht), erlangCDF_two (le_of_lt ht)]
  field_simp [hne]
  ring

lemma tendsto_erlangCDF_ge_three_div_sq {k : ℕ} (hk : 3 ≤ k) :
    Tendsto (fun t : ℝ => erlangCDF k t / t ^ 2) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h := fun t : ℝ => t ^ (k - 2) / (k.factorial : ℝ)) ?_ ?_ ?_
  · have hk2 : k - 2 ≠ 0 := by omega
    have hpow : Tendsto (fun t : ℝ => t ^ (k - 2) / (k.factorial : ℝ)) (𝓝 0) (𝓝 0) := by
      simpa [zero_pow hk2] using
        ((continuous_pow (k - 2)).div_const (k.factorial : ℝ)).tendsto 0
    exact hpow.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact div_nonneg (erlangCDF_nonneg k t) (sq_nonneg t)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have hle := erlangCDF_le_pow_div_factorial k (by omega) (le_of_lt ht)
    have hdiv := div_le_div_of_nonneg_right hle (sq_nonneg t)
    refine hdiv.trans_eq ?_
    have hpow : t ^ k = t ^ (k - 2) * t ^ 2 := by
      rw [← pow_add, show k - 2 + 2 = k by omega]
    rw [hpow]
    field_simp [ne_of_gt ht]

private lemma hasDerivAt_erlangTail_antideriv (k : ℕ) (t : ℝ) :
    HasDerivAt
      (fun x : ℝ => -Real.exp (-x) * ∑ j ∈ Finset.range (k + 1), x ^ j / (j.factorial : ℝ))
      (Real.exp (-t) * (t ^ k / (k.factorial : ℝ))) t := by
  have hS : HasDerivAt (fun x => ∑ j ∈ Finset.range (k + 1), x ^ j / (j.factorial : ℝ))
      (∑ j ∈ Finset.range (k + 1), (j : ℝ) * t ^ (j - 1) / (j.factorial : ℝ)) t :=
    HasDerivAt.fun_sum fun j _ => (hasDerivAt_pow j t).div_const (j.factorial : ℝ)
  have he : HasDerivAt (fun x => -Real.exp (-x)) (Real.exp (-t)) t := by
    have h1 := ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).neg
    have hval : -(Real.exp (-t) * (-1)) = Real.exp (-t) := by ring
    rwa [hval] at h1
  have hsimp :
      Real.exp (-t) * (∑ j ∈ Finset.range (k + 1), t ^ j / (j.factorial : ℝ)) +
      (-Real.exp (-t)) * (∑ j ∈ Finset.range (k + 1), (j : ℝ) * t ^ (j - 1) / (j.factorial : ℝ)) =
      Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) := by
    have hshift :
        ∑ j ∈ Finset.range (k + 1), (j : ℝ) * t ^ (j - 1) / (j.factorial : ℝ) =
        ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.add_sub_cancel, Nat.factorial_succ]
      push_cast
      have hj : ((j : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hj]
    rw [hshift, Finset.sum_range_succ]
    ring
  exact hsimp ▸ (he.mul hS)

private lemma tendsto_erlangTail_antideriv (k : ℕ) :
    Tendsto
      (fun t : ℝ => -Real.exp (-t) * ∑ j ∈ Finset.range (k + 1), t ^ j / (j.factorial : ℝ))
      atTop (𝓝 0) := by
  have hterm : ∀ j ∈ Finset.range (k + 1),
      Tendsto (fun t : ℝ => -Real.exp (-t) * (t ^ j / (j.factorial : ℝ))) atTop (𝓝 0) := by
    intro j _
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).div_const (-(j.factorial : ℝ))
    have h0 : (0 : ℝ) / (-(j.factorial : ℝ)) = 0 := zero_div _
    rw [h0] at h1
    refine h1.congr fun t => ?_
    have hne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    field_simp [hne]
  have hsum := tendsto_finset_sum_aux (Finset.range (k + 1)) hterm
  simp only [Finset.sum_const_zero] at hsum
  refine hsum.congr fun t => ?_
  simp [Finset.mul_sum]

lemma integral_exp_neg_mul_pow_div_factorial (k : ℕ) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) ∂volume = 1 := by
  have hI := integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun t _ => hasDerivAt_erlangTail_antideriv k t)
    (fun t ht => mul_nonneg (le_of_lt (Real.exp_pos _))
      (div_nonneg (pow_nonneg (le_of_lt ht) _) (Nat.cast_nonneg _)))
    (tendsto_erlangTail_antideriv k)
  have h0 : -Real.exp (-(0 : ℝ)) * ∑ j ∈ Finset.range (k + 1), (0 : ℝ) ^ j / (j.factorial : ℝ) = -1 := by
    rw [Finset.sum_range_succ']
    simp
  rw [h0] at hI
  linarith

lemma integrableOn_exp_neg_mul_pow_div_factorial (k : ℕ) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) * (t ^ k / (k.factorial : ℝ))) (Set.Ioi 0) volume :=
  integrableOn_Ioi_deriv_of_nonneg'
    (fun t _ => hasDerivAt_erlangTail_antideriv k t)
    (fun _ ht => mul_nonneg (le_of_lt (Real.exp_pos _))
      (div_nonneg (pow_nonneg (le_of_lt ht) _) (Nat.cast_nonneg _)))
    (tendsto_erlangTail_antideriv k)

lemma integrableOn_one_sub_erlangCDF (k : ℕ) :
    IntegrableOn (fun t : ℝ => 1 - erlangCDF k t) (Set.Ioi 0) volume := by
  have hsum : IntegrableOn
      (fun t : ℝ => ∑ i ∈ Finset.range k, Real.exp (-t) * (t ^ i / (i.factorial : ℝ)))
      (Set.Ioi 0) volume :=
    integrable_finset_sum_aux _ fun i _ => integrableOn_exp_neg_mul_pow_div_factorial i
  refine hsum.congr_fun (fun t ht => ?_) measurableSet_Ioi
  rw [erlangCDF_of_pos k ht]
  simp [Finset.mul_sum]

lemma integral_one_sub_erlangCDF (k : ℕ) :
    ∫ t in Set.Ioi (0 : ℝ), (1 - erlangCDF k t) ∂volume = (k : ℝ) := by
  have hcongr : Set.EqOn (fun t : ℝ => 1 - erlangCDF k t)
      (fun t : ℝ => ∑ i ∈ Finset.range k, Real.exp (-t) * (t ^ i / (i.factorial : ℝ)))
      (Set.Ioi 0) := by
    intro t ht
    dsimp only
    rw [erlangCDF_of_pos k ht]
    simp [Finset.mul_sum]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_finset_sum_aux _ fun i _ => integrableOn_exp_neg_mul_pow_div_factorial i]
  simp [integral_exp_neg_mul_pow_div_factorial]

lemma lintegral_expWeight_sum_le : ∀ (k : ℕ), 1 ≤ k → ∀ (t : ℝ),
    ∫⁻ g : Fin k → ℝ, {g | ∑ i : Fin k, g i ≤ t}.indicator (expWeight k) g ∂volume =
      ENNReal.ofReal (erlangCDF k t)
  | 0, hk, _ => by omega
  | 1, _, t => by
      let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
      have hmp : MeasurePreserving e volume volume :=
        MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
      have hm : Measurable ({g : Fin 1 → ℝ | ∑ i : Fin 1, g i ≤ t}.indicator (expWeight 1)) :=
        (measurable_expWeight 1).indicator
          (measurableSet_le (Finset.measurable_sum _ fun i _ => measurable_pi_apply i) measurable_const)
      have hrew : ∫⁻ g : Fin 1 → ℝ, {g | ∑ i : Fin 1, g i ≤ t}.indicator (expWeight 1) g ∂volume =
          ∫⁻ s : ℝ, (Set.Ioc (0 : ℝ) t).indicator (fun s => ENNReal.ofReal (Real.exp (-s))) s ∂volume := by
        rw [← hmp.symm.lintegral_comp hm]
        congr 1; ext s
        have hfun : ∀ i : Fin 1, e.symm s i = s := fun _ => rfl
        have hsum : ∑ i : Fin 1, e.symm s i = s := by simp [hfun]
        by_cases hs0 : 0 < s <;> by_cases hst : s ≤ t
        · have hmem : e.symm s ∈ Set.pi Set.univ fun _ : Fin 1 => Set.Ioi (0 : ℝ) := fun i _ => by
            simpa [hfun] using hs0
          have hle1 : e.symm s ∈ {g : Fin 1 → ℝ | ∑ i : Fin 1, g i ≤ t} := by
            show ∑ i : Fin 1, e.symm s i ≤ t; rwa [hsum]
          have hmem2 : s ∈ Set.Ioc (0 : ℝ) t := ⟨hs0, hst⟩
          simp only [Set.indicator_of_mem hle1, Set.indicator_of_mem hmem2, expWeight,
            Set.indicator_of_mem hmem, hsum]
        · have hnot1 : e.symm s ∉ {g : Fin 1 → ℝ | ∑ i : Fin 1, g i ≤ t} := by
            show ¬ ∑ i : Fin 1, e.symm s i ≤ t; rwa [hsum]
          have hnot2 : s ∉ Set.Ioc (0 : ℝ) t := fun h => hst h.2
          simp only [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2]
        · have hnot : e.symm s ∉ Set.pi Set.univ fun _ : Fin 1 => Set.Ioi (0 : ℝ) := fun h =>
            hs0 (by simpa [hfun] using h 0 (Set.mem_univ _))
          have hnot2 : s ∉ Set.Ioc (0 : ℝ) t := fun h => hs0 h.1
          simp [expWeight, Set.indicator_of_notMem hnot, Set.indicator_of_notMem hnot2]
        · have hnot : e.symm s ∉ Set.pi Set.univ fun _ : Fin 1 => Set.Ioi (0 : ℝ) := fun h =>
            hs0 (by simpa [hfun] using h 0 (Set.mem_univ _))
          have hnot2 : s ∉ Set.Ioc (0 : ℝ) t := fun h => hs0 h.1
          simp [expWeight, Set.indicator_of_notMem hnot, Set.indicator_of_notMem hnot2]
      rw [hrew, lintegral_indicator measurableSet_Ioc]
      by_cases ht : t ≤ 0
      · have hempty : Set.Ioc (0 : ℝ) t = ∅ := Set.Ioc_eq_empty_of_le ht
        simp [hempty, erlangCDF_of_nonpos 1 ht]
      · push Not at ht
        have hint : IntegrableOn (fun s : ℝ => Real.exp (-s)) (Set.Ioc 0 t) volume :=
          (Real.continuous_exp.comp continuous_neg).continuousOn.integrableOn_Icc.mono_set
            Set.Ioc_subset_Icc_self
        have heval : ∫ s in Set.Ioc (0 : ℝ) t, Real.exp (-s) ∂volume = erlangCDF 1 t := by
          rw [← intervalIntegral.integral_of_le (le_of_lt ht), erlangCDF_one (le_of_lt ht)]
          have hcomp := intervalIntegral.integral_comp_neg (f := Real.exp) (a := (0 : ℝ)) (b := t)
          rw [integral_exp] at hcomp
          simp only [neg_zero, Real.exp_zero] at hcomp
          linarith [hcomp]
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          (ae_of_all _ fun s => le_of_lt (Real.exp_pos _)), heval]
  | k + 2, _, t => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) => ℝ) 0
      have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (k + 2) => ℝ) 0
      have hm : Measurable ({g : Fin (k + 2) → ℝ | ∑ i : Fin (k + 2), g i ≤ t}.indicator (expWeight (k + 2))) :=
        (measurable_expWeight (k + 2)).indicator
          (measurableSet_le (Finset.measurable_sum _ fun i _ => measurable_pi_apply i) measurable_const)
      rw [← hmp.symm.lintegral_comp hm]
      have hm_comp : Measurable fun p : ℝ × (Fin (k + 1) → ℝ) =>
          {g : Fin (k + 2) → ℝ | ∑ i : Fin (k + 2), g i ≤ t}.indicator (expWeight (k + 2)) (e.symm p) :=
        hm.comp e.symm.measurable
      rw [Measure.volume_eq_prod, lintegral_prod _ hm_comp.aemeasurable]
      have hsplit : ∀ (s : ℝ) (u : Fin (k + 1) → ℝ),
          {g : Fin (k + 2) → ℝ | ∑ i : Fin (k + 2), g i ≤ t}.indicator (expWeight (k + 2))
            (e.symm (s, u)) =
          (Set.Ioo (0 : ℝ) t).indicator (fun s => ENNReal.ofReal (Real.exp (-s))) s *
            {u : Fin (k + 1) → ℝ | ∑ j : Fin (k + 1), u j ≤ t - s}.indicator (expWeight (k + 1)) u := by
        intro s u
        have hsum : ∑ i : Fin (k + 2), e.symm (s, u) i = s + ∑ j : Fin (k + 1), u j := by
          rw [Fin.sum_univ_succ]
          simp [e, MeasurableEquiv.piFinSuccAbove]
        by_cases hu : ∀ j : Fin (k + 1), 0 < u j
        · have hu_pos : 0 < ∑ j : Fin (k + 1), u j :=
            Finset.sum_pos (fun j _ => hu j) ⟨0, Finset.mem_univ _⟩
          have hu' : u ∈ Set.pi Set.univ fun _ : Fin (k + 1) => Set.Ioi (0 : ℝ) := fun j _ => hu j
          by_cases hs : 0 < s <;> by_cases hle : s + ∑ j : Fin (k + 1), u j ≤ t
          · have hst : s < t := by linarith
            have hall : e.symm (s, u) ∈ Set.pi Set.univ fun _ : Fin (k + 2) => Set.Ioi (0 : ℝ) := by
              intro i _
              refine Fin.cases ?_ ?_ i
              · simpa [e, MeasurableEquiv.piFinSuccAbove] using hs
              · intro j; simpa [e, MeasurableEquiv.piFinSuccAbove] using hu j
            have hle1 : e.symm (s, u) ∈ {g : Fin (k + 2) → ℝ | ∑ i : Fin (k + 2), g i ≤ t} := by
              simpa [hsum] using hle
            have hle2 : u ∈ {u : Fin (k + 1) → ℝ | ∑ j : Fin (k + 1), u j ≤ t - s} := by
              change ∑ j, u j ≤ t - s; linarith
            have hs_oo : s ∈ Set.Ioo (0 : ℝ) t := ⟨hs, hst⟩
            simp only [Set.indicator_of_mem hle1, Set.indicator_of_mem hs_oo,
              Set.indicator_of_mem hle2, expWeight, Set.indicator_of_mem hall,
              Set.indicator_of_mem hu', hsum, neg_add, Real.exp_add,
              ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _))]
          · have hnot1 : e.symm (s, u) ∉ {g : Fin (k + 2) → ℝ | ∑ i : Fin (k + 2), g i ≤ t} := by
              simpa [hsum] using hle
            have hnot2 : u ∉ {u : Fin (k + 1) → ℝ | ∑ j : Fin (k + 1), u j ≤ t - s} := by
              change ¬ (∑ j, u j ≤ t - s); linarith
            simp [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2]
          · have hnot1 : e.symm (s, u) ∉ Set.pi Set.univ fun _ : Fin (k + 2) => Set.Ioi (0 : ℝ) := by
              intro h; exact hs (by simpa [e, MeasurableEquiv.piFinSuccAbove] using h 0 (Set.mem_univ _))
            have hnot2 : s ∉ Set.Ioo (0 : ℝ) t := fun h => hs h.1
            simp [expWeight, Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2]
          · have hnot1 : e.symm (s, u) ∉ {g : Fin (k + 2) → ℝ | ∑ i : Fin (k + 2), g i ≤ t} := by
              simpa [hsum] using hle
            have hnot2 : s ∉ Set.Ioo (0 : ℝ) t := fun h => hs h.1
            simp [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2]
        · have hnot1 : e.symm (s, u) ∉ Set.pi Set.univ fun _ : Fin (k + 2) => Set.Ioi (0 : ℝ) := by
            intro h; apply hu; intro j
            simpa [e, MeasurableEquiv.piFinSuccAbove] using h j.succ (Set.mem_univ _)
          have hnotu : u ∉ Set.pi Set.univ fun _ : Fin (k + 1) => Set.Ioi (0 : ℝ) := fun h =>
            hu fun j => h j (Set.mem_univ _)
          have h01 : expWeight (k + 2) (e.symm (s, u)) = 0 := Set.indicator_of_notMem hnot1 _
          have h02 : expWeight (k + 1) u = 0 := Set.indicator_of_notMem hnotu _
          simp [Set.indicator, h01, h02]
      simp_rw [hsplit]
      have hinner : ∀ s : ℝ,
          ∫⁻ u : Fin (k + 1) → ℝ,
            (Set.Ioo (0 : ℝ) t).indicator (fun s => ENNReal.ofReal (Real.exp (-s))) s *
              {u : Fin (k + 1) → ℝ | ∑ j : Fin (k + 1), u j ≤ t - s}.indicator (expWeight (k + 1)) u
              ∂volume =
          (Set.Ioo (0 : ℝ) t).indicator
            (fun s => ENNReal.ofReal (Real.exp (-s) * erlangCDF (k + 1) (t - s))) s := by
        intro s
        rw [lintegral_const_mul _ ((measurable_expWeight (k + 1)).indicator
          (measurableSet_le (Finset.measurable_sum _ fun j _ => measurable_pi_apply j) measurable_const))]
        rw [lintegral_expWeight_sum_le (k + 1) (by omega) (t - s)]
        by_cases hs : s ∈ Set.Ioo (0 : ℝ) t
        · simp [Set.indicator_of_mem hs, ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _))]
        · simp [Set.indicator_of_notMem hs]
      simp_rw [hinner]
      rw [lintegral_indicator measurableSet_Ioo]
      by_cases ht : t ≤ 0
      · have hempty : Set.Ioo (0 : ℝ) t = ∅ := Set.Ioo_eq_empty_of_le ht
        simp [hempty, erlangCDF_of_nonpos (k + 2) ht]
      · push Not at ht
        have hint : IntegrableOn (fun s => Real.exp (-s) * erlangCDF (k + 1) (t - s))
            (Set.Ioo 0 t) volume := by
          have hcont : ContinuousOn (fun s => Real.exp (-s) *
              (1 - Real.exp (-(t - s)) * ∑ i ∈ Finset.range (k + 1), (t - s) ^ i / (i.factorial : ℝ)))
              (Set.Icc 0 t) := by fun_prop
          exact (hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun
            (fun s hs => by rw [erlangCDF_of_pos (k + 1) (sub_pos.mpr hs.2)]) measurableSet_Ioo
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          (ae_of_all _ fun s => mul_nonneg (le_of_lt (Real.exp_pos _)) (erlangCDF_nonneg _ _))]
        rw [integral_erlangCDF_step (k + 1) (by omega) (le_of_lt ht)]

/-- Splitting `expWeight m` across a subset `S ⊆ Fin m` and its complement. -/
lemma lintegral_expWeight_subset_factor {m : ℕ} (S : Finset (Fin m))
    (φ : (Fin S.card → ℝ) → ℝ≥0∞) (ψ : (Fin (m - S.card) → ℝ) → ℝ≥0∞)
    (hφ : Measurable φ) (hψ : Measurable ψ)
    (eS : {i : Fin m // i ∈ S} ≃ Fin S.card)
    (eC : {i : Fin m // i ∉ S} ≃ Fin (m - S.card)) :
    ∫⁻ g : Fin m → ℝ,
      φ (fun j => g (eS.symm j).1) * ψ (fun j => g (eC.symm j).1) * expWeight m g ∂volume =
    (∫⁻ u : Fin S.card → ℝ, φ u * expWeight S.card u ∂volume) *
      (∫⁻ v : Fin (m - S.card) → ℝ, ψ v * expWeight (m - S.card) v ∂volume) := by
  let pS : Fin m → Prop := fun i => decide (i ∈ S) = true
  let e1 := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m => ℝ) pS
  let eS' : {i : Fin m // pS i} ≃ Fin S.card :=
    (Equiv.subtypeEquivRight fun i => by simp [pS]).trans eS
  let eC' : {i : Fin m // ¬ pS i} ≃ Fin (m - S.card) :=
    (Equiv.subtypeEquivRight fun i => by simp [pS]).trans eC
  let e2 : ({i : Fin m // pS i} → ℝ) ≃ᵐ (Fin S.card → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ => ℝ) eS'
  let e3 : ({i : Fin m // ¬ pS i} → ℝ) ≃ᵐ (Fin (m - S.card) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ => ℝ) eC'
  let e : (Fin m → ℝ) ≃ᵐ (Fin S.card → ℝ) × (Fin (m - S.card) → ℝ) :=
    e1.trans (e2.prodCongr e3)
  have hmp1 := volume_preserving_piEquivPiSubtypeProd (fun _ : Fin m => ℝ) pS
  have hmp2 := volume_measurePreserving_piCongrLeft (fun _ : Fin S.card => ℝ) eS'
  have hmp3 := volume_measurePreserving_piCongrLeft (fun _ : Fin (m - S.card) => ℝ) eC'
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    (hmp2.prod hmp3).comp (by rwa [Measure.volume_eq_prod] at hmp1)
  have hm_all : Measurable (fun g : Fin m → ℝ =>
      φ (fun j => g (eS.symm j).1) * ψ (fun j => g (eC.symm j).1) * expWeight m g) := by
    have hm1 : Measurable (fun g : Fin m → ℝ => fun j : Fin S.card => g (eS.symm j).1) :=
      measurable_pi_iff.mpr fun j => measurable_pi_apply _
    have hm2 : Measurable (fun g : Fin m → ℝ => fun j : Fin (m - S.card) => g (eC.symm j).1) :=
      measurable_pi_iff.mpr fun j => measurable_pi_apply _
    exact ((hφ.comp hm1).mul (hψ.comp hm2)).mul (measurable_expWeight m)
  rw [← hmp.symm.lintegral_comp hm_all]
  have hsimp : ∀ p : (Fin S.card → ℝ) × (Fin (m - S.card) → ℝ),
      φ (fun j => e.symm p (eS.symm j).1) * ψ (fun j => e.symm p (eC.symm j).1) *
        expWeight m (e.symm p) =
      (φ p.1 * expWeight S.card p.1) * (ψ p.2 * expWeight (m - S.card) p.2) := by
    rintro ⟨u, v⟩
    have hu_eq : (fun j => e.symm (u, v) (eS.symm j).1) = u := by
      ext j
      have hmem : pS (eS.symm j).1 := by simp [pS, (eS.symm j).2]
      change e1.symm (e2.symm u, e3.symm v) (eS.symm j).1 = u j
      have h1 : e1.symm (e2.symm u, e3.symm v) (eS.symm j).1 = e2.symm u ⟨(eS.symm j).1, hmem⟩ := by
        simp [e1, MeasurableEquiv.piEquivPiSubtypeProd, hmem]
      rw [h1]
      change u (eS (eS.symm j)) = u j
      rw [eS.apply_symm_apply]
    have hv_eq : (fun j => e.symm (u, v) (eC.symm j).1) = v := by
      ext j
      have hmem : ¬ pS (eC.symm j).1 := by simp [pS, (eC.symm j).2]
      change e1.symm (e2.symm u, e3.symm v) (eC.symm j).1 = v j
      have h1 : e1.symm (e2.symm u, e3.symm v) (eC.symm j).1 = e3.symm v ⟨(eC.symm j).1, hmem⟩ := by
        simp [e1, MeasurableEquiv.piEquivPiSubtypeProd, hmem]
      rw [h1]
      change v (eC (eC.symm j)) = v j
      rw [eC.apply_symm_apply]
    have hsum : ∑ i : Fin m, e.symm (u, v) i = (∑ j : Fin S.card, u j) + ∑ j : Fin (m - S.card), v j := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ S)]
      congr 1
      · refine Finset.sum_bij (fun i hi => eS ⟨i, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun i₁ hi₁ i₂ hi₂ heq => congrArg Subtype.val (eS.injective heq))
          (fun j _ => ⟨(eS.symm j).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eS.symm j).2⟩, by simp⟩)
          (fun i hi => ?_)
        have hiS : i ∈ S := (Finset.mem_filter.mp hi).2
        have h1 := congrFun hu_eq (eS ⟨i, hiS⟩)
        simpa using h1
      · refine Finset.sum_bij (fun i hi => eC ⟨i, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun i₁ hi₁ i₂ hi₂ heq => congrArg Subtype.val (eC.injective heq))
          (fun j _ => ⟨(eC.symm j).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eC.symm j).2⟩, by simp⟩)
          (fun i hi => ?_)
        have hiC : i ∉ S := (Finset.mem_filter.mp hi).2
        have h1 := congrFun hv_eq (eC ⟨i, hiC⟩)
        simpa using h1
    have hmem_iff : e.symm (u, v) ∈ Set.pi Set.univ (fun _ : Fin m => Set.Ioi (0 : ℝ)) ↔
        u ∈ Set.pi Set.univ (fun _ : Fin S.card => Set.Ioi (0 : ℝ)) ∧
        v ∈ Set.pi Set.univ (fun _ : Fin (m - S.card) => Set.Ioi (0 : ℝ)) := by
      constructor
      · intro h
        refine ⟨fun j _ => ?_, fun j _ => ?_⟩
        · have := h (eS.symm j).1 (Set.mem_univ _)
          rwa [show e.symm (u, v) (eS.symm j).1 = u j from congrFun hu_eq j] at this
        · have := h (eC.symm j).1 (Set.mem_univ _)
          rwa [show e.symm (u, v) (eC.symm j).1 = v j from congrFun hv_eq j] at this
      · rintro ⟨hu', hv'⟩ i _
        by_cases hi : i ∈ S
        · have h1 : e.symm (u, v) i = u (eS ⟨i, hi⟩) := by
            simpa using congrFun hu_eq (eS ⟨i, hi⟩)
          rw [h1]
          exact hu' (eS ⟨i, hi⟩) (Set.mem_univ _)
        · have h1 : e.symm (u, v) i = v (eC ⟨i, hi⟩) := by
            simpa using congrFun hv_eq (eC ⟨i, hi⟩)
          rw [h1]
          exact hv' (eC ⟨i, hi⟩) (Set.mem_univ _)
    rw [hu_eq, hv_eq]
    by_cases hpos : u ∈ Set.pi Set.univ (fun _ : Fin S.card => Set.Ioi (0 : ℝ)) ∧
        v ∈ Set.pi Set.univ (fun _ : Fin (m - S.card) => Set.Ioi (0 : ℝ))
    · have hall : e.symm (u, v) ∈ Set.pi Set.univ (fun _ : Fin m => Set.Ioi (0 : ℝ)) :=
        hmem_iff.mpr hpos
      simp only [expWeight, Set.indicator_of_mem hall, Set.indicator_of_mem hpos.1,
        Set.indicator_of_mem hpos.2, hsum, neg_add, Real.exp_add,
        ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _))]
      ring
    · have hnot : e.symm (u, v) ∉ Set.pi Set.univ (fun _ : Fin m => Set.Ioi (0 : ℝ)) :=
        fun h => hpos (hmem_iff.mp h)
      simp only [expWeight, Set.indicator_of_notMem hnot, mul_zero]
      by_cases hu' : u ∈ Set.pi Set.univ (fun _ : Fin S.card => Set.Ioi (0 : ℝ))
      · have hv' : v ∉ Set.pi Set.univ (fun _ : Fin (m - S.card) => Set.Ioi (0 : ℝ)) :=
          fun h => hpos ⟨hu', h⟩
        simp [Set.indicator_of_notMem hv']
      · simp [Set.indicator_of_notMem hu']
  simp_rw [hsimp]
  have hm_prod : Measurable fun p : (Fin S.card → ℝ) × (Fin (m - S.card) → ℝ) =>
      (φ p.1 * expWeight S.card p.1) * (ψ p.2 * expWeight (m - S.card) p.2) :=
    ((hφ.mul (measurable_expWeight S.card)).comp measurable_fst).mul
      ((hψ.mul (measurable_expWeight (m - S.card))).comp measurable_snd)
  rw [lintegral_prod _ hm_prod.aemeasurable]
  have hinner : ∀ u : Fin S.card → ℝ,
      ∫⁻ v : Fin (m - S.card) → ℝ,
        (φ u * expWeight S.card u) * (ψ v * expWeight (m - S.card) v) ∂volume =
      (φ u * expWeight S.card u) *
        ∫⁻ v : Fin (m - S.card) → ℝ, ψ v * expWeight (m - S.card) v ∂volume := fun u =>
    lintegral_const_mul _ (hψ.mul (measurable_expWeight (m - S.card)))
  simp_rw [hinner]
  exact lintegral_mul_const _ (hφ.mul (measurable_expWeight S.card))

lemma lintegral_expWeight_subset_sum_le {m : ℕ} {S : Finset (Fin m)} (hS : S.Nonempty) (t : ℝ) :
    ∫⁻ g : Fin m → ℝ, {g | ∑ i ∈ S, g i ≤ t}.indicator (expWeight m) g ∂volume =
      ENNReal.ofReal (erlangCDF S.card t) := by
  have hcardC : Fintype.card {i : Fin m // i ∉ S} = m - S.card := by
    have h1 : Fintype.card {i : Fin m // i ∉ S} = (Finset.univ.filter (fun i : Fin m => i ∉ S)).card :=
      Fintype.card_subtype _
    have h2 : (Finset.univ.filter (fun i : Fin m => i ∉ S)).card = (Finset.univ \ S).card := by
      congr 1; ext i; simp
    rw [h1, h2, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
  let eS : {i : Fin m // i ∈ S} ≃ Fin S.card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let eC : {i : Fin m // i ∉ S} ≃ Fin (m - S.card) :=
    Fintype.equivFinOfCardEq hcardC
  let φ : (Fin S.card → ℝ) → ℝ≥0∞ :=
    {u : Fin S.card → ℝ | ∑ j : Fin S.card, u j ≤ t}.indicator (fun _ => 1)
  have hφ : Measurable φ := measurable_const.indicator
    (measurableSet_le (Finset.measurable_sum _ fun j _ => measurable_pi_apply j) measurable_const)
  have hfac := lintegral_expWeight_subset_factor S φ (fun _ => 1) hφ measurable_const eS eC
  have hlhs : ∀ g : Fin m → ℝ,
      φ (fun j => g (eS.symm j).1) * 1 * expWeight m g =
        {g : Fin m → ℝ | ∑ i ∈ S, g i ≤ t}.indicator (expWeight m) g := by
    intro g
    have hsum : ∑ j : Fin S.card, g (eS.symm j).1 = ∑ i ∈ S, g i := by
      refine Finset.sum_bij (fun j _ => (eS.symm j).1) (fun j _ => (eS.symm j).2)
        (fun j₁ _ j₂ _ heq => eS.symm.injective (Subtype.ext heq))
        (fun i hi => ⟨eS ⟨i, hi⟩, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
    by_cases hle : ∑ i ∈ S, g i ≤ t
    · have hle0 : g ∈ {g : Fin m → ℝ | ∑ i ∈ S, g i ≤ t} := hle
      have hle' : (fun j => g (eS.symm j).1) ∈ {u : Fin S.card → ℝ | ∑ j, u j ≤ t} := by
        simpa [hsum] using hle
      simp only [φ, Set.indicator_of_mem hle0, Set.indicator_of_mem hle', one_mul]
    · have hle0 : g ∉ {g : Fin m → ℝ | ∑ i ∈ S, g i ≤ t} := hle
      have hle' : (fun j => g (eS.symm j).1) ∉ {u : Fin S.card → ℝ | ∑ j, u j ≤ t} := by
        simpa [hsum] using hle
      simp only [φ, Set.indicator_of_notMem hle0, Set.indicator_of_notMem hle', zero_mul]
  have hrhs1 : ∀ u : Fin S.card → ℝ,
      φ u * expWeight S.card u =
        {u : Fin S.card → ℝ | ∑ j : Fin S.card, u j ≤ t}.indicator (expWeight S.card) u := by
    intro u
    by_cases h : ∑ j, u j ≤ t
    · have h' : u ∈ {u : Fin S.card → ℝ | ∑ j : Fin S.card, u j ≤ t} := h
      simp only [φ, Set.indicator_of_mem h', one_mul]
    · have h' : u ∉ {u : Fin S.card → ℝ | ∑ j : Fin S.card, u j ≤ t} := h
      simp only [φ, Set.indicator_of_notMem h', zero_mul]
  simp_rw [hlhs, hrhs1, one_mul] at hfac
  rw [hfac, lintegral_expWeight (m - S.card), mul_one,
    lintegral_expWeight_sum_le S.card (Finset.card_pos.mpr hS) t]

lemma lintegral_expWeight_subset_sum_ge {m : ℕ} {S : Finset (Fin m)} (hS : S.Nonempty) (t : ℝ) :
    ∫⁻ g : Fin m → ℝ, {g | t ≤ ∑ i ∈ S, g i}.indicator (expWeight m) g ∂volume =
      ENNReal.ofReal (1 - erlangCDF S.card t) := by
  let A : Set (Fin m → ℝ) := {g | ∑ i ∈ S, g i ≤ t}
  let B : Set (Fin m → ℝ) := {g | t < ∑ i ∈ S, g i}
  let C : Set (Fin m → ℝ) := {g | t ≤ ∑ i ∈ S, g i}
  have hA : MeasurableSet A :=
    measurableSet_le (Finset.measurable_sum S fun i _ => measurable_pi_apply i) measurable_const
  have hB : MeasurableSet B :=
    measurableSet_lt measurable_const (Finset.measurable_sum S fun i _ => measurable_pi_apply i)
  have hBC_ae : C.indicator (expWeight m) =ᵐ[volume] B.indicator (expWeight m) := by
    have hdiff_zero : volume {g : Fin m → ℝ | ∑ i ∈ S, g i = t} = 0 := volume_sum_eq_zero hS t
    filter_upwards [compl_mem_ae_iff.mpr hdiff_zero] with g hg
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hg
    by_cases hlt : t < ∑ i ∈ S, g i
    · have hBmem : g ∈ B := hlt
      have hCmem : g ∈ C := le_of_lt hlt
      simp only [Set.indicator_of_mem hBmem, Set.indicator_of_mem hCmem]
    · have hBnot : g ∉ B := hlt
      have hCnot : g ∉ C := fun h => hlt (lt_of_le_of_ne h (Ne.symm hg))
      simp only [Set.indicator_of_notMem hBnot, Set.indicator_of_notMem hCnot]
  rw [lintegral_congr_ae hBC_ae]
  have hsum : ∫⁻ g, A.indicator (expWeight m) g ∂volume +
      ∫⁻ g, B.indicator (expWeight m) g ∂volume = 1 := by
    rw [← lintegral_add_left ((measurable_expWeight m).indicator hA)]
    have hpt : ∀ g : Fin m → ℝ,
        A.indicator (expWeight m) g + B.indicator (expWeight m) g = expWeight m g := by
      intro g
      by_cases hle : ∑ i ∈ S, g i ≤ t
      · have hAmem : g ∈ A := hle
        have hBnot : g ∉ B := not_lt.mpr hle
        simp only [Set.indicator_of_mem hAmem, Set.indicator_of_notMem hBnot, add_zero]
      · have hAnot : g ∉ A := hle
        have hBmem : g ∈ B := lt_of_not_ge hle
        simp only [Set.indicator_of_notMem hAnot, Set.indicator_of_mem hBmem, zero_add]
    simp_rw [hpt]
    exact lintegral_expWeight m
  have hAval := lintegral_expWeight_subset_sum_le hS t
  rw [hAval] at hsum
  have hfin : ENNReal.ofReal (erlangCDF S.card t) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsub : (ENNReal.ofReal (erlangCDF S.card t) + ∫⁻ g, B.indicator (expWeight m) g ∂volume) -
      ENNReal.ofReal (erlangCDF S.card t) = 1 - ENNReal.ofReal (erlangCDF S.card t) :=
    congrArg (fun x => x - ENNReal.ofReal (erlangCDF S.card t)) hsum
  rw [ENNReal.add_sub_cancel_left hfin] at hsub
  rw [hsub, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (erlangCDF_nonneg _ _)]

lemma lintegral_expWeight_disjoint_subsets_le {m : ℕ} {S₁ S₂ : Finset (Fin m)}
    (hdisj : Disjoint S₁ S₂) (h1 : S₁.Nonempty) (h2 : S₂.Nonempty) (t₁ t₂ : ℝ) :
    ∫⁻ g : Fin m → ℝ,
      ({g | ∑ i ∈ S₁, g i ≤ t₁} ∩ {g | ∑ i ∈ S₂, g i ≤ t₂}).indicator (expWeight m) g ∂volume =
      ENNReal.ofReal (erlangCDF S₁.card t₁ * erlangCDF S₂.card t₂) := by
  have hcardC : Fintype.card {i : Fin m // i ∉ S₁} = m - S₁.card := by
    have h1' : Fintype.card {i : Fin m // i ∉ S₁} = (Finset.univ.filter (fun i : Fin m => i ∉ S₁)).card :=
      Fintype.card_subtype _
    have h2' : (Finset.univ.filter (fun i : Fin m => i ∉ S₁)).card = (Finset.univ \ S₁).card := by
      congr 1; ext i; simp
    rw [h1', h2', Finset.card_sdiff_of_subset (Finset.subset_univ S₁), Finset.card_univ, Fintype.card_fin]
  let eS : {i : Fin m // i ∈ S₁} ≃ Fin S₁.card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe S₁)
  let eC : {i : Fin m // i ∉ S₁} ≃ Fin (m - S₁.card) :=
    Fintype.equivFinOfCardEq hcardC
  let T₂ : Finset (Fin (m - S₁.card)) :=
    Finset.univ.filter fun j => (eC.symm j).1 ∈ S₂
  have hT₂_card : T₂.card = S₂.card := by
    refine Finset.card_bij (fun j _ => (eC.symm j).1)
      (fun j hj => (Finset.mem_filter.mp hj).2)
      (fun j₁ _ j₂ _ heq => eC.symm.injective (Subtype.ext heq))
      (fun i hi => ?_)
    have hinot : i ∉ S₁ := Finset.disjoint_right.mp hdisj hi
    exact ⟨eC ⟨i, hinot⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hi⟩, by simp⟩
  have hT₂_ne : T₂.Nonempty := Finset.card_pos.mp (hT₂_card.symm ▸ Finset.card_pos.mpr h2)
  let φ : (Fin S₁.card → ℝ) → ℝ≥0∞ :=
    {u : Fin S₁.card → ℝ | ∑ j : Fin S₁.card, u j ≤ t₁}.indicator (fun _ => 1)
  let ψ : (Fin (m - S₁.card) → ℝ) → ℝ≥0∞ :=
    {v : Fin (m - S₁.card) → ℝ | ∑ j ∈ T₂, v j ≤ t₂}.indicator (fun _ => 1)
  have hφ : Measurable φ := measurable_const.indicator
    (measurableSet_le (Finset.measurable_sum _ fun j _ => measurable_pi_apply j) measurable_const)
  have hψ : Measurable ψ := measurable_const.indicator
    (measurableSet_le (Finset.measurable_sum T₂ fun j _ => measurable_pi_apply j) measurable_const)
  have hfac := lintegral_expWeight_subset_factor S₁ φ ψ hφ hψ eS eC
  have hlhs : ∀ g : Fin m → ℝ,
      φ (fun j => g (eS.symm j).1) * ψ (fun j => g (eC.symm j).1) * expWeight m g =
        ({g : Fin m → ℝ | ∑ i ∈ S₁, g i ≤ t₁} ∩ {g | ∑ i ∈ S₂, g i ≤ t₂}).indicator
          (expWeight m) g := by
    intro g
    have hs1 : ∑ j : Fin S₁.card, g (eS.symm j).1 = ∑ i ∈ S₁, g i :=
      Finset.sum_bij (fun j _ => (eS.symm j).1) (fun j _ => (eS.symm j).2)
        (fun j₁ _ j₂ _ heq => eS.symm.injective (Subtype.ext heq))
        (fun i hi => ⟨eS ⟨i, hi⟩, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
    have hs2 : ∑ j ∈ T₂, g (eC.symm j).1 = ∑ i ∈ S₂, g i :=
      Finset.sum_bij (fun j _ => (eC.symm j).1)
        (fun j hj => (Finset.mem_filter.mp hj).2)
        (fun j₁ _ j₂ _ heq => eC.symm.injective (Subtype.ext heq))
        (fun i hi => ⟨eC ⟨i, Finset.disjoint_right.mp hdisj hi⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hi⟩, by simp⟩)
        (fun _ _ => rfl)
    by_cases hA : ∑ i ∈ S₁, g i ≤ t₁ <;> by_cases hB : ∑ i ∈ S₂, g i ≤ t₂
    · have hA' : (fun j => g (eS.symm j).1) ∈ {u : Fin S₁.card → ℝ | ∑ j, u j ≤ t₁} := by
        simpa [hs1] using hA
      have hB' : (fun j => g (eC.symm j).1) ∈ {v : Fin (m - S₁.card) → ℝ | ∑ j ∈ T₂, v j ≤ t₂} := by
        simpa [hs2] using hB
      have hAB : g ∈ {g : Fin m → ℝ | ∑ i ∈ S₁, g i ≤ t₁} ∩ {g | ∑ i ∈ S₂, g i ≤ t₂} := ⟨hA, hB⟩
      simp [φ, ψ, Set.indicator_of_mem hA', Set.indicator_of_mem hB', Set.indicator_of_mem hAB]
    · have hB' : (fun j => g (eC.symm j).1) ∉ {v : Fin (m - S₁.card) → ℝ | ∑ j ∈ T₂, v j ≤ t₂} := by
        simpa [hs2] using hB
      have hAB : g ∉ {g : Fin m → ℝ | ∑ i ∈ S₁, g i ≤ t₁} ∩ {g | ∑ i ∈ S₂, g i ≤ t₂} :=
        fun h => hB h.2
      simp [φ, ψ, Set.indicator_of_notMem hB', Set.indicator_of_notMem hAB]
    · have hA' : (fun j => g (eS.symm j).1) ∉ {u : Fin S₁.card → ℝ | ∑ j, u j ≤ t₁} := by
        simpa [hs1] using hA
      have hAB : g ∉ {g : Fin m → ℝ | ∑ i ∈ S₁, g i ≤ t₁} ∩ {g | ∑ i ∈ S₂, g i ≤ t₂} :=
        fun h => hA h.1
      simp [φ, ψ, Set.indicator_of_notMem hA', Set.indicator_of_notMem hAB]
    · have hA' : (fun j => g (eS.symm j).1) ∉ {u : Fin S₁.card → ℝ | ∑ j, u j ≤ t₁} := by
        simpa [hs1] using hA
      have hAB : g ∉ {g : Fin m → ℝ | ∑ i ∈ S₁, g i ≤ t₁} ∩ {g | ∑ i ∈ S₂, g i ≤ t₂} :=
        fun h => hA h.1
      simp [φ, ψ, Set.indicator_of_notMem hA', Set.indicator_of_notMem hAB]
  have hr1 : ∀ u : Fin S₁.card → ℝ,
      φ u * expWeight S₁.card u =
        {u : Fin S₁.card → ℝ | ∑ j : Fin S₁.card, u j ≤ t₁}.indicator (expWeight S₁.card) u := by
    intro u; by_cases h : ∑ j, u j ≤ t₁ <;> simp [φ, h]
  have hr2 : ∀ v : Fin (m - S₁.card) → ℝ,
      ψ v * expWeight (m - S₁.card) v =
        {v : Fin (m - S₁.card) → ℝ | ∑ j ∈ T₂, v j ≤ t₂}.indicator (expWeight (m - S₁.card)) v := by
    intro v; by_cases h : ∑ j ∈ T₂, v j ≤ t₂ <;> simp [ψ, h]
  simp_rw [hlhs, hr1, hr2] at hfac
  rw [hfac, lintegral_expWeight_sum_le S₁.card (Finset.card_pos.mpr h1) t₁,
    lintegral_expWeight_subset_sum_le hT₂_ne t₂, hT₂_card,
    ← ENNReal.ofReal_mul (erlangCDF_nonneg _ _)]

/-!
## Part 2: Measure-Preserving Cumulative Sum, Unpinned and Pinned Cones
-/

/-- Cumulative-sum bijection `(g_0, ..., g_{m-1}) ↦ (g_0, g_0 + g_1, ...)` on `Fin m → ℝ`. -/
def cumSumMeasEquiv (m : ℕ) : (Fin m → ℝ) ≃ᵐ (Fin m → ℝ) where
  toFun g k := ∑ i ∈ Finset.univ.filter (fun i : Fin m => i ≤ k), g i
  invFun w k := if h : k.val = 0 then w k else w k - w ⟨k.val - 1, by omega⟩
  left_inv g := by
    ext k
    by_cases hk : k.val = 0
    · simp only [hk, ↓reduceDIte]
      have hflt : Finset.univ.filter (fun i : Fin m => i ≤ k) = {k} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.le_def,
          Fin.ext_iff]
        omega
      rw [hflt, Finset.sum_singleton]
    · simp only [hk, ↓reduceDIte]
      let prev : Fin m := ⟨k.val - 1, by omega⟩
      have hflt : Finset.univ.filter (fun i : Fin m => i ≤ k) =
          insert k (Finset.univ.filter (fun i : Fin m => i ≤ prev)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.le_def, Fin.ext_iff, prev]
        omega
      have hnotmem : k ∉ Finset.univ.filter (fun i : Fin m => i ≤ prev) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, prev]
        omega
      rw [hflt, Finset.sum_insert hnotmem]
      ring
  right_inv w := by
    ext k
    induction hk : k.val using Nat.strong_induction_on generalizing k with
    | ind n ih =>
        dsimp only
        cases n with
        | zero =>
            have hflt : Finset.univ.filter (fun i : Fin m => i ≤ k) = {k} := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                Fin.le_def, Fin.ext_iff]
              omega
            rw [hflt, Finset.sum_singleton]
            simp [hk]
        | succ r =>
            let prev : Fin m := ⟨r, by omega⟩
            have hflt : Finset.univ.filter (fun i : Fin m => i ≤ k) =
                insert k (Finset.univ.filter (fun i : Fin m => i ≤ prev)) := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.le_def, Fin.ext_iff, prev]
              omega
            have hnotmem : k ∉ Finset.univ.filter (fun i : Fin m => i ≤ prev) := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, prev]
              omega
            rw [hflt, Finset.sum_insert hnotmem]
            have hih : ∑ i ∈ Finset.univ.filter (fun i : Fin m => i ≤ prev),
                (if h : i.val = 0 then w i else w i - w ⟨i.val - 1, by omega⟩) = w prev :=
              ih r (by omega) prev rfl
            rw [hih]
            have hk_ne : k.val ≠ 0 := by omega
            simp only [hk_ne, ↓reduceDIte]
            have hprev_eq : (⟨k.val - 1, by omega⟩ : Fin m) = prev := by
              ext; dsimp [prev]; omega
            rw [hprev_eq]
            ring
  measurable_toFun := by
    refine measurable_pi_iff.mpr fun k => ?_
    change Measurable fun g : Fin m → ℝ =>
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => i ≤ k), g i
    exact Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun k => ?_
    change Measurable fun w : Fin m → ℝ =>
      if h : k.val = 0 then w k else w k - w ⟨k.val - 1, by omega⟩
    by_cases hk : k.val = 0
    · simp only [hk, ↓reduceDIte]
      exact (measurable_pi_apply k : Measurable fun w : Fin m → ℝ => w k)
    · simp only [hk, ↓reduceDIte]
      exact (measurable_pi_apply k : Measurable fun w : Fin m → ℝ => w k).sub
        (measurable_pi_apply (⟨k.val - 1, by omega⟩ : Fin m) :
          Measurable fun w : Fin m → ℝ => w ⟨k.val - 1, by omega⟩)

/-- A shear `(s, u) ↦ (s, u + c s)` on `ℝ × (Fin m → ℝ)` preserves product Lebesgue measure. -/
private lemma measurePreserving_shear {m : ℕ} (c : ℝ → (Fin m → ℝ)) (hc : Measurable c) :
    MeasurePreserving (fun p : ℝ × (Fin m → ℝ) => (p.1, p.2 + c p.1))
      (volume.prod volume) (volume.prod volume) := by
  have hm : Measurable (fun p : ℝ × (Fin m → ℝ) => (p.1, p.2 + c p.1)) :=
    measurable_fst.prodMk (measurable_snd.add (hc.comp measurable_fst))
  refine ⟨hm, ?_⟩
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hm hs, Measure.prod_apply (hs.preimage hm), Measure.prod_apply hs]
  refine lintegral_congr fun r => ?_
  have hmp_add := measurePreserving_add_right (volume : Measure (Fin m → ℝ)) (c r)
  have hmeas_sec : MeasurableSet (Prod.mk r ⁻¹' s) :=
    hs.preimage (measurable_const.prodMk measurable_id)
  have hpre : (fun u : Fin m → ℝ => u + c r) ⁻¹' (Prod.mk r ⁻¹' s) =
      Prod.mk r ⁻¹' ((fun p : ℝ × (Fin m → ℝ) => (p.1, p.2 + c p.1)) ⁻¹' s) := by
    ext u; rfl
  rw [← hpre, hmp_add.measure_preimage hmeas_sec.nullMeasurableSet]

lemma measurePreserving_cumSumMeasEquiv :
    ∀ m : ℕ, MeasurePreserving (cumSumMeasEquiv m) volume volume
  | 0 => by
      refine ⟨(cumSumMeasEquiv 0).measurable, ?_⟩
      have hvol : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac 0 :=
        Measure.volume_pi_eq_dirac 0
      rw [hvol]
      refine Measure.ext fun s hs => ?_
      rw [Measure.map_apply (cumSumMeasEquiv 0).measurable hs,
        Measure.dirac_apply' _ (hs.preimage (cumSumMeasEquiv 0).measurable),
        Measure.dirac_apply' _ hs]
      have h0 : cumSumMeasEquiv 0 ![] = ![] := Subsingleton.elim _ _
      by_cases hmem : (![] : Fin 0 → ℝ) ∈ s
      · have hpre : (![] : Fin 0 → ℝ) ∈ (cumSumMeasEquiv 0) ⁻¹' s := by
          change cumSumMeasEquiv 0 ![] ∈ s; rwa [h0]
        simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hpre]
      · have hpre : (![] : Fin 0 → ℝ) ∉ (cumSumMeasEquiv 0) ⁻¹' s := by
          change cumSumMeasEquiv 0 ![] ∉ s; rwa [h0]
        simp [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hpre]
  | m + 1 => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
      have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
      have hmp' : MeasurePreserving e volume (volume.prod volume) := by
        rwa [Measure.volume_eq_prod] at hmp
      have h1 : MeasurePreserving (fun p : ℝ × (Fin m → ℝ) => (p.1, cumSumMeasEquiv m p.2))
          (volume.prod volume) (volume.prod volume) :=
        (MeasurePreserving.id volume).prod (measurePreserving_cumSumMeasEquiv m)
      have h2 := measurePreserving_shear (m := m) (fun s _ => s)
        (measurable_pi_iff.mpr fun _ => measurable_id)
      have hcomp : MeasurePreserving
          (fun g : Fin (m + 1) → ℝ =>
            e.symm ((fun p : ℝ × (Fin m → ℝ) => (p.1, p.2 + fun _ => p.1))
              ((e g).1, cumSumMeasEquiv m (e g).2)))
          volume volume :=
        hmp'.symm.comp (h2.comp (h1.comp hmp'))
      have heq : (fun g : Fin (m + 1) → ℝ =>
            e.symm ((fun p : ℝ × (Fin m → ℝ) => (p.1, p.2 + fun _ => p.1))
              ((e g).1, cumSumMeasEquiv m (e g).2))) = cumSumMeasEquiv (m + 1) := by
        ext g k
        refine Fin.cases ?_ ?_ k
        · have hflt : Finset.univ.filter (fun i : Fin (m + 1) => i ≤ 0) = {0} := by
            ext i; simp
          simp only [cumSumMeasEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
          rw [hflt, Finset.sum_singleton]
          simp [e, MeasurableEquiv.piFinSuccAbove]
        · intro j
          have h1' : e.symm ((e g).1, cumSumMeasEquiv m (e g).2 + fun _ => (e g).1) j.succ =
              cumSumMeasEquiv m (e g).2 j + (e g).1 := by
            simp [e, MeasurableEquiv.piFinSuccAbove]
          rw [h1']
          simp only [cumSumMeasEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
          have he1 : (e g).1 = g 0 := by simp [e, MeasurableEquiv.piFinSuccAbove]
          have he2 : ∀ i : Fin m, (e g).2 i = g i.succ := fun _ => by
            simp [e, MeasurableEquiv.piFinSuccAbove, Fin.tail]
          simp_rw [he1, he2]
          have hflt : Finset.univ.filter (fun i : Fin (m + 1) => i ≤ j.succ) =
              insert 0 ((Finset.univ.filter (fun i : Fin m => i ≤ j)).map
                ⟨Fin.succ, Fin.succ_injective m⟩) := by
            ext i
            refine Fin.cases ?_ ?_ i
            · simp
            · intro i'
              simp [Fin.succ_le_succ_iff]
          rw [hflt, Finset.sum_insert (by simp), Finset.sum_map, add_comm]
          rfl
      rwa [heq] at hcomp

/-- Unpinned exponential-spacing cone on `Option P → ℝ` (`none` = ceiling `R`, `some x` = `Z_x`). -/
def UnpinnedCone (P : Type*) [PartialOrder P] : Set (Option P → ℝ) :=
  {w | (∀ x : P, 0 ≤ w (some x) ∧ w (some x) ≤ w none) ∧
       (∀ x y : P, x ≤ y → w (some x) ≤ w (some y))}

lemma measurableSet_unpinnedCone (P : Type*) [Fintype P] [PartialOrder P] :
    MeasurableSet (UnpinnedCone P) := by
  have h1 : MeasurableSet {w : Option P → ℝ | ∀ x : P, 0 ≤ w (some x) ∧ w (some x) ≤ w none} := by
    have heq : {w : Option P → ℝ | ∀ x : P, 0 ≤ w (some x) ∧ w (some x) ≤ w none} =
        ⋂ x : P, ({w | 0 ≤ w (some x)} ∩ {w | w (some x) ≤ w none}) := by
      ext w; simp
    rw [heq]
    exact MeasurableSet.iInter fun x =>
      (measurableSet_le measurable_const (measurable_pi_apply _)).inter
        (measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _))
  have h2 : MeasurableSet {w : Option P → ℝ | ∀ x y : P, x ≤ y → w (some x) ≤ w (some y)} := by
    have heq : {w : Option P → ℝ | ∀ x y : P, x ≤ y → w (some x) ≤ w (some y)} =
        ⋂ x : P, ⋂ y : P, ⋂ (_ : x ≤ y), {w | w (some x) ≤ w (some y)} := by
      ext w; simp
    rw [heq]
    exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun y =>
      MeasurableSet.iInter fun _ =>
        measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)
  exact h1.inter h2

/-- Unpinned exponential spacing density `1_{UnpinnedCone P}(w) * exp(-w none)`. -/
noncomputable def unpinnedDensity (P : Type*) [PartialOrder P] (w : Option P → ℝ) : ℝ≥0∞ :=
  (UnpinnedCone P).indicator (fun w => ENNReal.ofReal (Real.exp (-w none))) w

lemma measurable_unpinnedDensity (P : Type*) [Fintype P] [PartialOrder P] :
    Measurable (unpinnedDensity P) :=
  (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_pi_apply none).neg)).indicator
    (measurableSet_unpinnedCone P)

lemma unpinnedCone_sublattice {P : Type*} [PartialOrder P] {w w' : Option P → ℝ}
    (hw : w ∈ UnpinnedCone P) (hw' : w' ∈ UnpinnedCone P) :
    w ⊓ w' ∈ UnpinnedCone P ∧ w ⊔ w' ∈ UnpinnedCone P := by
  refine ⟨⟨fun x => ⟨le_min (hw.1 x).1 (hw'.1 x).1, min_le_min (hw.1 x).2 (hw'.1 x).2⟩,
      fun x y hxy => min_le_min (hw.2 x y hxy) (hw'.2 x y hxy)⟩,
    ⟨fun x => ⟨le_trans (hw.1 x).1 (le_max_left _ _), max_le_max (hw.1 x).2 (hw'.1 x).2⟩,
      fun x y hxy => max_le_max (hw.2 x y hxy) (hw'.2 x y hxy)⟩⟩

lemma unpinnedDensity_logSupermodular {P : Type*} [PartialOrder P] (w w' : Option P → ℝ) :
    unpinnedDensity P w * unpinnedDensity P w' ≤
      unpinnedDensity P (w ⊓ w') * unpinnedDensity P (w ⊔ w') := by
  by_cases hw : w ∈ UnpinnedCone P <;> by_cases hw' : w' ∈ UnpinnedCone P
  · obtain ⟨hinf, hsup⟩ := unpinnedCone_sublattice hw hw'
    simp only [unpinnedDensity, Set.indicator_of_mem hw, Set.indicator_of_mem hw',
      Set.indicator_of_mem hinf, Set.indicator_of_mem hsup]
    rw [← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _)),
      ← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _)),
      ← Real.exp_add, ← Real.exp_add]
    have heq : -w none + -w' none = -(w ⊓ w') none + -(w ⊔ w') none := by
      simp only [Pi.inf_apply, Pi.sup_apply]
      linarith [min_add_max (w none) (w' none)]
    rw [heq]
  · simp [unpinnedDensity, Set.indicator_of_notMem hw']
  · simp [unpinnedDensity, Set.indicator_of_notMem hw]
  · simp [unpinnedDensity, Set.indicator_of_notMem hw]

/-- Bijection `Fin (card P + 1) ≃ Option P` induced by a linear extension `f : LinExt P`. -/
def linExtOptionEquiv {P : Type*} [Fintype P] [PartialOrder P] (f : LinExt P) :
    Fin (Fintype.card P + 1) ≃ Option P where
  toFun k := if hk : k.val < Fintype.card P then some (f.1.symm ⟨k.val, hk⟩) else none
  invFun
    | some x => (f.1 x).castSucc
    | none => Fin.last (Fintype.card P)
  left_inv k := by
    by_cases hk : k.val < Fintype.card P
    · simp only [hk, ↓reduceDIte, Equiv.apply_symm_apply]
      ext; rfl
    · simp only [hk, ↓reduceDIte]
      ext; dsimp [Fin.last]; omega
  right_inv
    | some x => by
        simp only [Fin.val_castSucc, (f.1 x).isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
    | none => by
        simp [Fin.last]

/-- Measure-preserving map from `n + 1` gaps to `(Z, R) : Option P → ℝ` for a fixed `f : LinExt P`. -/
def unpinnedMap {P : Type*} [Fintype P] [PartialOrder P] (f : LinExt P) :
    (Fin (Fintype.card P + 1) → ℝ) ≃ᵐ (Option P → ℝ) :=
  (cumSumMeasEquiv (Fintype.card P + 1)).trans
    (MeasurableEquiv.piCongrLeft (fun _ : Option P => ℝ) (linExtOptionEquiv f))

lemma measurePreserving_unpinnedMap {P : Type*} [Fintype P] [PartialOrder P] (f : LinExt P) :
    MeasurePreserving (unpinnedMap f) volume volume :=
  (volume_measurePreserving_piCongrLeft (fun _ : Option P => ℝ) (linExtOptionEquiv f)).comp
    (measurePreserving_cumSumMeasEquiv (Fintype.card P + 1))

lemma unpinnedMap_some {P : Type*} [Fintype P] [PartialOrder P] (f : LinExt P)
    (g : Fin (Fintype.card P + 1) → ℝ) (x : P) :
    unpinnedMap f g (some x) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card P + 1) => i.val ≤ (f.1 x).val), g i := by
  simp only [unpinnedMap, MeasurableEquiv.trans_apply, MeasurableEquiv.piCongrLeft,
    MeasurableEquiv.coe_mk, Equiv.piCongrLeft_apply_eq_cast, cast_eq,
    cumSumMeasEquiv, Equiv.coe_fn_mk, linExtOptionEquiv, Equiv.coe_fn_symm_mk]
  congr 1

lemma unpinnedMap_none {P : Type*} [Fintype P] [PartialOrder P] (f : LinExt P)
    (g : Fin (Fintype.card P + 1) → ℝ) :
    unpinnedMap f g none = ∑ i : Fin (Fintype.card P + 1), g i := by
  simp only [unpinnedMap, MeasurableEquiv.trans_apply, MeasurableEquiv.piCongrLeft,
    MeasurableEquiv.coe_mk, Equiv.piCongrLeft_apply_eq_cast, cast_eq,
    cumSumMeasEquiv, Equiv.coe_fn_mk, linExtOptionEquiv, Equiv.coe_fn_symm_mk]
  have hflt : Finset.univ.filter (fun i : Fin (Fintype.card P + 1) => i ≤ Fin.last (Fintype.card P)) =
      Finset.univ := by
    ext i; simp [Fin.le_last]
  rw [hflt]

/-- Fundamental cell-decomposition identity for the unpinned spacing model. -/
theorem lintegral_unpinned {P : Type*} [Fintype P] [PartialOrder P] [Nonempty P]
    (Ψ : (Option P → ℝ) → ℝ≥0∞) (hΨ : Measurable Ψ) :
    ∫⁻ w : Option P → ℝ, Ψ w * unpinnedDensity P w ∂volume =
      ∑ f : LinExt P,
        ∫⁻ g : Fin (Fintype.card P + 1) → ℝ,
          Ψ (unpinnedMap f g) * expWeight (Fintype.card P + 1) g ∂volume := by
  classical
  let Pos : Set (Fin (Fintype.card P + 1) → ℝ) :=
    Set.pi Set.univ fun _ => Set.Ioi (0 : ℝ)
  have hPos_meas : MeasurableSet Pos := MeasurableSet.univ_pi fun _ => measurableSet_Ioi
  let Cell : LinExt P → Set (Option P → ℝ) := fun f => (unpinnedMap f).symm ⁻¹' Pos
  have hCell_meas : ∀ f : LinExt P, MeasurableSet (Cell f) :=
    fun f => hPos_meas.preimage (unpinnedMap f).symm.measurable
  -- Characterization of `w ∈ Cell f`.
  have hCell_mem : ∀ (f : LinExt P) (w : Option P → ℝ),
      w ∈ Cell f ↔
        (∀ x : P, 0 < w (some x) ∧ w (some x) < w none) ∧
        (∀ x y : P, f.1 x < f.1 y → w (some x) < w (some y)) := by
    intro f w
    constructor
    · intro hw
      have hpos : ∀ i : Fin (Fintype.card P + 1), 0 < (unpinnedMap f).symm w i := fun i =>
        hw i (Set.mem_univ _)
      have hweq : w = unpinnedMap f ((unpinnedMap f).symm w) :=
        ((unpinnedMap f).apply_symm_apply w).symm
      rw [hweq]
      refine ⟨fun x => ⟨?_, ?_⟩, fun x y hxy => ?_⟩
      · rw [unpinnedMap_some]
        refine Finset.sum_pos (fun i _ => hpos i) ⟨(f.1 x).castSucc, ?_⟩
        simp
      · rw [unpinnedMap_some, unpinnedMap_none]
        have hsub : Finset.univ.filter (fun i : Fin (Fintype.card P + 1) => i.val ≤ (f.1 x).val) ⊆
            Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_sdiff hsub]
        have hmem_last : Fin.last (Fintype.card P) ∈
            Finset.univ \ Finset.univ.filter (fun i : Fin (Fintype.card P + 1) => i.val ≤ (f.1 x).val) := by
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and, Fin.val_last]
          omega
        have hpos_sdiff : 0 < ∑ i ∈ Finset.univ \
            Finset.univ.filter (fun i : Fin (Fintype.card P + 1) => i.val ≤ (f.1 x).val),
            (unpinnedMap f).symm w i :=
          Finset.sum_pos (fun i _ => hpos i) ⟨Fin.last (Fintype.card P), hmem_last⟩
        linarith
      · rw [unpinnedMap_some, unpinnedMap_some]
        have hsub : Finset.univ.filter (fun i : Fin (Fintype.card P + 1) => i.val ≤ (f.1 x).val) ⊆
            Finset.univ.filter (fun i : Fin (Fintype.card P + 1) => i.val ≤ (f.1 y).val) := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          have : (f.1 x).val < (f.1 y).val := hxy
          omega
        rw [← Finset.sum_sdiff hsub]
        have hmem_y : (f.1 y).castSucc ∈
            Finset.univ.filter (fun i : Fin (Fintype.card P + 1) => i.val ≤ (f.1 y).val) \
            Finset.univ.filter (fun i : Fin (Fintype.card P + 1) => i.val ≤ (f.1 x).val) := by
          simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc]
          have : (f.1 x).val < (f.1 y).val := hxy
          omega
        have hpos_sdiff : 0 < ∑ i ∈
            Finset.univ.filter (fun i : Fin (Fintype.card P + 1) => i.val ≤ (f.1 y).val) \
            Finset.univ.filter (fun i : Fin (Fintype.card P + 1) => i.val ≤ (f.1 x).val),
            (unpinnedMap f).symm w i :=
          Finset.sum_pos (fun i _ => hpos i) ⟨(f.1 y).castSucc, hmem_y⟩
        linarith
    · rintro ⟨hbnd, hord⟩ i _
      have hunp : (unpinnedMap f).symm w i =
          (if h : i.val = 0 then w (linExtOptionEquiv f i)
            else w (linExtOptionEquiv f i) - w (linExtOptionEquiv f ⟨i.val - 1, by omega⟩)) := by
        simp [unpinnedMap, cumSumMeasEquiv, MeasurableEquiv.piCongrLeft]
      change 0 < (unpinnedMap f).symm w i
      rw [hunp]
      by_cases hi0 : i.val = 0
      · simp only [hi0, ↓reduceDIte]
        have hn : 0 < Fintype.card P := Fintype.card_pos
        have hi_lt : i.val < Fintype.card P := by omega
        have heq : linExtOptionEquiv f i = some (f.1.symm ⟨i.val, hi_lt⟩) := by
          simp [linExtOptionEquiv, hi_lt]
        rw [heq]
        exact (hbnd _).1
      · simp only [hi0, ↓reduceDIte]
        by_cases hi_lt : i.val < Fintype.card P
        · have hprev_lt : i.val - 1 < Fintype.card P := by omega
          have heq1 : linExtOptionEquiv f i = some (f.1.symm ⟨i.val, hi_lt⟩) := by
            simp [linExtOptionEquiv, hi_lt]
          have heq2 : linExtOptionEquiv f ⟨i.val - 1, by omega⟩ =
              some (f.1.symm ⟨i.val - 1, hprev_lt⟩) := by
            simp [linExtOptionEquiv, hprev_lt]
          rw [heq1, heq2, sub_pos]
          refine hord _ _ ?_
          simp only [Equiv.apply_symm_apply, Fin.lt_def]
          omega
        · have heq1 : linExtOptionEquiv f i = none := by
            simp [linExtOptionEquiv, hi_lt]
          have hprev_lt : i.val - 1 < Fintype.card P := by omega
          have heq2 : linExtOptionEquiv f ⟨i.val - 1, by omega⟩ =
              some (f.1.symm ⟨i.val - 1, hprev_lt⟩) := by
            simp [linExtOptionEquiv, hprev_lt]
          rw [heq1, heq2, sub_pos]
          exact (hbnd _).2
  -- Cells are subsets of `UnpinnedCone P` and pairwise disjoint.
  have hCell_sub : ∀ f : LinExt P, Cell f ⊆ UnpinnedCone P := by
    intro f w hw
    obtain ⟨hbnd, hord⟩ := (hCell_mem f w).mp hw
    refine ⟨fun x => ⟨le_of_lt (hbnd x).1, le_of_lt (hbnd x).2⟩, fun x y hxy => ?_⟩
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (hord x y (f.2 hlt))
  have hCell_disj : Pairwise fun f₁ f₂ : LinExt P => Disjoint (Cell f₁) (Cell f₂) := by
    intro f₁ f₂ hne
    rw [Set.disjoint_left]
    intro w hw₁ hw₂
    apply hne
    obtain ⟨_, hord₁⟩ := (hCell_mem f₁ w).mp hw₁
    obtain ⟨_, hord₂⟩ := (hCell_mem f₂ w).mp hw₂
    ext x
    have hlt_iff : ∀ y : P, f₁.1 y < f₁.1 x ↔ f₂.1 y < f₂.1 x := by
      intro y
      constructor
      · intro h1
        have hwlt : w (some y) < w (some x) := hord₁ y x h1
        rcases lt_trichotomy (f₂.1 y) (f₂.1 x) with h2 | heq | h2
        · exact h2
        · have hyx := f₂.1.injective heq; subst hyx; exact (lt_irrefl _ hwlt).elim
        · exact (lt_asymm hwlt (hord₂ x y h2)).elim
      · intro h2
        have hwlt : w (some y) < w (some x) := hord₂ y x h2
        rcases lt_trichotomy (f₁.1 y) (f₁.1 x) with h1 | heq | h1
        · exact h1
        · have hyx := f₁.1.injective heq; subst hyx; exact (lt_irrefl _ hwlt).elim
        · exact (lt_asymm hwlt (hord₁ x y h1)).elim
    have hcard : ∀ (f : LinExt P), (Finset.univ.filter fun y : P => f.1 y < f.1 x).card = (f.1 x).val := by
      intro f
      refine (Finset.card_bij (fun y _ => (f.1 y).val)
        (fun y hy => Finset.mem_range.mpr (Finset.mem_filter.mp hy).2)
        (fun y₁ _ y₂ _ heq => f.1.injective (Fin.ext heq))
        (fun k hk => ⟨f.1.symm ⟨k, lt_trans (Finset.mem_range.mp hk) (f.1 x).isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Fin.lt_def] using Finset.mem_range.mp hk⟩,
          by simp⟩)).trans (Finset.card_range _)
    have hfilt : (Finset.univ.filter fun y : P => f₁.1 y < f₁.1 x) =
        Finset.univ.filter fun y : P => f₂.1 y < f₂.1 x := by
      ext y; simp [hlt_iff y]
    rw [← hcard f₁, ← hcard f₂, hfilt]
  -- Complement of `⋃ f, Cell f` inside `UnpinnedCone P` lies in finitely many zero-measure hyperplanes.
  let Bad : Set (Option P → ℝ) :=
    (⋃ x : P, {w | w (some x) = 0}) ∪
    (⋃ x : P, {w | w (some x) = w none}) ∪
    (⋃ x : P, ⋃ y : P, ⋃ (_ : x ≠ y), {w | w (some x) = w (some y)})
  have hBad_zero : volume Bad = 0 := by
    refine measure_union_null (measure_union_null ?_ ?_) ?_
    · exact measure_iUnion_null fun x => volume_coord_eq_zero (some x) 0
    · exact measure_iUnion_null fun x => volume_coord_eq_coord_zero (Option.some_ne_none x)
    · exact measure_iUnion_null fun x => measure_iUnion_null fun y =>
        measure_iUnion_null fun hxy =>
          volume_coord_eq_coord_zero (fun h => hxy (Option.some.inj h))
  have hcover : UnpinnedCone P \ Bad ⊆ ⋃ f : LinExt P, Cell f := by
    rintro w ⟨hw, hnotBad⟩
    have hpos : ∀ x : P, 0 < w (some x) := fun x =>
      lt_of_le_of_ne (hw.1 x).1 (Ne.symm fun heq => hnotBad (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨x, heq⟩))))
    have hlt_none : ∀ x : P, w (some x) < w none := fun x =>
      lt_of_le_of_ne (hw.1 x).2 (fun heq => hnotBad (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨x, heq⟩))))
    have hinj : Function.Injective (fun x : P => w (some x)) := by
      intro x y heq
      by_contra hne
      exact hnotBad (Or.inr (Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨hne, heq⟩⟩⟩))
    -- Construct the linear extension sorting `P` by `w (some ·)`.
    let rk : P → Fin (Fintype.card P) := fun x =>
      ⟨(Finset.univ.filter fun y : P => w (some y) < w (some x)).card, by
        refine Finset.card_lt_card ?_
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.subset_univ _, fun heq => ?_⟩
        have hx : x ∈ Finset.univ.filter fun y : P => w (some y) < w (some x) := by
          rw [heq]; exact Finset.mem_univ x
        exact lt_irrefl _ (Finset.mem_filter.mp hx).2⟩
    have hrk_mono : ∀ x y : P, w (some x) < w (some y) → rk x < rk y := by
      intro x y hlt
      change (Finset.univ.filter fun z : P => w (some z) < w (some x)).card <
        (Finset.univ.filter fun z : P => w (some z) < w (some y)).card
      refine Finset.card_lt_card ?_
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_trans (Finset.mem_filter.mp hz).2 hlt⟩, fun heq => ?_⟩
      have hx : x ∈ Finset.univ.filter fun z : P => w (some z) < w (some x) := by
        rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      exact lt_irrefl _ (Finset.mem_filter.mp hx).2
    have hrk_inj : Function.Injective rk := by
      intro x y heq
      rcases lt_trichotomy (w (some x)) (w (some y)) with hlt | hweq | hgt
      · exact (ne_of_lt (hrk_mono x y hlt) heq).elim
      · exact hinj hweq
      · exact (ne_of_gt (hrk_mono y x hgt) heq).elim
    let fEquiv : P ≃ Fin (Fintype.card P) := Equiv.ofBijective rk
      ((Fintype.bijective_iff_injective_and_card rk).mpr ⟨hrk_inj, (Fintype.card_fin _).symm⟩)
    let f : LinExt P := ⟨fEquiv, fun {x y} hxy => by
      have hle := hw.2 x y (le_of_lt hxy)
      have hne : w (some x) ≠ w (some y) := fun h => ne_of_lt hxy (hinj h)
      exact hrk_mono x y (lt_of_le_of_ne hle hne)⟩
    refine Set.mem_iUnion.mpr ⟨f, (hCell_mem f w).mpr ⟨fun x => ⟨hpos x, hlt_none x⟩, fun x y hxy => ?_⟩⟩
    rcases lt_trichotomy (w (some x)) (w (some y)) with hlt | hweq | hgt
    · exact hlt
    · have := hinj hweq; subst this; exact (lt_irrefl _ hxy).elim
    · exact (lt_asymm hxy (hrk_mono y x hgt)).elim
  -- Rewrite LHS as sum over cells.
  have hae : (fun w : Option P → ℝ => Ψ w * unpinnedDensity P w) =ᵐ[volume]
      fun w => ∑ f : LinExt P, (Cell f).indicator (fun w => Ψ w * ENNReal.ofReal (Real.exp (-w none))) w := by
    filter_upwards [compl_mem_ae_iff.mpr hBad_zero] with w hwBad
    by_cases hwC : w ∈ UnpinnedCone P
    · obtain ⟨f₀, hf₀⟩ := Set.mem_iUnion.mp (hcover ⟨hwC, hwBad⟩)
      have hsum : ∑ f : LinExt P,
          (Cell f).indicator (fun w => Ψ w * ENNReal.ofReal (Real.exp (-w none))) w =
          Ψ w * ENNReal.ofReal (Real.exp (-w none)) := by
        rw [Finset.sum_eq_single f₀]
        · exact Set.indicator_of_mem hf₀ _
        · intro f _ hfne
          have hnot : w ∉ Cell f := Set.disjoint_left.mp (hCell_disj hfne.symm) hf₀
          exact Set.indicator_of_notMem hnot _
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp [unpinnedDensity, Set.indicator_of_mem hwC, hsum]
    · have hnot : ∀ f : LinExt P, w ∉ Cell f := fun f h => hwC (hCell_sub f h)
      have hzero : ∀ f : LinExt P,
          (Cell f).indicator (fun w => Ψ w * ENNReal.ofReal (Real.exp (-w none))) w = 0 :=
        fun f => Set.indicator_of_notMem (hnot f) _
      simp [unpinnedDensity, Set.indicator_of_notMem hwC, hzero]
  have hmeas_sum : ∀ f ∈ (Finset.univ : Finset (LinExt P)),
      Measurable fun w : Option P → ℝ =>
        (Cell f).indicator (fun w => Ψ w * ENNReal.ofReal (Real.exp (-w none))) w := fun f _ =>
    (hΨ.mul (ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp
        (measurable_pi_apply none : Measurable fun w : Option P → ℝ => w none).neg))).indicator
      (hCell_meas f)
  rw [lintegral_congr_ae hae, lintegral_finset_sum_aux Finset.univ hmeas_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hmp := measurePreserving_unpinnedMap f
  have hm_f : Measurable ((Cell f).indicator (fun w => Ψ w * ENNReal.ofReal (Real.exp (-w none)))) :=
    (hΨ.mul (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_pi_apply none).neg))).indicator
      (hCell_meas f)
  rw [← hmp.lintegral_comp hm_f]
  congr 1; ext g
  by_cases hg : g ∈ Pos
  · have hmem : unpinnedMap f g ∈ Cell f := by
      change (unpinnedMap f).symm (unpinnedMap f g) ∈ Pos
      simpa using hg
    have hg' : g ∈ Set.pi Set.univ fun _ : Fin (Fintype.card P + 1) => Set.Ioi (0 : ℝ) := hg
    simp only [Set.indicator_of_mem hmem, expWeight, Set.indicator_of_mem hg', unpinnedMap_none]
  · have hnot : unpinnedMap f g ∉ Cell f := by
      change (unpinnedMap f).symm (unpinnedMap f g) ∉ Pos
      simpa using hg
    have hg' : g ∉ Set.pi Set.univ fun _ : Fin (Fintype.card P + 1) => Set.Ioi (0 : ℝ) := hg
    simp [Set.indicator_of_notMem hnot, expWeight, Set.indicator_of_notMem hg']

theorem lintegral_unpinnedDensity {P : Type*} [Fintype P] [PartialOrder P] [Nonempty P] :
    ∫⁻ w : Option P → ℝ, unpinnedDensity P w ∂volume = (linExtCard P : ℝ≥0∞) := by
  have h := lintegral_unpinned (P := P) (fun _ => 1) measurable_const
  simp only [one_mul, lintegral_expWeight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at h
  exact h

/-!
## Part 3: Pinned Exponential Spacing Cone
-/

/-- Coordinates of the spacing model pinned at `x₀ ∈ P`:
`none` = ceiling `R`, `some none` = floor `l`, `some (some u)` = `Z_u` for `u ≠ x₀`. -/
abbrev PinCoord (P : Type*) (x₀ : P) := Option (Option {u : P // u ≠ x₀})

/-- Value of element `v : P` in a pinned configuration `w : PinCoord P x₀ → ℝ` (`0` at `x₀`). -/
def pinVal {P : Type*} [DecidableEq P] (x₀ : P) (w : PinCoord P x₀ → ℝ) (v : P) : ℝ :=
  if h : v = x₀ then 0 else w (some (some ⟨v, h⟩))

lemma measurable_pinVal {P : Type*} [DecidableEq P] (x₀ v : P) :
    Measurable fun w : PinCoord P x₀ → ℝ => pinVal x₀ w v := by
  by_cases h : v = x₀
  · simp [pinVal, h]
  · simp only [pinVal, h, ↓reduceDIte]
    exact measurable_pi_apply (some (some ⟨v, h⟩) : PinCoord P x₀)

/-- Pinned exponential-spacing cone on `PinCoord P x₀ → ℝ`. -/
def PinnedCone (P : Type*) [DecidableEq P] [PartialOrder P] (x₀ : P) : Set (PinCoord P x₀ → ℝ) :=
  {w | w (some none) ≤ 0 ∧ 0 ≤ w none ∧
       (∀ u : {u : P // u ≠ x₀}, w (some none) ≤ w (some (some u)) ∧ w (some (some u)) ≤ w none) ∧
       (∀ u v : P, u ≤ v → pinVal x₀ w u ≤ pinVal x₀ w v)}

lemma measurableSet_pinnedCone (P : Type*) [Fintype P] [DecidableEq P] [PartialOrder P] (x₀ : P) :
    MeasurableSet (PinnedCone P x₀) := by
  have h1 : MeasurableSet {w : PinCoord P x₀ → ℝ | w (some none) ≤ 0} :=
    measurableSet_le (measurable_pi_apply (some none : PinCoord P x₀)) measurable_const
  have h2 : MeasurableSet {w : PinCoord P x₀ → ℝ | 0 ≤ w none} :=
    measurableSet_le measurable_const (measurable_pi_apply (none : PinCoord P x₀))
  have h3 : MeasurableSet {w : PinCoord P x₀ → ℝ |
      ∀ u : {u : P // u ≠ x₀}, w (some none) ≤ w (some (some u)) ∧ w (some (some u)) ≤ w none} := by
    have heq : {w : PinCoord P x₀ → ℝ |
        ∀ u : {u : P // u ≠ x₀}, w (some none) ≤ w (some (some u)) ∧ w (some (some u)) ≤ w none} =
        ⋂ u : {u : P // u ≠ x₀},
          ({w | w (some none) ≤ w (some (some u))} ∩ {w | w (some (some u)) ≤ w none}) := by
      ext w; simp
    rw [heq]
    exact MeasurableSet.iInter fun u =>
      (measurableSet_le (measurable_pi_apply (some none : PinCoord P x₀))
        (measurable_pi_apply (some (some u) : PinCoord P x₀))).inter
        (measurableSet_le (measurable_pi_apply (some (some u) : PinCoord P x₀))
          (measurable_pi_apply (none : PinCoord P x₀)))
  have h4 : MeasurableSet {w : PinCoord P x₀ → ℝ | ∀ u v : P, u ≤ v → pinVal x₀ w u ≤ pinVal x₀ w v} := by
    have heq : {w : PinCoord P x₀ → ℝ | ∀ u v : P, u ≤ v → pinVal x₀ w u ≤ pinVal x₀ w v} =
        ⋂ u : P, ⋂ v : P, ⋂ (_ : u ≤ v), {w | pinVal x₀ w u ≤ pinVal x₀ w v} := by
      ext w; simp
    rw [heq]
    exact MeasurableSet.iInter fun u => MeasurableSet.iInter fun v =>
      MeasurableSet.iInter fun _ =>
        measurableSet_le (measurable_pinVal x₀ u) (measurable_pinVal x₀ v)
  exact h1.inter (h2.inter (h3.inter h4))

/-- Pinned exponential spacing density `1_{PinnedCone P x₀}(w) * exp(l - R)`. -/
noncomputable def pinnedDensity (P : Type*) [DecidableEq P] [PartialOrder P] (x₀ : P)
    (w : PinCoord P x₀ → ℝ) : ℝ≥0∞ :=
  (PinnedCone P x₀).indicator (fun w => ENNReal.ofReal (Real.exp (w (some none) - w none))) w

lemma measurable_pinnedDensity (P : Type*) [Fintype P] [DecidableEq P] [PartialOrder P] (x₀ : P) :
    Measurable (pinnedDensity P x₀) :=
  (ENNReal.measurable_ofReal.comp
    (Real.measurable_exp.comp
      ((measurable_pi_apply (some none : PinCoord P x₀)).sub
        (measurable_pi_apply (none : PinCoord P x₀))))).indicator
    (measurableSet_pinnedCone P x₀)

lemma pinnedCone_sublattice {P : Type*} [DecidableEq P] [PartialOrder P] {x₀ : P}
    {w w' : PinCoord P x₀ → ℝ}
    (hw : w ∈ PinnedCone P x₀) (hw' : w' ∈ PinnedCone P x₀) :
    w ⊓ w' ∈ PinnedCone P x₀ ∧ w ⊔ w' ∈ PinnedCone P x₀ := by
  have hpin_inf : ∀ u : P, pinVal x₀ (w ⊓ w') u = min (pinVal x₀ w u) (pinVal x₀ w' u) := by
    intro u; by_cases h : u = x₀ <;> simp [pinVal, h]
  have hpin_sup : ∀ u : P, pinVal x₀ (w ⊔ w') u = max (pinVal x₀ w u) (pinVal x₀ w' u) := by
    intro u; by_cases h : u = x₀ <;> simp [pinVal, h]
  refine ⟨⟨le_trans (min_le_left _ _) hw.1, le_min hw.2.1 hw'.2.1,
      fun u => ⟨min_le_min (hw.2.2.1 u).1 (hw'.2.2.1 u).1, min_le_min (hw.2.2.1 u).2 (hw'.2.2.1 u).2⟩,
      fun u v huv => by rw [hpin_inf, hpin_inf]; exact min_le_min (hw.2.2.2 u v huv) (hw'.2.2.2 u v huv)⟩,
    ⟨max_le hw.1 hw'.1, le_trans hw.2.1 (le_max_left _ _),
      fun u => ⟨max_le_max (hw.2.2.1 u).1 (hw'.2.2.1 u).1, max_le_max (hw.2.2.1 u).2 (hw'.2.2.1 u).2⟩,
      fun u v huv => by rw [hpin_sup, hpin_sup]; exact max_le_max (hw.2.2.2 u v huv) (hw'.2.2.2 u v huv)⟩⟩

lemma pinnedCone_convex {P : Type*} [DecidableEq P] [PartialOrder P] {x₀ : P} {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {w w' : PinCoord P x₀ → ℝ}
    (hw : w ∈ PinnedCone P x₀) (hw' : w' ∈ PinnedCone P x₀) :
    (1 - θ) • w + θ • w' ∈ PinnedCone P x₀ := by
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  have hpin : ∀ u : P, pinVal x₀ ((1 - θ) • w + θ • w') u =
      (1 - θ) * pinVal x₀ w u + θ * pinVal x₀ w' u := by
    intro u; by_cases h : u = x₀ <;> simp [pinVal, h]
  refine ⟨?_, ?_, fun u => ⟨?_, ?_⟩, fun u v huv => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hw.1, hw'.1]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hw.2.1, hw'.2.1]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [(hw.2.2.1 u).1, (hw'.2.2.1 u).1]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [(hw.2.2.1 u).2, (hw'.2.2.1 u).2]
  · rw [hpin u, hpin v]
    nlinarith [hw.2.2.2 u v huv, hw'.2.2.2 u v huv]

lemma pinnedDensity_logSupermodular {P : Type*} [DecidableEq P] [PartialOrder P] (x₀ : P)
    (w w' : PinCoord P x₀ → ℝ) :
    pinnedDensity P x₀ w * pinnedDensity P x₀ w' ≤
      pinnedDensity P x₀ (w ⊓ w') * pinnedDensity P x₀ (w ⊔ w') := by
  by_cases hw : w ∈ PinnedCone P x₀ <;> by_cases hw' : w' ∈ PinnedCone P x₀
  · obtain ⟨hinf, hsup⟩ := pinnedCone_sublattice hw hw'
    simp only [pinnedDensity, Set.indicator_of_mem hw, Set.indicator_of_mem hw',
      Set.indicator_of_mem hinf, Set.indicator_of_mem hsup]
    rw [← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _)),
      ← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _)),
      ← Real.exp_add, ← Real.exp_add]
    have heq : (w (some none) - w none) + (w' (some none) - w' none) =
        ((w ⊓ w') (some none) - (w ⊓ w') none) + ((w ⊔ w') (some none) - (w ⊔ w') none) := by
      simp only [Pi.inf_apply, Pi.sup_apply]
      linarith [min_add_max (w (some none)) (w' (some none)), min_add_max (w none) (w' none)]
    rw [heq]
  · simp [pinnedDensity, Set.indicator_of_notMem hw']
  · simp [pinnedDensity, Set.indicator_of_notMem hw]
  · simp [pinnedDensity, Set.indicator_of_notMem hw]

lemma pinnedDensity_logConcave {P : Type*} [DecidableEq P] [PartialOrder P] (x₀ : P)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (w w' : PinCoord P x₀ → ℝ) :
    pinnedDensity P x₀ w ^ (1 - θ) * pinnedDensity P x₀ w' ^ θ ≤
      pinnedDensity P x₀ ((1 - θ) • w + θ • w') := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  by_cases hw : w ∈ PinnedCone P x₀ <;> by_cases hw' : w' ∈ PinnedCone P x₀
  · have hconv := pinnedCone_convex (le_of_lt hθ0) (le_of_lt hθ1) hw hw'
    simp only [pinnedDensity, Set.indicator_of_mem hw, Set.indicator_of_mem hw',
      Set.indicator_of_mem hconv]
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
      ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt (Real.exp_pos _)) _),
      ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
    apply le_of_eq
    congr 2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · simp [pinnedDensity, Set.indicator_of_notMem hw', ENNReal.zero_rpow_of_pos hθ0]
  · simp [pinnedDensity, Set.indicator_of_notMem hw, ENNReal.zero_rpow_of_pos h1θ]
  · simp [pinnedDensity, Set.indicator_of_notMem hw, ENNReal.zero_rpow_of_pos h1θ]

/-- Coordinate bijection `Option P ≃ PinCoord P x₀` sending `some x₀ ↦ some none` (floor). -/
def optionPinEquiv {P : Type*} [DecidableEq P] (x₀ : P) : Option P ≃ PinCoord P x₀ where
  toFun
    | none => none
    | some u => if h : u = x₀ then some none else some (some ⟨u, h⟩)
  invFun
    | none => none
    | some none => some x₀
    | some (some u) => some u.1
  left_inv
    | none => rfl
    | some u => by by_cases h : u = x₀ <;> simp [h]
  right_inv
    | none => rfl
    | some none => by simp
    | some (some u) => by simp [u.2]

/-- Measure-preserving global pinning shift `(Option P → ℝ) ≃ᵐ (PinCoord P x₀ → ℝ)`
sending `w ↦ (R - Z_{x₀}, -Z_{x₀}, (Z_u - Z_{x₀})_{u ≠ x₀})`. -/
def unpinToPin {P : Type*} [Fintype P] [DecidableEq P] (x₀ : P) :
    (Option P → ℝ) ≃ᵐ (PinCoord P x₀ → ℝ) where
  toFun w c := match c with
    | none => w none - w (some x₀)
    | some none => -w (some x₀)
    | some (some u) => w (some u.1) - w (some x₀)
  invFun z o := match o with
    | none => z none - z (some none)
    | some u => if h : u = x₀ then -z (some none) else z (some (some ⟨u, h⟩)) - z (some none)
  left_inv w := by
    ext o
    cases o with
    | none => simp
    | some u =>
        by_cases h : u = x₀
        · subst h; simp
        · simp [h]
  right_inv z := by
    ext c
    cases c with
    | none => simp
    | some c' =>
        cases c' with
        | none => simp
        | some u => simp [u.2]
  measurable_toFun := by
    refine measurable_pi_iff.mpr fun c => ?_
    change Measurable fun w : Option P → ℝ => match c with
      | none => w none - w (some x₀)
      | some none => -w (some x₀)
      | some (some u) => w (some u.1) - w (some x₀)
    cases c with
    | none =>
        exact (measurable_pi_apply none : Measurable fun w : Option P → ℝ => w none).sub
          (measurable_pi_apply (some x₀) : Measurable fun w : Option P → ℝ => w (some x₀))
    | some c' =>
        cases c' with
        | none =>
            exact (measurable_pi_apply (some x₀) : Measurable fun w : Option P → ℝ => w (some x₀)).neg
        | some u =>
            exact (measurable_pi_apply (some u.1) : Measurable fun w : Option P → ℝ => w (some u.1)).sub
              (measurable_pi_apply (some x₀) : Measurable fun w : Option P → ℝ => w (some x₀))
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun o => ?_
    change Measurable fun z : PinCoord P x₀ → ℝ => match o with
      | none => z none - z (some none)
      | some u => if h : u = x₀ then -z (some none) else z (some (some ⟨u, h⟩)) - z (some none)
    cases o with
    | none =>
        exact (measurable_pi_apply none : Measurable fun z : PinCoord P x₀ → ℝ => z none).sub
          (measurable_pi_apply (some none) : Measurable fun z : PinCoord P x₀ → ℝ => z (some none))
    | some u =>
        by_cases h : u = x₀
        · simp only [h, ↓reduceDIte]
          exact (measurable_pi_apply (some none) :
            Measurable fun z : PinCoord P x₀ → ℝ => z (some none)).neg
        · simp only [h, ↓reduceDIte]
          exact (measurable_pi_apply (some (some (⟨u, h⟩ : {v : P // v ≠ x₀})) : PinCoord P x₀) :
            Measurable fun z : PinCoord P x₀ → ℝ => z (some (some ⟨u, h⟩))).sub
            (measurable_pi_apply (some none : PinCoord P x₀) :
              Measurable fun z : PinCoord P x₀ → ℝ => z (some none))

lemma measurePreserving_unpinToPin {P : Type*} [Fintype P] [DecidableEq P] (x₀ : P) :
    MeasurePreserving (unpinToPin x₀) volume volume := by
  classical
  -- Map `Option P ≃ Fin (card P + 1)` with `some x₀ ↦ 0` to avoid subtype Fintype diamonds.
  let m := Fintype.card {o : Option P // o ≠ some x₀}
  let eRest : {o : Option P // o ≠ some x₀} ≃ Fin m := Fintype.equivFin _
  let eOpt : Fin (m + 1) ≃ Option P :=
    { toFun := Fin.cases (some x₀) (fun j => (eRest.symm j).1)
      invFun := fun o => if h : o = some x₀ then 0 else (eRest ⟨o, h⟩).succ
      left_inv := fun k => by
        refine Fin.cases ?_ ?_ k
        · simp
        · intro j
          have hne : (eRest.symm j).1 ≠ some x₀ := (eRest.symm j).2
          simp [hne]
      right_inv := fun o => by
        by_cases h : o = some x₀
        · simp [h]
        · simp [h] }
  let eC1 : (Option P → ℝ) ≃ᵐ (Fin (m + 1) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) => ℝ) eOpt.symm
  have hmpC1 := volume_measurePreserving_piCongrLeft (fun _ : Fin (m + 1) => ℝ) eOpt.symm
  let eSplit := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  have hmpSplit := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  have hmpSplit' : MeasurePreserving eSplit volume (volume.prod volume) := by
    rwa [Measure.volume_eq_prod] at hmpSplit
  let eA : (Option P → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) := eC1.trans eSplit
  have hmpA : MeasurePreserving eA volume (volume.prod volume) := hmpSplit'.comp hmpC1
  have hshear := measurePreserving_shear (m := m) (fun s _ => -s)
    (measurable_pi_iff.mpr fun _ => measurable_neg)
  have hneg : MeasurePreserving (fun q : ℝ × (Fin m → ℝ) => (-q.1, q.2))
      (volume.prod volume) (volume.prod volume) :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).prod (MeasurePreserving.id volume)
  let eB : (Option P → ℝ) ≃ᵐ (PinCoord P x₀ → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : PinCoord P x₀ => ℝ) (optionPinEquiv x₀)
  have hmpB := volume_measurePreserving_piCongrLeft (fun _ : PinCoord P x₀ => ℝ) (optionPinEquiv x₀)
  have hfull : MeasurePreserving
      (fun w : Option P → ℝ =>
        eB (eA.symm ((fun q : ℝ × (Fin m → ℝ) => (-q.1, q.2))
          ((fun q : ℝ × (Fin m → ℝ) => (q.1, q.2 + fun _ => -q.1)) (eA w)))))
      volume volume :=
    hmpB.comp (hmpA.symm.comp (hneg.comp (hshear.comp hmpA)))
  have heq : (fun w : Option P → ℝ =>
      eB (eA.symm ((fun q : ℝ × (Fin m → ℝ) => (-q.1, q.2))
        ((fun q : ℝ × (Fin m → ℝ) => (q.1, q.2 + fun _ => -q.1)) (eA w))))) = unpinToPin x₀ := by
    ext w c
    have heA1 : (eA w).1 = w (some x₀) := by
      simp [eA, eC1, eSplit, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast,
        MeasurableEquiv.piFinSuccAbove, eOpt]
    have heA2 : ∀ k : Fin m, (eA w).2 k = w (eRest.symm k).1 := fun k => by
      simp [eA, eC1, eSplit, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast,
        MeasurableEquiv.piFinSuccAbove, Fin.tail, eOpt]
    have heAsymm_eq : ∀ (a : ℝ) (b : Fin m → ℝ), eA.symm (a, b) (some x₀) = a := by
      intro a b
      have h0 : eOpt.symm (some x₀) = 0 := by simp [eOpt]
      simp [eA, eC1, eSplit, MeasurableEquiv.piCongrLeft, MeasurableEquiv.piFinSuccAbove, h0]
    have heAsymm_ne : ∀ (a : ℝ) (b : Fin m → ℝ) (o : Option P) (ho : o ≠ some x₀),
        eA.symm (a, b) o = b (eRest ⟨o, ho⟩) := by
      intro a b o ho
      have hk : eOpt.symm o = (eRest ⟨o, ho⟩).succ := by simp [eOpt, ho]
      simp [eA, eC1, eSplit, MeasurableEquiv.piCongrLeft, MeasurableEquiv.piFinSuccAbove, hk]
    have heB : ∀ (z : Option P → ℝ) (c : PinCoord P x₀),
        eB z c = z ((optionPinEquiv x₀).symm c) := fun z c => by
      simp [eB, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
    rw [heB]
    cases c with
    | none =>
        have hne : (none : Option P) ≠ some x₀ := by simp
        change eA.symm (-(eA w).1, (eA w).2 + fun _ => -(eA w).1) none = w none - w (some x₀)
        rw [heAsymm_ne _ _ none hne]
        simp only [Pi.add_apply, heA2, heA1, Equiv.symm_apply_apply]
        ring
    | some c' =>
        cases c' with
        | none =>
            change eA.symm (-(eA w).1, (eA w).2 + fun _ => -(eA w).1) (some x₀) = -w (some x₀)
            rw [heAsymm_eq, heA1]
        | some u =>
            have hne : some u.1 ≠ some x₀ := fun h => u.2 (Option.some.inj h)
            change eA.symm (-(eA w).1, (eA w).2 + fun _ => -(eA w).1) (some u.1) =
              w (some u.1) - w (some x₀)
            rw [heAsymm_ne _ _ (some u.1) hne]
            simp only [Pi.add_apply, heA2, heA1, Equiv.symm_apply_apply]
            ring
  rwa [heq] at hfull

lemma pinVal_unpinToPin {P : Type*} [Fintype P] [DecidableEq P] (x₀ : P) (w : Option P → ℝ) (v : P) :
    pinVal x₀ (unpinToPin x₀ w) v = w (some v) - w (some x₀) := by
  by_cases h : v = x₀
  · subst h; simp [pinVal]
  · simp [pinVal, unpinToPin, h]

lemma unpinToPin_mem_pinnedCone_iff {P : Type*} [Fintype P] [DecidableEq P] [PartialOrder P]
    (x₀ : P) (w : Option P → ℝ) :
    unpinToPin x₀ w ∈ PinnedCone P x₀ ↔ w ∈ UnpinnedCone P := by
  constructor
  · intro hw
    refine ⟨fun x => ?_, fun x y hxy => ?_⟩
    · by_cases hx : x = x₀
      · subst hx
        have h1 : -w (some x) ≤ 0 := hw.1
        have h2 : 0 ≤ w none - w (some x) := hw.2.1
        exact ⟨by linarith, by linarith⟩
      · have h1 : -w (some x₀) ≤ w (some x) - w (some x₀) := (hw.2.2.1 ⟨x, hx⟩).1
        have h2 : w (some x) - w (some x₀) ≤ w none - w (some x₀) := (hw.2.2.1 ⟨x, hx⟩).2
        exact ⟨by linarith, by linarith⟩
    · have := hw.2.2.2 x y hxy
      rw [pinVal_unpinToPin, pinVal_unpinToPin] at this
      linarith
  · intro hw
    refine ⟨?_, ?_, fun u => ⟨?_, ?_⟩, fun u v huv => ?_⟩
    · change -w (some x₀) ≤ 0; linarith [(hw.1 x₀).1]
    · change 0 ≤ w none - w (some x₀); linarith [(hw.1 x₀).2]
    · change -w (some x₀) ≤ w (some u.1) - w (some x₀); linarith [(hw.1 u.1).1]
    · change w (some u.1) - w (some x₀) ≤ w none - w (some x₀); linarith [(hw.1 u.1).2]
    · rw [pinVal_unpinToPin, pinVal_unpinToPin]
      linarith [hw.2 u v huv]

lemma pinnedDensity_unpinToPin {P : Type*} [Fintype P] [DecidableEq P] [PartialOrder P]
    (x₀ : P) (w : Option P → ℝ) :
    pinnedDensity P x₀ (unpinToPin x₀ w) = unpinnedDensity P w := by
  by_cases hw : w ∈ UnpinnedCone P
  · have hpin : unpinToPin x₀ w ∈ PinnedCone P x₀ := (unpinToPin_mem_pinnedCone_iff x₀ w).mpr hw
    simp only [pinnedDensity, unpinnedDensity, Set.indicator_of_mem hpin, Set.indicator_of_mem hw]
    change ENNReal.ofReal (Real.exp (-w (some x₀) - (w none - w (some x₀)))) =
      ENNReal.ofReal (Real.exp (-w none))
    congr 2; ring
  · have hpin : unpinToPin x₀ w ∉ PinnedCone P x₀ := fun h =>
      hw ((unpinToPin_mem_pinnedCone_iff x₀ w).mp h)
    simp [pinnedDensity, unpinnedDensity, Set.indicator_of_notMem hpin, Set.indicator_of_notMem hw]

/-- Pinned map from `n + 1` gaps to `PinCoord P x₀ → ℝ` for a linear extension `f : LinExt P`. -/
noncomputable def pinnedMap {P : Type*} [Fintype P] [DecidableEq P] [PartialOrder P]
    (x₀ : P) (f : LinExt P) :
    (Fin (Fintype.card P + 1) → ℝ) ≃ᵐ (PinCoord P x₀ → ℝ) :=
  (unpinnedMap f).trans (unpinToPin x₀)

lemma pinVal_pinnedMap {P : Type*} [Fintype P] [DecidableEq P] [PartialOrder P]
    (x₀ : P) (f : LinExt P) (g : Fin (Fintype.card P + 1) → ℝ) (v : P) :
    pinVal x₀ (pinnedMap x₀ f g) v =
      (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card P + 1) => i.val ≤ (f.1 v).val), g i) -
      (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card P + 1) => i.val ≤ (f.1 x₀).val), g i) := by
  simp only [pinnedMap, MeasurableEquiv.trans_apply, pinVal_unpinToPin, unpinnedMap_some]

/-- Fundamental cell-decomposition identity for the pinned spacing model. -/
theorem lintegral_pinned {P : Type*} [Fintype P] [DecidableEq P] [PartialOrder P] (x₀ : P)
    (Ψ : (PinCoord P x₀ → ℝ) → ℝ≥0∞) (hΨ : Measurable Ψ) :
    ∫⁻ z : PinCoord P x₀ → ℝ, Ψ z * pinnedDensity P x₀ z ∂volume =
      ∑ f : LinExt P,
        ∫⁻ g : Fin (Fintype.card P + 1) → ℝ,
          Ψ (pinnedMap x₀ f g) * expWeight (Fintype.card P + 1) g ∂volume := by
  have : Nonempty P := ⟨x₀⟩
  have hmp := measurePreserving_unpinToPin x₀
  have hm : Measurable fun z : PinCoord P x₀ → ℝ => Ψ z * pinnedDensity P x₀ z :=
    hΨ.mul (measurable_pinnedDensity P x₀)
  rw [← hmp.lintegral_comp hm]
  simp_rw [pinnedDensity_unpinToPin]
  exact lintegral_unpinned (fun w => Ψ (unpinToPin x₀ w)) (hΨ.comp (unpinToPin x₀).measurable)

theorem lintegral_pinnedDensity {P : Type*} [Fintype P] [DecidableEq P] [PartialOrder P] (x₀ : P) :
    ∫⁻ z : PinCoord P x₀ → ℝ, pinnedDensity P x₀ z ∂volume = (linExtCard P : ℝ≥0∞) := by
  have h := lintegral_pinned x₀ (fun _ => 1) measurable_const
  simp only [one_mul, lintegral_expWeight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at h
  exact h

/-!
## Part 4: The Difference CDF `F(t) = Pr(Z_y - Z_x ≤ t)` and Log-Concavity Bounds (Eq. (3.1))
-/

/-- The CDF `F(t) = Pr(Z_y - Z_x ≤ t)` in the exponential spacing model (pinned at `x`). -/
noncomputable def diffCDF {P : Type*} [Fintype P] [DecidableEq P] [PartialOrder P]
    (x y : P) (t : ℝ) : ℝ :=
  (∫⁻ z : PinCoord P x → ℝ,
    {z | pinVal x z y ≤ t}.indicator (pinnedDensity P x) z ∂volume).toReal / (linExtCard P : ℝ)

lemma diffCDF_logConcave {P : Type*} [Fintype P] [DecidableEq P] [PartialOrder P] (x y : P)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (t₀ t₁ : ℝ) :
    diffCDF x y t₀ ^ (1 - θ) * diffCDF x y t₁ ^ θ ≤ diffCDF x y ((1 - θ) * t₀ + θ * t₁) := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  let I : ℝ → ℝ≥0∞ := fun t =>
    ∫⁻ z : PinCoord P x → ℝ, {z | pinVal x z y ≤ t}.indicator (pinnedDensity P x) z ∂volume
  have hI_top : ∀ t, I t ≠ ⊤ := fun t => by
    have hle : I t ≤ ∫⁻ z, pinnedDensity P x z ∂volume :=
      lintegral_mono fun z => Set.indicator_le_self _ _ z
    rw [lintegral_pinnedDensity] at hle
    exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) hle
  let f₀ : (PinCoord P x → ℝ) → ℝ≥0∞ :=
    {z : PinCoord P x → ℝ | pinVal x z y ≤ t₀}.indicator (pinnedDensity P x)
  let f₁ : (PinCoord P x → ℝ) → ℝ≥0∞ :=
    {z : PinCoord P x → ℝ | pinVal x z y ≤ t₁}.indicator (pinnedDensity P x)
  let fm : (PinCoord P x → ℝ) → ℝ≥0∞ :=
    {z : PinCoord P x → ℝ | pinVal x z y ≤ (1 - θ) * t₀ + θ * t₁}.indicator (pinnedDensity P x)
  have hf₀ : Measurable f₀ :=
    (measurable_pinnedDensity P x).indicator (measurableSet_le (measurable_pinVal x y) measurable_const)
  have hf₁ : Measurable f₁ :=
    (measurable_pinnedDensity P x).indicator (measurableSet_le (measurable_pinVal x y) measurable_const)
  have hfm : Measurable fm :=
    (measurable_pinnedDensity P x).indicator (measurableSet_le (measurable_pinVal x y) measurable_const)
  have hPL : I t₀ ^ (1 - θ) * I t₁ ^ θ ≤ I ((1 - θ) * t₀ + θ * t₁) :=
    prekopa_leindler_fintype hθ0 hθ1 hf₀ hf₁ hfm (by
      intro z z'
      by_cases hz : pinVal x z y ≤ t₀ <;> by_cases hz' : pinVal x z' y ≤ t₁
      · have hz0 : z ∈ {z : PinCoord P x → ℝ | pinVal x z y ≤ t₀} := hz
        have hz1 : z' ∈ {z : PinCoord P x → ℝ | pinVal x z y ≤ t₁} := hz'
        have hcomb : (1 - θ) • z + θ • z' ∈ {z : PinCoord P x → ℝ | pinVal x z y ≤ (1 - θ) * t₀ + θ * t₁} := by
          change pinVal x ((1 - θ) • z + θ • z') y ≤ (1 - θ) * t₀ + θ * t₁
          have hlin : pinVal x ((1 - θ) • z + θ • z') y =
              (1 - θ) * pinVal x z y + θ * pinVal x z' y := by
            by_cases h : y = x <;> simp [pinVal, h]
          rw [hlin]
          nlinarith
        simp only [Set.indicator_of_mem hz0, Set.indicator_of_mem hz1, Set.indicator_of_mem hcomb]
        exact pinnedDensity_logConcave x hθ0 hθ1 z z'
      · have hz1 : z' ∉ {z : PinCoord P x → ℝ | pinVal x z y ≤ t₁} := hz'
        simp [Set.indicator_of_notMem hz1, ENNReal.zero_rpow_of_pos hθ0]
      · have hz0 : z ∉ {z : PinCoord P x → ℝ | pinVal x z y ≤ t₀} := hz
        simp [Set.indicator_of_notMem hz0, ENNReal.zero_rpow_of_pos h1θ]
      · have hz0 : z ∉ {z : PinCoord P x → ℝ | pinVal x z y ≤ t₀} := hz
        simp [Set.indicator_of_notMem hz0, ENNReal.zero_rpow_of_pos h1θ])
  have hI_real : (I t₀).toReal ^ (1 - θ) * (I t₁).toReal ^ θ ≤ (I ((1 - θ) * t₀ + θ * t₁)).toReal := by
    have h1 := ENNReal.toReal_mono (hI_top _) hPL
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at h1
    exact h1
  have hE : (0 : ℝ) < (linExtCard P : ℝ) := Nat.cast_pos.mpr (linExtCard_pos (P := P))
  dsimp only [diffCDF]
  rw [Real.div_rpow ENNReal.toReal_nonneg (le_of_lt hE),
    Real.div_rpow ENNReal.toReal_nonneg (le_of_lt hE)]
  have hden : (linExtCard P : ℝ) ^ (1 - θ) * (linExtCard P : ℝ) ^ θ = (linExtCard P : ℝ) := by
    rw [← Real.rpow_add hE, sub_add_cancel, Real.rpow_one]
  calc
    (I t₀).toReal ^ (1 - θ) / (linExtCard P : ℝ) ^ (1 - θ) *
      ((I t₁).toReal ^ θ / (linExtCard P : ℝ) ^ θ)
        = ((I t₀).toReal ^ (1 - θ) * (I t₁).toReal ^ θ) / (linExtCard P : ℝ) := by
            rw [div_mul_div_comm, hden]
    _ ≤ (I ((1 - θ) * t₀ + θ * t₁)).toReal / (linExtCard P : ℝ) :=
          div_le_div_of_nonneg_right hI_real (le_of_lt hE)

/-- Explicit formula for `diffCDF x y t` for `t ≥ 0` and `x ≠ y` in terms of `LinExt P` rank differences. -/
lemma diffCDF_nonneg_eq {P : Type*} [Fintype P] [DecidableEq P] [PartialOrder P]
    {x y : P} (hxy : x ≠ y) {t : ℝ} (ht : 0 ≤ t) :
    diffCDF x y t =
      probLt P y x +
        expect P (fun f : LinExt P =>
          if rank f x < rank f y then erlangCDF (rank f y - rank f x) t else 0) := by
  classical
  have hcell := lintegral_pinned x
    ({z : PinCoord P x → ℝ | pinVal x z y ≤ t}.indicator (fun _ => 1))
    (measurable_const.indicator (measurableSet_le (measurable_pinVal x y) measurable_const))
  have hlhs_eq : (fun z : PinCoord P x → ℝ =>
      {z | pinVal x z y ≤ t}.indicator (fun _ => 1) z * pinnedDensity P x z) =
      {z | pinVal x z y ≤ t}.indicator (pinnedDensity P x) := by
    ext z; by_cases h : pinVal x z y ≤ t <;> simp [h]
  rw [hlhs_eq] at hcell
  have hterm : ∀ f : LinExt P,
      ∫⁻ g : Fin (Fintype.card P + 1) → ℝ,
        {z | pinVal x z y ≤ t}.indicator (fun _ => 1) (pinnedMap x f g) *
          expWeight (Fintype.card P + 1) g ∂volume =
      ENNReal.ofReal
        ((if rank f y < rank f x then (1 : ℝ) else 0) +
         (if rank f x < rank f y then erlangCDF (rank f y - rank f x) t else 0)) := by
    intro f
    rcases lt_trichotomy (rank f x) (rank f y) with hlt | heq | hgt
    · let S : Finset (Fin (Fintype.card P + 1)) :=
        Finset.univ.filter fun i => (f.1 x).val < i.val ∧ i.val ≤ (f.1 y).val
      have hS_card : S.card = rank f y - rank f x := by
        have hlt' : (f.1 x).val < (f.1 y).val := by simp only [rank] at hlt; omega
        have hcard : S.card = (Finset.Ioc (f.1 x).val (f.1 y).val).card := by
          refine Finset.card_bij (fun i _ => i.val)
            (fun i hi => Finset.mem_Ioc.mpr (Finset.mem_filter.mp hi).2)
            (fun i₁ _ i₂ _ h => Fin.ext h)
            (fun k hk => ⟨⟨k, lt_of_le_of_lt (Finset.mem_Ioc.mp hk).2 (by have := (f.1 y).isLt; omega)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ioc.mp hk⟩, rfl⟩)
        rw [hcard, Nat.card_Ioc]
        simp only [rank]; omega
      have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
      have hdiff : ∀ g : Fin (Fintype.card P + 1) → ℝ,
          pinVal x (pinnedMap x f g) y = ∑ i ∈ S, g i := by
        intro g
        rw [pinVal_pinnedMap]
        have hsub : Finset.univ.filter (fun i : Fin (Fintype.card P + 1) => i.val ≤ (f.1 x).val) ⊆
            Finset.univ.filter (fun i : Fin (Fintype.card P + 1) => i.val ≤ (f.1 y).val) := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          simp only [rank] at hlt; omega
        have hsdiff : Finset.univ.filter (fun i : Fin (Fintype.card P + 1) => i.val ≤ (f.1 y).val) \
            Finset.univ.filter (fun i : Fin (Fintype.card P + 1) => i.val ≤ (f.1 x).val) = S := by
          ext i; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, S]
          omega
        rw [← Finset.sum_sdiff hsub, hsdiff]
        ring
      have hrew : (fun g : Fin (Fintype.card P + 1) → ℝ =>
          {z | pinVal x z y ≤ t}.indicator (fun _ => 1) (pinnedMap x f g) *
            expWeight (Fintype.card P + 1) g) =
          {g | ∑ i ∈ S, g i ≤ t}.indicator (expWeight (Fintype.card P + 1)) := by
        ext g
        by_cases h : ∑ i ∈ S, g i ≤ t
        · have h0 : g ∈ {g : Fin (Fintype.card P + 1) → ℝ | ∑ i ∈ S, g i ≤ t} := h
          have h' : pinnedMap x f g ∈ {z | pinVal x z y ≤ t} := by simpa [hdiff g] using h
          simp only [Set.indicator_of_mem h0, Set.indicator_of_mem h', one_mul]
        · have h0 : g ∉ {g : Fin (Fintype.card P + 1) → ℝ | ∑ i ∈ S, g i ≤ t} := h
          have h' : pinnedMap x f g ∉ {z | pinVal x z y ≤ t} := by simpa [hdiff g] using h
          simp only [Set.indicator_of_notMem h0, Set.indicator_of_notMem h', zero_mul]
      rw [hrew, lintegral_expWeight_subset_sum_le hS_ne t, hS_card]
      have hnot : ¬ rank f y < rank f x := not_lt.mpr (le_of_lt hlt)
      simp [hlt, hnot]
    · exfalso
      apply hxy
      exact f.1.injective (Fin.ext (by simp only [rank] at heq; omega))
    · have hrew : (fun g : Fin (Fintype.card P + 1) → ℝ =>
          {z | pinVal x z y ≤ t}.indicator (fun _ => 1) (pinnedMap x f g) *
            expWeight (Fintype.card P + 1) g) = expWeight (Fintype.card P + 1) := by
        ext g
        by_cases hpos : g ∈ Set.pi Set.univ fun _ : Fin (Fintype.card P + 1) => Set.Ioi (0 : ℝ)
        · have hsub : Finset.univ.filter (fun i : Fin (Fintype.card P + 1) => i.val ≤ (f.1 y).val) ⊆
              Finset.univ.filter (fun i : Fin (Fintype.card P + 1) => i.val ≤ (f.1 x).val) := by
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            simp only [rank] at hgt; omega
          have hle : ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card P + 1) => i.val ≤ (f.1 y).val), g i ≤
              ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card P + 1) => i.val ≤ (f.1 x).val), g i :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => le_of_lt (hpos i (Set.mem_univ _))
          have hmem : pinnedMap x f g ∈ {z | pinVal x z y ≤ t} := by
            change pinVal x (pinnedMap x f g) y ≤ t
            rw [pinVal_pinnedMap]
            linarith
          simp [Set.indicator_of_mem hmem]
        · simp [expWeight, Set.indicator_of_notMem hpos]
      rw [hrew, lintegral_expWeight]
      have hnot : ¬ rank f x < rank f y := not_lt.mpr (le_of_lt hgt)
      simp [hgt, hnot]
  simp_rw [hterm] at hcell
  have hnn : ∀ f : LinExt P,
      0 ≤ (if rank f y < rank f x then (1 : ℝ) else 0) +
          (if rank f x < rank f y then erlangCDF (rank f y - rank f x) t else 0) := by
    intro f
    refine add_nonneg (by split_ifs <;> norm_num) ?_
    split_ifs
    · exact erlangCDF_nonneg _ _
    · exact le_rfl
  rw [← ENNReal.ofReal_sum_of_nonneg fun f _ => hnn f] at hcell
  dsimp only [diffCDF]
  rw [hcell, ENNReal.toReal_ofReal (Finset.sum_nonneg fun f _ => hnn f)]
  rw [Finset.sum_add_distrib, add_div]
  congr 1
  · unfold probLt prob expect
    congr 1
    refine Finset.sum_congr rfl fun f _ => ?_
    have hiff : f.1 y < f.1 x ↔ rank f y < rank f x := by
      simp only [rank, Fin.lt_def]; omega
    simp [hiff]

/-- Explicit formula for `diffCDF x y (-s)` for `s > 0` and `x ≠ y`. -/
lemma diffCDF_neg_eq {P : Type*} [Fintype P] [DecidableEq P] [PartialOrder P]
    {x y : P} (hxy : x ≠ y) {s : ℝ} (hs : 0 < s) :
    diffCDF x y (-s) =
      expect P (fun f : LinExt P =>
        if rank f y < rank f x then 1 - erlangCDF (rank f x - rank f y) s else 0) := by
  classical
  have hcell := lintegral_pinned x
    ({z : PinCoord P x → ℝ | pinVal x z y ≤ -s}.indicator (fun _ => 1))
    (measurable_const.indicator (measurableSet_le (measurable_pinVal x y) measurable_const))
  have hlhs_eq : (fun z : PinCoord P x → ℝ =>
      {z | pinVal x z y ≤ -s}.indicator (fun _ => 1) z * pinnedDensity P x z) =
      {z | pinVal x z y ≤ -s}.indicator (pinnedDensity P x) := by
    ext z; by_cases h : pinVal x z y ≤ -s <;> simp [h]
  rw [hlhs_eq] at hcell
  have hterm : ∀ f : LinExt P,
      ∫⁻ g : Fin (Fintype.card P + 1) → ℝ,
        {z | pinVal x z y ≤ -s}.indicator (fun _ => 1) (pinnedMap x f g) *
          expWeight (Fintype.card P + 1) g ∂volume =
      ENNReal.ofReal
        (if rank f y < rank f x then 1 - erlangCDF (rank f x - rank f y) s else 0) := by
    intro f
    rcases lt_trichotomy (rank f y) (rank f x) with hlt | heq | hgt
    · let S : Finset (Fin (Fintype.card P + 1)) :=
        Finset.univ.filter fun i => (f.1 y).val < i.val ∧ i.val ≤ (f.1 x).val
      have hS_card : S.card = rank f x - rank f y := by
        have hlt' : (f.1 y).val < (f.1 x).val := by simp only [rank] at hlt; omega
        have hcard : S.card = (Finset.Ioc (f.1 y).val (f.1 x).val).card := by
          refine Finset.card_bij (fun i _ => i.val)
            (fun i hi => Finset.mem_Ioc.mpr (Finset.mem_filter.mp hi).2)
            (fun i₁ _ i₂ _ h => Fin.ext h)
            (fun k hk => ⟨⟨k, lt_of_le_of_lt (Finset.mem_Ioc.mp hk).2 (by have := (f.1 x).isLt; omega)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ioc.mp hk⟩, rfl⟩)
        rw [hcard, Nat.card_Ioc]
        simp only [rank]; omega
      have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
      have hdiff : ∀ g : Fin (Fintype.card P + 1) → ℝ,
          pinVal x (pinnedMap x f g) y = - ∑ i ∈ S, g i := by
        intro g
        rw [pinVal_pinnedMap]
        have hsub : Finset.univ.filter (fun i : Fin (Fintype.card P + 1) => i.val ≤ (f.1 y).val) ⊆
            Finset.univ.filter (fun i : Fin (Fintype.card P + 1) => i.val ≤ (f.1 x).val) := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          simp only [rank] at hlt; omega
        have hsdiff : Finset.univ.filter (fun i : Fin (Fintype.card P + 1) => i.val ≤ (f.1 x).val) \
            Finset.univ.filter (fun i : Fin (Fintype.card P + 1) => i.val ≤ (f.1 y).val) = S := by
          ext i; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, S]
          omega
        rw [← Finset.sum_sdiff hsub, hsdiff]
        ring
      have hrew : (fun g : Fin (Fintype.card P + 1) → ℝ =>
          {z | pinVal x z y ≤ -s}.indicator (fun _ => 1) (pinnedMap x f g) *
            expWeight (Fintype.card P + 1) g) =
          {g | s ≤ ∑ i ∈ S, g i}.indicator (expWeight (Fintype.card P + 1)) := by
        ext g
        by_cases h : s ≤ ∑ i ∈ S, g i
        · have h0 : g ∈ {g : Fin (Fintype.card P + 1) → ℝ | s ≤ ∑ i ∈ S, g i} := h
          have h' : pinnedMap x f g ∈ {z | pinVal x z y ≤ -s} := by
            change pinVal x (pinnedMap x f g) y ≤ -s
            rw [hdiff g]; linarith
          simp only [Set.indicator_of_mem h0, Set.indicator_of_mem h', one_mul]
        · have h0 : g ∉ {g : Fin (Fintype.card P + 1) → ℝ | s ≤ ∑ i ∈ S, g i} := h
          have h' : pinnedMap x f g ∉ {z | pinVal x z y ≤ -s} := by
            change ¬ pinVal x (pinnedMap x f g) y ≤ -s
            rw [hdiff g]; linarith
          simp only [Set.indicator_of_notMem h0, Set.indicator_of_notMem h', zero_mul]
      rw [hrew, lintegral_expWeight_subset_sum_ge hS_ne s, hS_card]
      simp [hlt]
    · exfalso
      apply hxy
      exact (f.1.injective (Fin.ext (by simp only [rank] at heq; omega))).symm
    · have hrew : ∀ g : Fin (Fintype.card P + 1) → ℝ,
          {z | pinVal x z y ≤ -s}.indicator (fun _ => 1) (pinnedMap x f g) *
            expWeight (Fintype.card P + 1) g = 0 := by
        intro g
        by_cases hpos : g ∈ Set.pi Set.univ fun _ : Fin (Fintype.card P + 1) => Set.Ioi (0 : ℝ)
        · have hsub : Finset.univ.filter (fun i : Fin (Fintype.card P + 1) => i.val ≤ (f.1 x).val) ⊆
              Finset.univ.filter (fun i : Fin (Fintype.card P + 1) => i.val ≤ (f.1 y).val) := by
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            simp only [rank] at hgt; omega
          have hle : ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card P + 1) => i.val ≤ (f.1 x).val), g i ≤
              ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card P + 1) => i.val ≤ (f.1 y).val), g i :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => le_of_lt (hpos i (Set.mem_univ _))
          have hnot : pinnedMap x f g ∉ {z | pinVal x z y ≤ -s} := by
            change ¬ pinVal x (pinnedMap x f g) y ≤ -s
            rw [pinVal_pinnedMap]; linarith
          simp [Set.indicator_of_notMem hnot]
        · simp [expWeight, Set.indicator_of_notMem hpos]
      simp_rw [hrew]
      rw [lintegral_zero]
      have hnot : ¬ rank f y < rank f x := not_lt.mpr (le_of_lt hgt)
      simp [hnot]
  simp_rw [hterm] at hcell
  have hnn : ∀ f : LinExt P,
      0 ≤ if rank f y < rank f x then 1 - erlangCDF (rank f x - rank f y) s else 0 := by
    intro f
    split_ifs
    · linarith [erlangCDF_le_one (rank f x - rank f y) s]
    · exact le_rfl
  rw [← ENNReal.ofReal_sum_of_nonneg fun f _ => hnn f] at hcell
  dsimp only [diffCDF]
  rw [hcell, ENNReal.toReal_ofReal (Finset.sum_nonneg fun f _ => hnn f)]
  rfl

lemma diffCDF_zero {P : Type*} [Fintype P] [DecidableEq P] [PartialOrder P]
    {x y : P} (hxy : x ≠ y) :
    diffCDF x y 0 = probLt P y x := by
  rw [diffCDF_nonneg_eq hxy le_rfl]
  have hzero : expect P (fun f : LinExt P =>
      if rank f x < rank f y then erlangCDF (rank f y - rank f x) 0 else 0) = 0 := by
    simp [expect, erlangCDF_of_nonpos _ le_rfl]
  rw [hzero, add_zero]

lemma diffCDF_pos_of_incomp {P : Type*} [Fintype P] [DecidableEq P] [PartialOrder P] {x y : P}
    (h1 : ¬ x ≤ y) (h2 : ¬ y ≤ x) (t : ℝ) : 0 < diffCDF x y t := by
  have hxy : x ≠ y := fun h => h1 (le_of_eq h)
  have hp : 0 < probLt P y x := probLt_pos_of_incomp h2 h1
  by_cases ht : 0 ≤ t
  · rw [diffCDF_nonneg_eq hxy ht]
    have hnn : 0 ≤ expect P (fun f : LinExt P =>
        if rank f x < rank f y then erlangCDF (rank f y - rank f x) t else 0) := by
      refine expect_nonneg fun f => ?_
      split_ifs
      · exact erlangCDF_nonneg _ _
      · exact le_rfl
    linarith
  · push Not at ht
    have hs : 0 < -t := neg_pos.mpr ht
    have heq : t = -(-t) := by ring
    rw [heq, diffCDF_neg_eq hxy hs]
    rw [probLt, prob_eq_expect] at hp
    unfold expect at hp
    have hex : ∃ f : LinExt P, f.1 y < f.1 x := by
      by_contra hall
      push Not at hall
      have hzero : (∑ f : LinExt P, if f.1 y < f.1 x then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun f _ => ?_
        simp [not_lt.mpr (hall f)]
      rw [hzero, zero_div] at hp
      exact lt_irrefl 0 hp
    obtain ⟨f₀, hf₀⟩ := hex
    have hf₀_rk : rank f₀ y < rank f₀ x := by
      simp only [rank]; exact Nat.add_lt_add_right hf₀ 1
    have hE : (0 : ℝ) < (linExtCard P : ℝ) := Nat.cast_pos.mpr (linExtCard_pos (P := P))
    unfold expect
    refine div_pos ?_ hE
    refine Finset.sum_pos' (fun f _ => ?_) ⟨f₀, Finset.mem_univ _, ?_⟩
    · split_ifs
      · linarith [erlangCDF_le_one (rank f x - rank f y) (-t)]
      · exact le_rfl
    · simp only [hf₀_rk, ↓reduceIte]
      have hk : 1 ≤ rank f₀ x - rank f₀ y := by omega
      linarith [erlangCDF_lt_one (rank f₀ x - rank f₀ y) hk (-t)]

lemma tendsto_diffCDF_deriv_right {P : Type*} [Fintype P] [DecidableEq P] [PartialOrder P]
    {x y : P} (hxy : x ≠ y) :
    Tendsto (fun t : ℝ => (diffCDF x y t - probLt P y x) / t) (𝓝[>] 0)
      (𝓝 (prob P (fun f : LinExt P => rank f y = rank f x + 1))) := by
  classical
  let g : LinExt P → ℝ → ℝ := fun f t =>
    if rank f x < rank f y then erlangCDF (rank f y - rank f x) t / t else 0
  have hterm : ∀ f : LinExt P,
      Tendsto (g f) (𝓝[>] 0) (𝓝 (if rank f y = rank f x + 1 then (1 : ℝ) else 0)) := by
    intro f
    by_cases hlt : rank f x < rank f y
    · by_cases heq : rank f y = rank f x + 1
      · have hsub : rank f y - rank f x = 1 := by omega
        simpa [g, hlt, heq, hsub] using tendsto_erlangCDF_div_t_one
      · have hge2 : 2 ≤ rank f y - rank f x := by omega
        simpa [g, hlt, heq] using tendsto_erlangCDF_div_t_ge_two hge2
    · have hne : rank f y ≠ rank f x + 1 := by omega
      simp [g, hlt, hne]
  have hsum := (tendsto_finset_sum_aux Finset.univ fun f _ => hterm f).div_const (linExtCard P : ℝ)
  have htarget : (∑ f : LinExt P, if rank f y = rank f x + 1 then (1 : ℝ) else 0) / (linExtCard P : ℝ) =
      prob P (fun f : LinExt P => rank f y = rank f x + 1) := by
    rw [prob_eq_expect]; rfl
  rw [htarget] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [diffCDF_nonneg_eq hxy (le_of_lt ht), add_sub_cancel_left]
  unfold expect
  rw [Finset.sum_div, Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun f _ => ?_
  dsimp only [g]
  split_ifs <;> ring

lemma tendsto_diffCDF_second_right {P : Type*} [Fintype P] [DecidableEq P] [PartialOrder P]
    {x y : P} (hxy : x ≠ y) :
    Tendsto
      (fun t : ℝ =>
        (diffCDF x y t - probLt P y x - prob P (fun f : LinExt P => rank f y = rank f x + 1) * t) /
          t ^ 2)
      (𝓝[>] 0)
      (𝓝 ((prob P (fun f : LinExt P => rank f y = rank f x + 2) -
           prob P (fun f : LinExt P => rank f y = rank f x + 1)) / 2)) := by
  classical
  let g : LinExt P → ℝ → ℝ := fun f t =>
    if rank f x < rank f y then
      (erlangCDF (rank f y - rank f x) t -
        (if rank f y = rank f x + 1 then (1 : ℝ) else 0) * t) / t ^ 2
    else 0
  have hterm : ∀ f : LinExt P,
      Tendsto (g f) (𝓝[>] 0)
        (𝓝 (((if rank f y = rank f x + 2 then (1 : ℝ) else 0) -
              (if rank f y = rank f x + 1 then (1 : ℝ) else 0)) / 2)) := by
    intro f
    by_cases hlt : rank f x < rank f y
    · by_cases h1 : rank f y = rank f x + 1
      · have hsub : rank f y - rank f x = 1 := by omega
        have h2 : rank f y ≠ rank f x + 2 := by omega
        have hfun : g f = fun t => (erlangCDF 1 t - t) / t ^ 2 := by
          ext t; simp [g, h1]
        have hlim : ((if rank f y = rank f x + 2 then (1 : ℝ) else 0) -
            (if rank f y = rank f x + 1 then (1 : ℝ) else 0)) / 2 = -(1 / 2) := by
          simp [h1]; ring
        rw [hfun, hlim]
        exact tendsto_erlangCDF_one_sub_t_div_sq
      · by_cases h2 : rank f y = rank f x + 2
        · have hsub : rank f y - rank f x = 2 := by omega
          simpa [g, hlt, h1, h2, hsub] using tendsto_erlangCDF_two_div_sq
        · have hge3 : 3 ≤ rank f y - rank f x := by omega
          simpa [g, hlt, h1, h2] using tendsto_erlangCDF_ge_three_div_sq hge3
    · have h1 : rank f y ≠ rank f x + 1 := by omega
      have h2 : rank f y ≠ rank f x + 2 := by omega
      simp [g, hlt, h1, h2]
  have hsum := (tendsto_finset_sum_aux Finset.univ fun f _ => hterm f).div_const (linExtCard P : ℝ)
  have htarget :
      (∑ f : LinExt P,
        ((if rank f y = rank f x + 2 then (1 : ℝ) else 0) -
         (if rank f y = rank f x + 1 then (1 : ℝ) else 0)) / 2) / (linExtCard P : ℝ) =
      (prob P (fun f : LinExt P => rank f y = rank f x + 2) -
       prob P (fun f : LinExt P => rank f y = rank f x + 1)) / 2 := by
    rw [prob_eq_expect, prob_eq_expect]
    unfold expect
    rw [← Finset.sum_div, Finset.sum_sub_distrib]
    ring
  rw [htarget] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [diffCDF_nonneg_eq hxy (le_of_lt ht), add_sub_cancel_left]
  rw [prob_eq_expect]
  unfold expect
  have hnum :
      (∑ f : LinExt P, if rank f x < rank f y then erlangCDF (rank f y - rank f x) t else 0) /
          (linExtCard P : ℝ) -
      (∑ f : LinExt P, if rank f y = rank f x + 1 then (1 : ℝ) else 0) / (linExtCard P : ℝ) * t =
      (∑ f : LinExt P,
        ((if rank f x < rank f y then erlangCDF (rank f y - rank f x) t else 0) -
         (if rank f y = rank f x + 1 then (1 : ℝ) else 0) * t)) / (linExtCard P : ℝ) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  rw [hnum, div_div, mul_comm (linExtCard P : ℝ) (t ^ 2), ← div_div]
  congr 1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun f _ => ?_
  dsimp only [g]
  by_cases hlt : rank f x < rank f y
  · simp [hlt]
  · have h1 : rank f y ≠ rank f x + 1 := by omega
    simp [hlt, h1]

/-- Exponential tangent upper bound from log-concavity:
for incomparable `x, y`, `F(t) ≤ p * exp(t / ℓ)` for all `t : ℝ`, where `p = Pr(y ◁ x)`,
`b = Pr(rank y = rank x + 1)`, and `ℓ = p / b`. -/
theorem diffCDF_le_exp {P : Type*} [Fintype P] [DecidableEq P] [PartialOrder P] {x y : P}
    (h1 : ¬ x ≤ y) (h2 : ¬ y ≤ x) (t : ℝ) :
    diffCDF x y t ≤
      probLt P y x * Real.exp (t / (probLt P y x / prob P (fun f : LinExt P => rank f y = rank f x + 1))) := by
  have hxy : x ≠ y := fun h => h1 (le_of_eq h)
  set p := probLt P y x
  set b := prob P (fun f : LinExt P => rank f y = rank f x + 1)
  set ℓ := p / b
  have hp : 0 < p := probLt_pos_of_incomp h2 h1
  have hb : 0 < b := prob_adj_pos h1 h2
  have hℓ : 0 < ℓ := div_pos hp hb
  let g : ℝ → ℝ := fun s => Real.log (diffCDF x y s)
  have hg_conc : ∀ (t₀ t₁ : ℝ) {θ : ℝ}, 0 < θ → θ < 1 →
      (1 - θ) * g t₀ + θ * g t₁ ≤ g ((1 - θ) * t₀ + θ * t₁) := by
    intro t₀ t₁ θ hθ0 hθ1
    have hpos0 : 0 < diffCDF x y t₀ := diffCDF_pos_of_incomp h1 h2 t₀
    have hpos1 : 0 < diffCDF x y t₁ := diffCDF_pos_of_incomp h1 h2 t₁
    have hprod_pos : 0 < diffCDF x y t₀ ^ (1 - θ) * diffCDF x y t₁ ^ θ :=
      mul_pos (Real.rpow_pos_of_pos hpos0 _) (Real.rpow_pos_of_pos hpos1 _)
    have hlog := Real.log_le_log hprod_pos (diffCDF_logConcave x y hθ0 hθ1 t₀ t₁)
    rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hpos0 _))
      (ne_of_gt (Real.rpow_pos_of_pos hpos1 _)),
      Real.log_rpow hpos0, Real.log_rpow hpos1] at hlog
    exact hlog
  -- Right derivative of `g` at `0` equals `b / p = 1 / ℓ`.
  have hg_deriv : Tendsto (fun h : ℝ => (g h - g 0) / h) (𝓝[>] 0) (𝓝 (1 / ℓ)) := by
    have hF_deriv := tendsto_diffCDF_deriv_right hxy
    have hF_cont : Tendsto (diffCDF x y) (𝓝[>] 0) (𝓝 p) := by
      have h0 : Tendsto (fun h : ℝ => (diffCDF x y h - p) / h * h + p) (𝓝[>] 0) (𝓝 (b * 0 + p)) :=
        (hF_deriv.mul (continuous_id.tendsto 0 |>.mono_left nhdsWithin_le_nhds)).add tendsto_const_nhds
      simp only [mul_zero, zero_add] at h0
      refine h0.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h hh
      have hne : h ≠ 0 := ne_of_gt hh
      field_simp [hne]
      ring
    let φ : ℝ → ℝ := fun u => if u = p then p⁻¹ else (Real.log u - Real.log p) / (u - p)
    have hφ_tend : Tendsto φ (𝓝 p) (𝓝 p⁻¹) := by
      have hd : HasDerivAt Real.log p⁻¹ p := Real.hasDerivAt_log hp.ne'
      have hsl := hd.tendsto_slope_zero
      have hsub : Tendsto (fun u : ℝ => u - p) (𝓝[≠] p) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hcont : Tendsto (fun u : ℝ => u - p) (𝓝[≠] p) (𝓝 (p - p)) :=
            ((continuous_id.sub continuous_const).tendsto p).mono_left nhdsWithin_le_nhds
          rwa [sub_self] at hcont
        · filter_upwards [self_mem_nhdsWithin] with u hu
          exact sub_ne_zero.mpr hu
      have hcomp := hsl.comp hsub
      have hne_tend : Tendsto φ (𝓝[≠] p) (𝓝 p⁻¹) := by
        refine hcomp.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with u hu
        have hne : u ≠ p := hu
        simp [φ, hne, smul_eq_mul, div_eq_inv_mul]
      rw [Metric.tendsto_nhds] at hne_tend ⊢
      intro ε hε
      filter_upwards [eventually_nhdsWithin_iff.mp (hne_tend ε hε)] with u hu
      by_cases hup : u = p
      · subst hup; simp [φ, hε]
      · exact hu hup
    have hprod := (hφ_tend.comp hF_cont).mul hF_deriv
    have hval : p⁻¹ * b = 1 / ℓ := by
      dsimp only [ℓ]; field_simp [hp.ne', hb.ne']
    rw [hval] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    dsimp only [g, φ, Function.comp]
    rw [diffCDF_zero hxy]
    have hp_eq : probLt P y x = p := rfl
    rw [hp_eq]
    by_cases hEq : diffCDF x y h = p
    · simp [hEq]
    · simp only [hEq, ↓reduceIte]
      have hne : diffCDF x y h - p ≠ 0 := sub_ne_zero.mpr hEq
      field_simp [hne]
  -- Deduce `g t ≤ g 0 + t / ℓ` for all `t : ℝ`.
  have hg_le : g t ≤ g 0 + t / ℓ := by
    rcases lt_trichotomy t 0 with htneg | rfl | htpos
    · have hbound : ∀ h : ℝ, 0 < h → (g h - g 0) / h ≤ (g 0 - g t) / (-t) := by
        intro h hh
        have hden : 0 < h - t := by linarith
        set θ := (-t) / (h - t)
        have hθ0 : 0 < θ := div_pos (by linarith) hden
        have hθ1 : θ < 1 := (div_lt_one hden).mpr (by linarith)
        have hcomb : (1 - θ) * t + θ * h = 0 := by
          dsimp only [θ]; field_simp [hden.ne']; ring
        have hc := hg_conc t h hθ0 hθ1
        rw [hcomb] at hc
        have h1θ : 1 - θ = h / (h - t) := by
          dsimp only [θ]; field_simp [hden.ne']; ring
        rw [h1θ] at hc
        have hmul : h * g t + (-t) * g h ≤ (h - t) * g 0 := by
          have := mul_le_mul_of_nonneg_right hc (le_of_lt hden)
          have hlhs : (h / (h - t) * g t + (-t) / (h - t) * g h) * (h - t) =
              h * g t + (-t) * g h := by
            field_simp [hden.ne']
          linarith
        rw [div_le_div_iff₀ hh (by linarith : 0 < -t)]
        nlinarith
      have hlim : 1 / ℓ ≤ (g 0 - g t) / (-t) :=
        le_of_tendsto hg_deriv (eventually_nhdsWithin_of_forall fun h hh => hbound h hh)
      have hmul := mul_le_mul_of_nonneg_right hlim (le_of_lt (neg_pos.mpr htneg))
      rw [div_mul_cancel₀ _ (ne_of_gt (neg_pos.mpr htneg))] at hmul
      linarith [show 1 / ℓ * -t = -(t / ℓ) by ring]
    · simp
    · have hbound : ∀ h ∈ Set.Ioo (0 : ℝ) t, (g t - g 0) / t ≤ (g h - g 0) / h := by
        intro h hh
        set θ := h / t
        have hθ0 : 0 < θ := div_pos hh.1 htpos
        have hθ1 : θ < 1 := (div_lt_one htpos).mpr hh.2
        have hcomb : (1 - θ) * 0 + θ * t = h := by
          dsimp only [θ]; field_simp [htpos.ne']; ring
        have hc := hg_conc 0 t hθ0 hθ1
        rw [hcomb] at hc
        have hmul : (t - h) * g 0 + h * g t ≤ t * g h := by
          have := mul_le_mul_of_nonneg_right hc (le_of_lt htpos)
          have hlhs : ((1 - h / t) * g 0 + h / t * g t) * t = (t - h) * g 0 + h * g t := by
            field_simp [htpos.ne']
          linarith
        rw [div_le_div_iff₀ htpos hh.1]
        nlinarith
      have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), (g t - g 0) / t ≤ (g h - g 0) / h := by
        filter_upwards [Ioo_mem_nhdsGT htpos] with h hh
        exact hbound h hh
      have hlim : (g t - g 0) / t ≤ 1 / ℓ := ge_of_tendsto hg_deriv hev
      have hmul := mul_le_mul_of_nonneg_right hlim (le_of_lt htpos)
      rw [div_mul_cancel₀ _ htpos.ne'] at hmul
      linarith [show 1 / ℓ * t = t / ℓ by ring]
  have hexp := Real.exp_le_exp.mpr hg_le
  rw [Real.exp_log (diffCDF_pos_of_incomp h1 h2 t), Real.exp_add,
    show g 0 = Real.log p by simp [g, diffCDF_zero hxy, p], Real.exp_log hp] at hexp
  exact hexp

/-- Log-concavity second-order bound: `b₂ ≤ b * (1 + 1 / ℓ)`. -/
theorem prob_diff_two_le {P : Type*} [Fintype P] [PartialOrder P] {x y : P}
    (h1 : ¬ x ≤ y) (h2 : ¬ y ≤ x) :
    prob P (fun f : LinExt P => rank f y = rank f x + 2) ≤
      prob P (fun f : LinExt P => rank f y = rank f x + 1) *
        (1 + 1 / (probLt P y x / prob P (fun f : LinExt P => rank f y = rank f x + 1))) := by
  classical
  have hxy : x ≠ y := fun h => h1 (le_of_eq h)
  set p := probLt P y x
  set b := prob P (fun f : LinExt P => rank f y = rank f x + 1)
  set b₂ := prob P (fun f : LinExt P => rank f y = rank f x + 2)
  set ℓ := p / b
  have hp : 0 < p := probLt_pos_of_incomp h2 h1
  have hb : 0 < b := prob_adj_pos h1 h2
  have hℓ : 0 < ℓ := div_pos hp hb
  have hexp_lim : Tendsto (fun u : ℝ => (Real.exp u - 1 - u) / u ^ 2) (𝓝[>] 0) (𝓝 (1 / 2 : ℝ)) := by
    have h1 := tendsto_erlangCDF_one_sub_t_div_sq
    have h2' := tendsto_erlangCDF_div_t_one
    have hexp0 : Tendsto Real.exp (𝓝[>] 0) (𝓝 1) := by
      simpa using Real.continuous_exp.tendsto 0 |>.mono_left nhdsWithin_le_nhds
    have hcomb : Tendsto
        (fun u : ℝ => Real.exp u * ((erlangCDF 1 u - u) / u ^ 2) +
          Real.exp u * (erlangCDF 1 u / u))
        (𝓝[>] 0) (𝓝 (1 * (-(1 / 2 : ℝ)) + 1 * 1)) :=
      (hexp0.mul h1).add (hexp0.mul h2')
    have hval : 1 * (-(1 / 2 : ℝ)) + 1 * 1 = (1 / 2 : ℝ) := by ring
    rw [hval] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hne : u ≠ 0 := ne_of_gt hu
    rw [erlangCDF_one (le_of_lt hu)]
    have heinv : Real.exp u * Real.exp (-u) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hnum : Real.exp u * (1 - Real.exp (-u) - u) + Real.exp u * (1 - Real.exp (-u)) * u =
        Real.exp u - 1 - u := by
      have h1 : Real.exp u * (1 - Real.exp (-u) - u) + Real.exp u * (1 - Real.exp (-u)) * u =
          Real.exp u - (1 + u) * (Real.exp u * Real.exp (-u)) := by ring
      rw [h1, heinv]; ring
    rw [← hnum]
    field_simp [hne]
  have hdiv_tend : Tendsto (fun t : ℝ => t / ℓ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (continuous_id.div_const ℓ).tendsto 0 |>.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact div_pos ht hℓ
  have hrhs_tend :
      Tendsto (fun t : ℝ => (p * Real.exp (t / ℓ) - p - b * t) / t ^ 2)
        (𝓝[>] 0) (𝓝 (p / ℓ ^ 2 * (1 / 2))) := by
    have h0 := ((hexp_lim.comp hdiv_tend).const_mul (p / ℓ ^ 2))
    rw [mul_comm] at h0
    have h0' := (hexp_lim.comp hdiv_tend).const_mul (p / ℓ ^ 2)
    refine h0'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htne : t ≠ 0 := ne_of_gt ht
    have hb_eq : b = p / ℓ := by dsimp only [ℓ]; field_simp [hp.ne', hb.ne']
    rw [hb_eq]
    dsimp only [Function.comp]
    field_simp [htne, hℓ.ne']
  have hlhs_tend := tendsto_diffCDF_second_right hxy
  have hle : (b₂ - b) / 2 ≤ p / ℓ ^ 2 * (1 / 2) := by
    refine le_of_tendsto_of_tendsto hlhs_tend hrhs_tend ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg t)
    have hle' : diffCDF x y t ≤ p * Real.exp (t / ℓ) := diffCDF_le_exp h1 h2 t
    change diffCDF x y t - p - b * t ≤ p * Real.exp (t / ℓ) - p - b * t
    linarith
  have hpℓ : p / ℓ ^ 2 = b / ℓ := by
    dsimp only [ℓ]; field_simp [hp.ne', hb.ne']
  rw [hpℓ] at hle
  linarith [show b * (1 + 1 / ℓ) = b + b / ℓ by ring]

/-- Negative-tail expectation bound from log-concavity: `E(-D)_+ ≤ p * ℓ`. -/
theorem expect_neg_diff_pos_le {P : Type*} [Fintype P] [PartialOrder P] {x y : P}
    (h1 : ¬ x ≤ y) (h2 : ¬ y ≤ x) :
    expect P (fun f : LinExt P => ((rank f x - rank f y : ℕ) : ℝ)) ≤
      probLt P y x * (probLt P y x / prob P (fun f : LinExt P => rank f y = rank f x + 1)) := by
  classical
  have hxy : x ≠ y := fun h => h1 (le_of_eq h)
  set p := probLt P y x
  set b := prob P (fun f : LinExt P => rank f y = rank f x + 1)
  set ℓ := p / b
  have hp : 0 < p := probLt_pos_of_incomp h2 h1
  have hb : 0 < b := prob_adj_pos h1 h2
  have hℓ : 0 < ℓ := div_pos hp hb
  have hI_eq :
      ∫ s in Set.Ioi (0 : ℝ), diffCDF x y (-s) ∂volume =
        expect P (fun f : LinExt P => ((rank f x - rank f y : ℕ) : ℝ)) := by
    have hcongr : Set.EqOn (fun s => diffCDF x y (-s))
        (fun s => (∑ f : LinExt P,
          if rank f y < rank f x then 1 - erlangCDF (rank f x - rank f y) s else 0) /
          (linExtCard P : ℝ)) (Set.Ioi 0) :=
      fun s hs => diffCDF_neg_eq hxy hs
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_div]
    have hint : ∀ f ∈ (Finset.univ : Finset (LinExt P)),
        IntegrableOn
          (fun s : ℝ => if rank f y < rank f x then 1 - erlangCDF (rank f x - rank f y) s else 0)
          (Set.Ioi 0) volume := by
      intro f _
      split_ifs
      · exact integrableOn_one_sub_erlangCDF _
      · exact integrableOn_zero
    rw [integral_finset_sum_aux Finset.univ hint]
    unfold expect
    congr 1
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hlt : rank f y < rank f x
    · simp only [hlt, ↓reduceIte, integral_one_sub_erlangCDF]
    · have hsub : rank f x - rank f y = 0 := by omega
      simp [hlt, hsub]
  have hint_lhs : IntegrableOn (fun s : ℝ => diffCDF x y (-s)) (Set.Ioi 0) volume := by
    have hsum : IntegrableOn
        (fun s : ℝ => (∑ f : LinExt P,
          if rank f y < rank f x then 1 - erlangCDF (rank f x - rank f y) s else 0) /
          (linExtCard P : ℝ)) (Set.Ioi 0) volume := by
      refine (integrable_finset_sum_aux Finset.univ fun f _ => ?_).div_const _
      split_ifs
      · exact integrableOn_one_sub_erlangCDF _
      · exact integrableOn_zero
    exact hsum.congr_fun (fun s hs => (diffCDF_neg_eq hxy hs).symm) measurableSet_Ioi
  -- Evaluate `∫_0^∞ p * exp(-s / ℓ) ds = p * ℓ`.
  have hderiv : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun u : ℝ => -(p * ℓ) * Real.exp (-u / ℓ)) (p * Real.exp (-s / ℓ)) s := by
    intro s _
    have hlin : HasDerivAt (fun u : ℝ => -u / ℓ) (-1 / ℓ) s := (hasDerivAt_neg s).div_const ℓ
    have hexp := (Real.hasDerivAt_exp (-s / ℓ)).comp s hlin
    have hmul : HasDerivAt (fun u : ℝ => -(p * ℓ) * Real.exp (-u / ℓ))
        (-(p * ℓ) * (Real.exp (-s / ℓ) * (-1 / ℓ))) s := hexp.const_mul (-(p * ℓ))
    convert hmul using 1
    field_simp [hℓ.ne']
  have htend : Tendsto (fun u : ℝ => -(p * ℓ) * Real.exp (-u / ℓ)) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun u : ℝ => u / ℓ) atTop atTop :=
      Filter.Tendsto.atTop_div_const hℓ tendsto_id
    have hneg : Tendsto (fun u : ℝ => -u / ℓ) atTop atBot := by
      have := tendsto_neg_atTop_atBot.comp hdiv
      refine this.congr fun u => by simp [neg_div]
    have hexp0 : Tendsto (fun u : ℝ => Real.exp (-u / ℓ)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hneg
    simpa using hexp0.const_mul (-(p * ℓ))
  have hint_rhs : IntegrableOn (fun s : ℝ => p * Real.exp (-s / ℓ)) (Set.Ioi 0) volume :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv
      (fun s _ => mul_nonneg (le_of_lt hp) (le_of_lt (Real.exp_pos _))) htend
  have hI_rhs : ∫ s in Set.Ioi (0 : ℝ), p * Real.exp (-s / ℓ) ∂volume = p * ℓ := by
    have h := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
      (fun s _ => mul_nonneg (le_of_lt hp) (le_of_lt (Real.exp_pos _))) htend
    simp only [neg_zero, zero_div, Real.exp_zero, mul_one] at h
    linarith
  have hmono : ∫ s in Set.Ioi (0 : ℝ), diffCDF x y (-s) ∂volume ≤
      ∫ s in Set.Ioi (0 : ℝ), p * Real.exp (-s / ℓ) ∂volume :=
    setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi fun s _ => diffCDF_le_exp h1 h2 (-s)
  rw [hI_eq, hI_rhs] at hmono
  exact hmono

/-- Universal exponential-tail gap lower bound (Eq. (3.1)):
for EVERY incomparable pair `x, y` (valid for ALL `p ∈ (0, 1)`),
`h_y - h_x ≥ ℓ * (log (1 / p) - 1)` where `p = Pr(y ◁ x)`, `b = Pr(rank y = rank x + 1)`, `ℓ = p / b`. -/
theorem expRank_sub_ge_ell_log {P : Type*} [Fintype P] [PartialOrder P] {x y : P}
    (h1 : ¬ x ≤ y) (h2 : ¬ y ≤ x) :
    (probLt P y x / prob P (fun f : LinExt P => rank f y = rank f x + 1)) *
      (Real.log (1 / probLt P y x) - 1) ≤ expRank P y - expRank P x := by
  classical
  have hxy : x ≠ y := fun h => h1 (le_of_eq h)
  set p := probLt P y x
  set b := prob P (fun f : LinExt P => rank f y = rank f x + 1)
  set ℓ := p / b
  have hp0 : 0 < p := probLt_pos_of_incomp h2 h1
  have hq0 : 0 < probLt P x y := probLt_pos_of_incomp h1 h2
  have hsum_pq : probLt P x y + p = 1 := probLt_add_probLt_symm hxy
  have hp1 : p < 1 := by linarith
  have hb0 : 0 < b := prob_adj_pos h1 h2
  have hℓ0 : 0 < ℓ := div_pos hp0 hb0
  -- Split `expRank P y - expRank P x = E(D)_+ - E(-D)_+`.
  have hsplit : expRank P y - expRank P x =
      expect P (fun f : LinExt P => ((rank f y - rank f x : ℕ) : ℝ)) -
      expect P (fun f : LinExt P => ((rank f x - rank f y : ℕ) : ℝ)) := by
    unfold expRank
    rw [← expect_sub, ← expect_sub]
    congr 1; ext f
    by_cases hle : rank f x ≤ rank f y
    · have h0 : rank f x - rank f y = 0 := Nat.sub_eq_zero_of_le hle
      rw [h0, Nat.cast_zero, sub_zero, Nat.cast_sub hle]
    · push Not at hle
      have h0 : rank f y - rank f x = 0 := Nat.sub_eq_zero_of_le (le_of_lt hle)
      rw [h0, Nat.cast_zero, zero_sub, Nat.cast_sub (le_of_lt hle)]
      ring
  -- Express `E(D)_+ = ∫_0^∞ (1 - diffCDF x y t) dt`.
  have h1sub : ∀ {t : ℝ}, 0 ≤ t →
      1 - diffCDF x y t =
        expect P (fun f : LinExt P =>
          if rank f x < rank f y then 1 - erlangCDF (rank f y - rank f x) t else 0) := by
    intro t ht
    rw [diffCDF_nonneg_eq hxy ht]
    have h1eq : (1 : ℝ) - probLt P y x = probLt P x y := by linarith
    have hpxy : probLt P x y = expect P (fun f : LinExt P => if rank f x < rank f y then (1 : ℝ) else 0) := by
      unfold probLt prob expect
      congr 1
      refine Finset.sum_congr rfl fun f _ => ?_
      have hiff : f.1 x < f.1 y ↔ rank f x < rank f y := by
        simp only [rank, Fin.lt_def]; omega
      simp [hiff]
    rw [show 1 - (probLt P y x + expect P (fun f : LinExt P =>
        if rank f x < rank f y then erlangCDF (rank f y - rank f x) t else 0)) =
      (1 - probLt P y x) - expect P (fun f : LinExt P =>
        if rank f x < rank f y then erlangCDF (rank f y - rank f x) t else 0) by ring,
      h1eq, hpxy, ← expect_sub]
    congr 1; ext f
    split_ifs <;> ring
  have hint_pos : IntegrableOn (fun t : ℝ => 1 - diffCDF x y t) (Set.Ioi 0) volume := by
    have hsum : IntegrableOn
        (fun t : ℝ => (∑ f : LinExt P,
          if rank f x < rank f y then 1 - erlangCDF (rank f y - rank f x) t else 0) /
          (linExtCard P : ℝ)) (Set.Ioi 0) volume := by
      refine (integrable_finset_sum_aux Finset.univ fun f _ => ?_).div_const _
      split_ifs
      · exact integrableOn_one_sub_erlangCDF _
      · exact integrableOn_zero
    exact hsum.congr_fun (fun t ht => (h1sub (le_of_lt ht)).symm) measurableSet_Ioi
  have hI_pos :
      ∫ t in Set.Ioi (0 : ℝ), (1 - diffCDF x y t) ∂volume =
        expect P (fun f : LinExt P => ((rank f y - rank f x : ℕ) : ℝ)) := by
    have hcongr : Set.EqOn (fun t => 1 - diffCDF x y t)
        (fun t => (∑ f : LinExt P,
          if rank f x < rank f y then 1 - erlangCDF (rank f y - rank f x) t else 0) /
          (linExtCard P : ℝ)) (Set.Ioi 0) :=
      fun t ht => h1sub (le_of_lt ht)
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_div]
    have hint : ∀ f ∈ (Finset.univ : Finset (LinExt P)),
        IntegrableOn
          (fun t : ℝ => if rank f x < rank f y then 1 - erlangCDF (rank f y - rank f x) t else 0)
          (Set.Ioi 0) volume := by
      intro f _
      split_ifs
      · exact integrableOn_one_sub_erlangCDF _
      · exact integrableOn_zero
    rw [integral_finset_sum_aux Finset.univ hint]
    unfold expect
    congr 1
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hlt : rank f x < rank f y
    · simp only [hlt, ↓reduceIte, integral_one_sub_erlangCDF]
    · have hsub : rank f y - rank f x = 0 := by omega
      simp [hlt, hsub]
  -- Lower bound `∫_0^∞ (1 - F(t)) dt ≥ ∫_0^{t₀} (1 - p * exp(t / ℓ)) dt` with `t₀ = ℓ * log(1 / p)`.
  set t₀ : ℝ := ℓ * Real.log (1 / p)
  have ht₀_pos : 0 < t₀ := mul_pos hℓ0 (Real.log_pos ((one_lt_div hp0).mpr hp1))
  have hnn_1sub : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ 1 - diffCDF x y t := by
    intro t ht
    rw [h1sub (le_of_lt ht)]
    refine expect_nonneg fun f => ?_
    split_ifs
    · linarith [erlangCDF_le_one (rank f y - rank f x) t]
    · exact le_rfl
  have hI_trunc :
      ∫ t in Set.Ioc (0 : ℝ) t₀, (1 - diffCDF x y t) ∂volume ≤
        ∫ t in Set.Ioi (0 : ℝ), (1 - diffCDF x y t) ∂volume :=
    setIntegral_mono_set hint_pos (ae_restrict_of_forall_mem measurableSet_Ioi hnn_1sub)
      (Eventually.of_forall Set.Ioc_subset_Ioi_self)
  have hint_exp : IntegrableOn (fun t : ℝ => 1 - p * Real.exp (t / ℓ)) (Set.Ioc 0 t₀) volume :=
    (continuous_const.sub (continuous_const.mul
      (Real.continuous_exp.comp (continuous_id.div_const ℓ)))).continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hI_exp_le :
      ∫ t in Set.Ioc (0 : ℝ) t₀, (1 - p * Real.exp (t / ℓ)) ∂volume ≤
        ∫ t in Set.Ioc (0 : ℝ) t₀, (1 - diffCDF x y t) ∂volume :=
    setIntegral_mono_on hint_exp (hint_pos.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc
      fun t _ => by
        have hle' : diffCDF x y t ≤ p * Real.exp (t / ℓ) := diffCDF_le_exp h1 h2 t
        linarith
  have hI_exp_val :
      ∫ t in Set.Ioc (0 : ℝ) t₀, (1 - p * Real.exp (t / ℓ)) ∂volume =
        ℓ * (Real.log (1 / p) - 1) + p * ℓ := by
    rw [← intervalIntegral.integral_of_le (le_of_lt ht₀_pos)]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) t₀,
        HasDerivAt (fun u : ℝ => u - p * ℓ * Real.exp (u / ℓ))
          (1 - p * Real.exp (t / ℓ)) t := by
      intro t _
      have hlin : HasDerivAt (fun u : ℝ => u / ℓ) (1 / ℓ) t := by
        simpa using (hasDerivAt_id t).div_const ℓ
      have hexp := (Real.hasDerivAt_exp (t / ℓ)).comp t hlin
      have hmul := hexp.const_mul (p * ℓ)
      have hsub : HasDerivAt (fun u : ℝ => u - p * ℓ * Real.exp (u / ℓ))
          (1 - p * ℓ * (Real.exp (t / ℓ) * (1 / ℓ))) t := (hasDerivAt_id t).sub hmul
      convert hsub using 1
      field_simp [hℓ0.ne']
    have hint_u : IntervalIntegrable (fun t : ℝ => 1 - p * Real.exp (t / ℓ)) volume 0 t₀ :=
      (continuous_const.sub (continuous_const.mul
        (Real.continuous_exp.comp (continuous_id.div_const ℓ)))).intervalIntegrable 0 t₀
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_u]
    have hexp_t0 : Real.exp (t₀ / ℓ) = 1 / p := by
      dsimp only [t₀]
      rw [mul_div_cancel_left₀ _ hℓ0.ne', Real.exp_log (div_pos zero_lt_one hp0)]
    rw [hexp_t0, zero_div, Real.exp_zero]
    dsimp only [t₀]
    field_simp [hp0.ne']
    ring
  have hneg := expect_neg_diff_pos_le h1 h2
  linarith [hI_exp_le.trans hI_trunc, hI_pos, hI_exp_val, hsplit, hneg]

end PosetNeighbors0311

