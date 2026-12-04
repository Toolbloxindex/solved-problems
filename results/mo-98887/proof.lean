import OMAStatements.S_mo_98887

open MeasureTheory ProbabilityTheory Set Filter OMA.S_mo_98887
open scoped ENNReal

namespace OMA.Mo98887

noncomputable local instance : MeasurableSpace Path := borel Path
local instance : BorelSpace Path := ⟨rfl⟩

private def Coupled {X : Type*} [MeasurableSpace X] (γ : Measure (X × X))
    (μ ν : Measure X) : Prop :=
  IsProbabilityMeasure γ ∧ γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν

private def costs {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    (q : X × X → ℝ) : Set ℝ :=
  {a | ∃ γ : Measure (X × X), IsProbabilityMeasure γ ∧
    γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν ∧ Integrable q γ ∧ a = ∫ z, q z ∂γ}

private lemma transport_def {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    (q : X × X → ℝ) : transport μ ν q = Real.sqrt (sInf (costs μ ν q)) := rfl

private lemma cost_mem {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    {γ : Measure (X × X)} {q : X × X → ℝ} (h : Coupled γ μ ν)
    (hq : Integrable q γ) : (∫ z, q z ∂γ) ∈ costs μ ν q :=
  ⟨γ, h.1, h.2.1, h.2.2, hq, rfl⟩

private lemma costs_bdd {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    {q : X × X → ℝ} (hq : ∀ z, 0 ≤ q z) : BddBelow (costs μ ν q) := by
  refine ⟨0, ?_⟩
  rintro a ⟨γ, _, _, _, _, rfl⟩
  exact integral_nonneg hq

private lemma transport_le_cost {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} {q : X × X → ℝ} (hq : ∀ z, 0 ≤ q z)
    {γ : Measure (X × X)} (hγ : Coupled γ μ ν) (hi : Integrable q γ) :
    transport μ ν q ≤ Real.sqrt (∫ z, q z ∂γ) :=
  Real.sqrt_le_sqrt (csInf_le (costs_bdd μ ν hq) (cost_mem hγ hi))

private lemma transport_bound {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) (ρ ξ : Measure Y) (q : X × X → ℝ) (r : Y × Y → ℝ) (B : ℝ)
    (hne : (costs ρ ξ r).Nonempty)
    (h : ∀ a ∈ costs ρ ξ r, transport μ ν q ≤ Real.sqrt a + B) :
    transport μ ν q ≤ transport ρ ξ r + B := by
  by_contra! hlt
  have hp : 0 < transport μ ν q - B := by
    have := Real.sqrt_nonneg (sInf (costs ρ ξ r))
    rw [transport_def] at hlt
    linarith
  have hu : (transport μ ν q - B) ^ 2 ≤ sInf (costs ρ ξ r) := by
    apply le_csInf hne
    intro a ha
    have he := h a ha
    have ha0 : 0 ≤ a := by
      by_contra! hn
      rw [Real.sqrt_eq_zero_of_nonpos hn.le] at he
      linarith
    nlinarith [Real.sq_sqrt ha0, Real.sqrt_nonneg a]
  have hv := Real.sqrt_le_sqrt hu
  rw [Real.sqrt_sq hp.le, ← transport_def] at hv
  linarith

private noncomputable def L2 {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ) : ℝ :=
  Real.sqrt (∫ x, f x ^ 2 ∂μ)

private lemma l2_nonneg {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ) : 0 ≤ L2 μ f :=
  Real.sqrt_nonneg _

private lemma l2_sq {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) :
    (L2 μ f) ^ 2 = ∫ x, f x ^ 2 ∂μ :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

private lemma l2_elpnorm {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ) (hf : MemLp f 2 μ) : L2 μ f = (eLpNorm f 2 μ).toReal := by
  have hi := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  unfold L2
  rw [Real.sqrt_eq_rpow, eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num),
    ← ENNReal.toReal_rpow]
  norm_num only [ENNReal.toReal_ofNat]
  congr 1
  have he : (fun x => ‖f x‖ₑ ^ (2 : ℝ)) = fun x => ENNReal.ofReal (f x ^ 2) := by
    funext x
    rw [ENNReal.rpow_ofNat, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    simp [Real.norm_eq_abs]
  rw [he, ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]

private lemma l2_add {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    L2 μ (f + g) ≤ L2 μ f + L2 μ g := by
  rw [l2_elpnorm μ _ (hf.add hg), l2_elpnorm μ _ hf, l2_elpnorm μ _ hg,
    ← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le hf.aestronglyMeasurable hg.aestronglyMeasurable (by norm_num))

private lemma l2_neg {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) :
    L2 μ (-f) = L2 μ f := by
  simp [L2]

private lemma l2_dist {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g p q : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hp : MemLp p 2 μ) (hq : MemLp q 2 μ) :
    L2 μ (f - g) ≤ L2 μ (p - q) + L2 μ (f - p) + L2 μ (g - q) := by
  rw [show f - g = (p - q + (f - p)) + -(g - q) by ext a; simp <;> ring]
  calc
    _ ≤ L2 μ (p - q + (f - p)) + L2 μ (-(g - q)) :=
      l2_add ((hp.sub hq).add (hf.sub hp)) (hg.sub hq).neg
    _ ≤ _ := by
      rw [l2_neg]
      exact add_le_add_left (l2_add (hp.sub hq) (hf.sub hp)) _

private noncomputable def seg (T : ℝ) : Measure ℝ := volume.restrict (Ioc 0 T)

private instance (T : ℝ) : IsFiniteMeasure (seg T) := by
  unfold seg
  infer_instance

private lemma ae_seg {T : ℝ} : ∀ᵐ t ∂seg T, t ∈ Ioc 0 T :=
  ae_restrict_mem measurableSet_Ioc

private lemma eval_cont : Continuous (fun z : ℝ × Path => z.2 z.1) := by
  fun_prop

private lemma eval_meas (t : ℝ) : Measurable (fun f : Path => f t) :=
  (eval_cont.comp (continuous_const.prodMk continuous_id)).measurable

private lemma time_memLp {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {T B : ℝ} {F : ℝ × X → ℝ} (hF : Measurable F)
    (h : ∀ t ∈ Ioc 0 T, MemLp (fun x => F (t,x)) 2 μ ∧ (∫ x, F (t,x) ^ 2 ∂μ) ≤ B) :
    MemLp F 2 ((seg T).prod μ) := by
  apply (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).mpr
  have hm : Measurable (fun z => F z ^ 2) := hF.pow_const 2
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_seg (T := T)] with t ht
    exact (memLp_two_iff_integrable_sq (h t ht).1.aestronglyMeasurable).mp (h t ht).1
  · apply (integrable_const B).mono'
    · exact (hm.norm.stronglyMeasurable.integral_prod_right).aestronglyMeasurable
    · filter_upwards [ae_seg (T := T)] with t ht
      have hs : (fun y => ‖F (t,y) ^ 2‖) = fun y => F (t,y) ^ 2 := by
        funext y
        exact Real.norm_of_nonneg (sq_nonneg _)
      rw [hs, Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
      exact (h t ht).2

private lemma path_slice {μ : Measure Path} {T C t : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    (hμ : IncrementBound T C μ) (ht : t ∈ Icc 0 T) :
    MemLp (fun f : Path => f t) 2 μ ∧
      (∫ f : Path, (f t) ^ 2 ∂μ) ≤ 2 * (C * T + ∫ f : Path, (f 0) ^ 2 ∂μ) := by
  have h0 := (memLp_two_iff_integrable_sq (eval_meas 0).aestronglyMeasurable).mpr hμ.1
  have hh := hμ.2 t ht 0 ⟨le_rfl, hT.le⟩
  have hd := (memLp_two_iff_integrable_sq
    ((eval_meas t).sub (eval_meas 0)).aestronglyMeasurable).mpr hh.1
  have hf : MemLp (fun f : Path => f t) 2 μ := by
    convert hd.add h0 using 1
    ext f
    simp
  refine ⟨hf, ?_⟩
  have he := integral_mono ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf)
    ((hh.1.add hμ.1).const_mul 2)
    (fun f => show (f t) ^ 2 ≤ 2 * ((f t - f 0) ^ 2 + (f 0) ^ 2) by
      nlinarith [sq_nonneg (f t - 2 * f 0)])
  change (∫ f : Path, (f t) ^ 2 ∂μ) ≤
    ∫ f : Path, 2 * ((f t - f 0) ^ 2 + (f 0) ^ 2) ∂μ at he
  rw [integral_const_mul, integral_add hh.1 hμ.1] at he
  have hb := hh.2
  rw [sub_zero, abs_of_nonneg ht.1] at hb
  linarith [mul_le_mul_of_nonneg_left ht.2 hC, hb]

private lemma path_memLp {μ : Measure Path} [IsProbabilityMeasure μ]
    {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C) (hμ : IncrementBound T C μ) :
    MemLp (fun z : ℝ × Path => z.2 z.1) 2 ((seg T).prod μ) :=
  time_memLp eval_cont.measurable (fun t ht => path_slice hT hC hμ ⟨ht.1.le, ht.2⟩)

private lemma map_prob {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] {g : X → Y} (hg : Measurable g) :
    IsProbabilityMeasure (μ.map g) := by
  constructor
  rw [Measure.map_apply hg MeasurableSet.univ]
  simp

private lemma coupled_prod {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : Coupled (μ.prod ν) μ ν :=
  ⟨inferInstance, Measure.fst_prod, Measure.snd_prod⟩

private lemma coupled_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ ν : Measure X} {γ : Measure (X × X)} (hγ : Coupled γ μ ν)
    {g : X → Y} (hg : Measurable g) :
    Coupled (γ.map (fun z => (g z.1, g z.2))) (μ.map g) (ν.map g) := by
  letI := hγ.1
  have hm : Measurable (fun z : X × X => (g z.1, g z.2)) :=
    (hg.comp measurable_fst).prodMk (hg.comp measurable_snd)
  refine ⟨map_prob γ hm, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hm, ← hγ.2.1, Measure.map_map hg measurable_fst]
    rfl
  · rw [Measure.map_map measurable_snd hm, ← hγ.2.2, Measure.map_map hg measurable_snd]
    rfl

private lemma time_preserving {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] (T : ℝ)
    {g : X → Y} (hg : Measurable g) (hm : μ.map g = ν) :
    MeasurePreserving (fun z : ℝ × X => (z.1, g z.2)) ((seg T).prod μ) ((seg T).prod ν) :=
  (MeasurePreserving.id (seg T)).prod ⟨hg, hm⟩

private lemma time_l2_comp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] (T : ℝ)
    {g : X → Y} (hg : Measurable g) (hm : μ.map g = ν)
    {F : ℝ × Y → ℝ} (hF : Measurable F) :
    L2 ((seg T).prod μ) (fun z => F (z.1, g z.2)) = L2 ((seg T).prod ν) F := by
  have hp := time_preserving T hg hm
  unfold L2
  congr 1
  rw [← hp.map_eq]
  exact (integral_map hp.measurable.aemeasurable
    (hF.pow_const 2).aestronglyMeasurable).symm

private lemma time_integral {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {T : ℝ} {F : ℝ × X → ℝ} (hT : 0 ≤ T) (hF : MemLp F 2 ((seg T).prod μ)) :
    Integrable (fun x => ∫ t in (0 : ℝ)..T, F (t,x) ^ 2) μ ∧
    (∫ x, (∫ t in (0 : ℝ)..T, F (t,x) ^ 2) ∂μ) = (L2 ((seg T).prod μ) F) ^ 2 := by
  have hs := (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).mp hF
  simp only [intervalIntegral.integral_of_le hT, l2_sq]
  refine ⟨hs.swap.integral_prod_left, ?_⟩
  have hsw : Integrable (fun z : X × ℝ => F (z.2,z.1) ^ 2) (μ.prod (seg T)) := hs.swap
  change (∫ x, ∫ t, F (t,x) ^ 2 ∂seg T ∂μ) = _
  exact (integral_prod _ hsw).symm.trans (integral_prod_swap (fun z => F z ^ 2))

private lemma path_pair {μ ν : Measure Path} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {γ : Measure (Path × Path)} {T : ℝ} (hT : 0 ≤ T) (hγ : Coupled γ μ ν)
    (hμ : MemLp (fun z : ℝ × Path => z.2 z.1) 2 ((seg T).prod μ))
    (hν : MemLp (fun z : ℝ × Path => z.2 z.1) 2 ((seg T).prod ν)) :
    Integrable (pathCost T) γ ∧
      Real.sqrt (∫ z, pathCost T z ∂γ) =
        L2 ((seg T).prod γ) (fun z => z.2.1 z.1 - z.2.2 z.1) := by
  letI := hγ.1
  have hl := hμ.comp_measurePreserving (time_preserving T measurable_fst hγ.2.1)
  have hr := hν.comp_measurePreserving (time_preserving T measurable_snd hγ.2.2)
  have hi : MemLp (fun z : ℝ × (Path × Path) => z.2.1 z.1 - z.2.2 z.1)
      2 ((seg T).prod γ) := hl.sub hr
  have h := time_integral hT hi
  refine ⟨h.1, ?_⟩
  unfold pathCost
  rw [h.2, Real.sqrt_sq (l2_nonneg _ _)]

private lemma pathCost_nonneg {T : ℝ} (hT : 0 ≤ T) (z : Path × Path) :
    0 ≤ pathCost T z := by
  unfold pathCost
  rw [intervalIntegral.integral_of_le hT]
  exact integral_nonneg (fun _ => sq_nonneg _)

private lemma lift_coupling {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] [MeasurableSpace Y] [MeasurableEq Y]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {g : X → Y} (hg : Measurable g) (η : Measure (Y × Y))
    (hη : Coupled η (μ.map g) (ν.map g)) :
    ∃ γ : Measure (X × X), Coupled γ μ ν ∧
      γ.map (fun z => (g z.1, g z.2)) = η := by
  letI := hη.1
  let κ := condDistrib (id : X → X) g μ
  let κ₂ := condDistrib (id : X → X) g ν
  let ρ := η ⊗ₘ (κ ∥ₖ κ₂)
  let p : (Y × Y) × (X × X) → Y × X := fun z => (z.1.1, z.2.1)
  let q : (Y × Y) × (X × X) → Y × X := fun z => (z.1.2, z.2.2)
  have hp : Measurable p :=
    (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
  have hq : Measurable q :=
    (measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)
  have hj : Measurable (fun x : X => (g x,x)) := hg.prodMk measurable_id
  have hlaw₁ : μ.map g ⊗ₘ κ = μ.map (fun x => (g x, x)) :=
    compProd_map_condDistrib measurable_id.aemeasurable
  have hlaw₂ : ν.map g ⊗ₘ κ₂ = ν.map (fun x => (g x, x)) :=
    compProd_map_condDistrib measurable_id.aemeasurable
  have hleft : ρ.map p = μ.map (fun x => (g x,x)) := by
    rw [← hlaw₁]
    ext s hs
    rw [Measure.map_apply hp hs, Measure.compProd_apply (hp hs), Measure.compProd_apply hs]
    calc
      _ = ∫⁻ y : Y × Y, (κ y.1) (Prod.mk y.1 ⁻¹' s) ∂η := by
        apply lintegral_congr
        intro y
        rw [Kernel.parallelComp_apply]
        have he : MeasurableSet (Prod.mk y.1 ⁻¹' s) :=
          (measurable_const.prodMk measurable_id) hs
        change ((κ y.1).prod (κ₂ y.2)) (Prod.fst ⁻¹' (Prod.mk y.1 ⁻¹' s)) = _
        rw [← Measure.map_apply measurable_fst he]
        exact congrArg (fun m : Measure X => m (Prod.mk y.1 ⁻¹' s))
          (Measure.fst_prod (μ := κ y.1) (ν := κ₂ y.2))
      _ = _ := by
        rw [← hη.2.1, lintegral_map (Kernel.measurable_kernel_prodMk_left hs) measurable_fst]
  have hright : ρ.map q = ν.map (fun x => (g x,x)) := by
    rw [← hlaw₂]
    ext s hs
    rw [Measure.map_apply hq hs, Measure.compProd_apply (hq hs), Measure.compProd_apply hs]
    calc
      _ = ∫⁻ y : Y × Y, (κ₂ y.2) (Prod.mk y.2 ⁻¹' s) ∂η := by
        apply lintegral_congr
        intro y
        rw [Kernel.parallelComp_apply]
        have he : MeasurableSet (Prod.mk y.2 ⁻¹' s) :=
          (measurable_const.prodMk measurable_id) hs
        change ((κ y.1).prod (κ₂ y.2)) (Prod.snd ⁻¹' (Prod.mk y.2 ⁻¹' s)) = _
        rw [← Measure.map_apply measurable_snd he]
        exact congrArg (fun m : Measure X => m (Prod.mk y.2 ⁻¹' s))
          (Measure.snd_prod (μ := κ y.1) (ν := κ₂ y.2))
      _ = _ := by
        rw [← hη.2.2, lintegral_map (Kernel.measurable_kernel_prodMk_left hs) measurable_snd]
  have hS : MeasurableSet {z : Y × X | g z.2 = z.1} :=
    measurableSet_eq_fun (hg.comp measurable_snd) measurable_fst
  have graph₁ : ∀ᵐ z ∂ρ, g z.2.1 = z.1.1 := by
    apply (ae_map_iff hp.aemeasurable hS).mp
    rw [hleft]
    exact (ae_map_iff hj.aemeasurable hS).mpr (ae_of_all _ fun _ => rfl)
  have graph₂ : ∀ᵐ z ∂ρ, g z.2.2 = z.1.2 := by
    apply (ae_map_iff hq.aemeasurable hS).mp
    rw [hright]
    exact (ae_map_iff hj.aemeasurable hS).mpr (ae_of_all _ fun _ => rfl)
  letI : IsProbabilityMeasure ρ := inferInstanceAs (IsProbabilityMeasure (η ⊗ₘ (κ ∥ₖ κ₂)))
  refine ⟨ρ.map Prod.snd, ⟨map_prob ρ measurable_snd, ?_, ?_⟩, ?_⟩
  · have hh := congrArg (Measure.map Prod.snd) hleft
    rw [Measure.map_map measurable_snd hp, Measure.map_map measurable_snd hj] at hh
    rw [Measure.map_map measurable_fst measurable_snd]
    simpa [p, Function.comp_def] using hh
  · have hh := congrArg (Measure.map Prod.snd) hright
    rw [Measure.map_map measurable_snd hq, Measure.map_map measurable_snd hj] at hh
    rw [Measure.map_map measurable_snd measurable_snd]
    simpa [q, Function.comp_def] using hh
  · have hh : Measurable (fun z : X × X => (g z.1, g z.2)) :=
      (hg.comp measurable_fst).prodMk (hg.comp measurable_snd)
    rw [Measure.map_map hh measurable_snd]
    calc
      _ = ρ.map Prod.fst := by
        apply Measure.map_congr
        filter_upwards [graph₁, graph₂] with z h1 h2
        exact Prod.ext h1 h2
      _ = η := Measure.fst_compProd η (κ ∥ₖ κ₂)

private noncomputable def node (h : ℝ) (i : ℕ) : ℝ := (i : ℝ) * h

private lemma node_mono {h : ℝ} (hh : 0 ≤ h) : Monotone (node h) :=
  fun _ _ hab => mul_le_mul_of_nonneg_right (by exact_mod_cast hab) hh

private lemma node_zero (h : ℝ) : node h 0 = 0 := by simp [node]

private lemma node_succ (h : ℝ) (i : ℕ) : node h (i+1) = node h i + h := by
  simp [node, Nat.cast_add, add_mul]

private def cell (h : ℝ) (i : ℕ) : Set ℝ := Ioc (node h i) (node h (i+1))

private lemma cell_sub {h : ℝ} (hh : 0 ≤ h) {i n : ℕ} (hi : i < n) :
    cell h i ⊆ Ioc 0 (node h n) := by
  intro t ht
  have h0 := node_mono hh (Nat.zero_le i)
  rw [node_zero] at h0
  exact ⟨h0.trans_lt ht.1, ht.2.trans (node_mono hh hi)⟩

private lemma cell_cover {h : ℝ} {n : ℕ} {t : ℝ}
    (ht : t ∈ Ioc 0 (node h n)) : ∃ i : Fin n, t ∈ cell h i := by
  induction n with
  | zero =>
    rw [node_zero] at ht
    exact (ht.1.not_ge ht.2).elim
  | succ n ih =>
    by_cases htn : t ≤ node h n
    · obtain ⟨i, hi⟩ := ih ⟨ht.1, htn⟩
      exact ⟨i.castSucc, hi⟩
    · exact ⟨Fin.last n, lt_of_not_ge htn, ht.2⟩

private noncomputable def evalGrid (h : ℝ) (n : ℕ) (f : Path) (i : Fin n) : ℝ :=
  f (node h i)

private lemma evalGrid_meas (h : ℝ) (n : ℕ) : Measurable (evalGrid h n) :=
  measurable_pi_lambda _ fun i => eval_meas (node h i)

private noncomputable def step {n : ℕ} (h : ℝ) (z : ℝ × (Fin n → ℝ)) : ℝ :=
  ∑ i : Fin n, (cell h i).indicator (fun _ => z.2 i) z.1

private lemma step_meas {n : ℕ} (h : ℝ) : Measurable (step (n := n) h) := by
  apply Finset.measurable_sum
  intro i _
  have hm : Measurable (fun z : ℝ × (Fin n → ℝ) => z.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  exact hm.indicator (measurable_fst (measurableSet_Ioc (a := node h i)))

private lemma step_apply {n : ℕ} {h : ℝ} (hh : 0 ≤ h) (i : Fin n) {t : ℝ}
    (ht : t ∈ cell h i) (a : Fin n → ℝ) : step h (t,a) = a i := by
  unfold step
  rw [Finset.sum_eq_single i]
  · exact indicator_of_mem ht _
  · intro j _ hji
    apply indicator_of_notMem
    intro hj
    have hn : (j : ℕ) ≠ (i : ℕ) := fun h => hji (Fin.ext h)
    rcases lt_or_gt_of_ne hn with h | h
    · exact (hj.2.trans (node_mono hh h)).not_gt ht.1
    · exact (ht.2.trans (node_mono hh h)).not_gt hj.1
  · simp

private lemma grid_sum {n : ℕ} {h : ℝ} {f : ℝ → ℝ}
    (hf : ∀ i : Fin n, IntervalIntegrable f volume (node h i) (node h ((i:ℕ)+1))) :
    (∫ t in (0 : ℝ)..(node h n), f t) =
       ∑ i : Fin n, ∫ t in (node h i)..(node h ((i:ℕ)+1)), f t := by
  rw [Fin.sum_univ_eq_sum_range (fun i => ∫ t in (node h i)..(node h (i+1)), f t)]
  rw [intervalIntegral.sum_integral_adjacent_intervals (fun i hi => hf ⟨i,hi⟩), node_zero]

private lemma grid_local {n : ℕ} {h : ℝ} (hh : 0 ≤ h) {f : ℝ → ℝ}
    (hf : Integrable f (seg (node h n))) (i : Fin n) :
    IntervalIntegrable f volume (node h i) (node h ((i:ℕ)+1)) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le (node_mono hh (Nat.le_succ _))).mpr
    (hf.mono_measure (Measure.restrict_mono (cell_sub hh i.isLt) le_rfl))

private lemma step_memLp {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {n : ℕ} {h : ℝ} (hh : 0 ≤ h) {g : X → Fin n → ℝ} (hg : Measurable g)
    (hi : ∀ i, MemLp (fun x => g x i) 2 μ) :
    MemLp (fun z : ℝ × X => step h (z.1, g z.2)) 2 ((seg (node h n)).prod μ) := by
  let M := ∑ i : Fin n, ∫ x, (g x i) ^ 2 ∂μ
  apply time_memLp (B := M) ((step_meas h).comp (measurable_fst.prodMk (hg.comp measurable_snd)))
  intro t ht
  obtain ⟨i, hit⟩ := cell_cover ht
  have he : (fun x => step h (t,g x)) = fun x => g x i := funext fun x => step_apply hh i hit _
  change MemLp (fun x => step h (t,g x)) 2 μ ∧ (∫ x, step h (t,g x) ^ 2 ∂μ) ≤ M
  rw [he]
  refine ⟨hi i, ?_⟩
  simpa only [step_apply hh i hit] using
    (Finset.single_le_sum (f := fun i => ∫ x, (g x i) ^ 2 ∂μ)
      (fun j _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ i))

private lemma grid_point {n : ℕ} {h : ℝ} (hh : 0 ≤ h) {μ : Measure Path}
    (hT : 0 < node h n) {C : ℝ} (hC : 0 ≤ C) (hμ : IncrementBound (node h n) C μ)
    (i : Fin n) : MemLp (fun f => evalGrid h n f i) 2 μ :=
  (path_slice hT hC hμ ⟨by unfold node; positivity, node_mono hh i.isLt.le⟩).1

private lemma grid_time_cost {n : ℕ} {h : ℝ} (hh : 0 ≤ h) (a b : Fin n → ℝ) :
    (∫ t in (0 : ℝ)..(node h n), (step h (t,a) - step h (t,b)) ^ 2) =
      h * ∑ i : Fin n, (a i - b i) ^ 2 := by
  have he (i : Fin n) : (fun t => (step h (t,a) - step h (t,b)) ^ 2)
      =ᵐ[volume.restrict (cell h i)] fun _ => (a i - b i) ^ 2 := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := node h i))] with t ht
    rw [step_apply hh i ht a, step_apply hh i ht b]
  have hi (i : Fin n) := node_mono hh (Nat.le_succ (i : ℕ))
  rw [grid_sum (fun i => (intervalIntegrable_iff_integrableOn_Ioc_of_le (hi i)).mpr
    ((integrable_const _).congr (he i).symm))]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_of_le (hi i)]
  have he' := integral_congr_ae (he i)
  unfold cell at he'
  rw [he', ← intervalIntegral.integral_of_le (hi i), intervalIntegral.integral_const, node_succ]
  simp [sub_add_cancel_left]

private noncomputable def discCost {n : ℕ} (h : ℝ)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  h * ∑ i : Fin n, (z.1 i - z.2 i) ^ 2

private lemma discCost_nonneg {n : ℕ} {h : ℝ} (hh : 0 ≤ h)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) : 0 ≤ discCost h z := by
  unfold discCost
  positivity

private lemma grid_pair {n : ℕ} {h : ℝ} (hh : 0 ≤ h)
    {η : Measure ((Fin n → ℝ) × (Fin n → ℝ))} [SFinite η]
    (hl : ∀ i, MemLp (fun z => z.1 i) 2 η) (hr : ∀ i, MemLp (fun z => z.2 i) 2 η) :
    Integrable (discCost h) η ∧
      Real.sqrt (∫ z, discCost h z ∂η) =
        L2 ((seg (node h n)).prod η) (fun z => step h (z.1,z.2.1) - step h (z.1,z.2.2)) := by
  have hn : 0 ≤ node h n := by unfold node; positivity
  have hm : MemLp (fun z : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) =>
      step h (z.1,z.2.1) - step h (z.1,z.2.2)) 2 ((seg (node h n)).prod η) :=
    (step_memLp hh measurable_fst hl).sub (step_memLp hh measurable_snd hr)
  have hc := time_integral hn hm
  simp only [grid_time_cost hh] at hc
  refine ⟨hc.1, ?_⟩
  change Real.sqrt (∫ z, h * ∑ i : Fin n, (z.1 i - z.2 i) ^ 2 ∂η) = _
  rw [hc.2, Real.sqrt_sq (l2_nonneg _ _)]

private lemma slope_integral (a h C : ℝ) :
    (∫ t in a..(a+h), C * (t-a)) = C * h ^ 2 / 2 := by
  let G := fun t : ℝ => C * (t-a) ^ 2 / 2
  have hd (t : ℝ) : HasDerivAt G (C * (t-a)) t := by
    have h₁ : HasDerivAt (fun u : ℝ => u - a) 1 t := (hasDerivAt_id t).sub_const a
    have h₂ : HasDerivAt (fun u : ℝ => (u - a) ^ 2) (2 * (t - a)) t := by
      have hd := h₁.pow 2
      change HasDerivAt (fun u : ℝ => (u - a) ^ 2) _ t at hd
      simpa using hd
    convert (h₂.const_mul C).div_const 2 using 1 <;> first | rfl | ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (show IntervalIntegrable (fun t => C * (t-a)) volume a (a+h) from
      (show Continuous (fun t => C * (t-a)) by fun_prop).intervalIntegrable _ _)]
  dsimp [G]
  ring

private lemma grid_error {n : ℕ} {h C : ℝ} (hh : 0 ≤ h) (hT : 0 < node h n)
    (hC : 0 ≤ C) {μ : Measure Path} [IsProbabilityMeasure μ]
    (hμ : IncrementBound (node h n) C μ) :
    L2 ((seg (node h n)).prod μ) (fun z => z.2 z.1 - step h (z.1,evalGrid h n z.2)) ≤
      Real.sqrt C * Real.sqrt ((n : ℝ) * h ^ 2 / 2) := by
  let F : ℝ × Path → ℝ := fun z => z.2 z.1 - step h (z.1,evalGrid h n z.2)
  change L2 _ F ≤ _
  have hf : MemLp F 2 ((seg (node h n)).prod μ) :=
    (path_memLp hT hC hμ).sub (step_memLp hh (evalGrid_meas h n) (grid_point hh hT hC hμ))
  have hs := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  let G := fun t : ℝ => ∫ f : Path, F (t,f) ^ 2 ∂μ
  have hG : Integrable G (seg (node h n)) := hs.integral_prod_left
  unfold L2
  rw [← Real.sqrt_mul hC, integral_prod _ hs]
  apply Real.sqrt_le_sqrt
  change (∫ t in Ioc 0 (node h n), G t) ≤ _
  rw [← intervalIntegral.integral_of_le hT.le, grid_sum (grid_local hh hG)]
  have he (i : Fin n) : (∫ t in (node h i)..(node h ((i:ℕ)+1)), G t) ≤ C * h ^ 2 / 2 := by
    have hh' := node_mono hh (Nat.le_succ (i : ℕ))
    have hc : Continuous (fun t => C * (t - node h i)) := by fun_prop
    have hv := (intervalIntegrable_iff_integrableOn_Ioc_of_le hh').mp
      (hc.intervalIntegrable (μ := volume) (node h i) (node h ((i:ℕ)+1)))
    rw [← slope_integral (node h i), ← node_succ, intervalIntegral.integral_of_le hh',
      intervalIntegral.integral_of_le hh']
    apply integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioc_of_le hh').mp
      (grid_local hh hG i)) hv
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := node h i))] with t ht
    have hs0 : node h i ∈ Icc 0 (node h n) :=
      ⟨by unfold node; positivity, node_mono hh i.isLt.le⟩
    have ht0 := cell_sub hh i.isLt ht
    have hi := (hμ.2 t ⟨ht0.1.le, ht0.2⟩ (node h i) hs0).2
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1.le)] at hi
    calc
      G t = ∫ f : Path, (f t - f (node h i)) ^ 2 ∂μ := by
        apply integral_congr_ae
        exact ae_of_all _ fun f => by
          change (f t - step h (t,evalGrid h n f)) ^ 2 = (f t - f (node h i)) ^ 2
          exact congrArg (fun u : ℝ => (f t - u) ^ 2) (step_apply hh i ht (evalGrid h n f))
      _ ≤ C * (t - node h i) := hi
  calc
    _ ≤ ∑ _i : Fin n, C * h ^ 2 / 2 := Finset.sum_le_sum fun i _ => he i
    _ = _ := by simp; ring

private lemma mapped_coordinate {n : ℕ} {h : ℝ} {μ : Measure Path} (i : Fin n)
    (hi : MemLp (fun f => evalGrid h n f i) 2 μ) :
    MemLp (fun a : Fin n → ℝ => a i) 2 (μ.map (evalGrid h n)) := by
  have hm := measurable_pi_apply (X := fun _ : Fin n => ℝ) i
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  apply (integrable_map_measure (hm.pow_const 2).aestronglyMeasurable
    (evalGrid_meas h n).aemeasurable).mpr
  exact (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mp hi

set_option maxHeartbeats 800000 in
private lemma compare_costs {n : ℕ} {h C D : ℝ} (hh : 0 ≤ h) (hT : 0 < node h n)
    (hC : 0 ≤ C) (hD : 0 ≤ D) {μ ν : Measure Path}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IncrementBound (node h n) C μ) (hν : IncrementBound (node h n) D ν)
    {γ : Measure (Path × Path)} (hγ : Coupled γ μ ν)
    {η : Measure ((Fin n → ℝ) × (Fin n → ℝ))}
    (he : γ.map (fun z => (evalGrid h n z.1, evalGrid h n z.2)) = η) :
    Integrable (pathCost (node h n)) γ ∧ Integrable (discCost h) η ∧
    |Real.sqrt (∫ z, pathCost (node h n) z ∂γ) - Real.sqrt (∫ z, discCost h z ∂η)| ≤
      (Real.sqrt C + Real.sqrt D) * Real.sqrt ((n : ℝ) * h ^ 2 / 2) := by
  let T := node h n
  let G := evalGrid h n
  let Q : Path × Path → (Fin n → ℝ) × (Fin n → ℝ) := fun z => (G z.1, G z.2)
  have hG := evalGrid_meas h n
  have hQ : Measurable Q := (hG.comp measurable_fst).prodMk (hG.comp measurable_snd)
  letI : IsProbabilityMeasure γ := hγ.1
  letI : IsProbabilityMeasure η := he ▸ map_prob γ hQ
  have hη : Coupled η (μ.map G) (ν.map G) := he ▸ coupled_map hγ hG
  have hm := path_memLp hT hC hμ
  have hv := path_memLp hT hD hν
  have hcm := grid_point hh hT hC hμ
  have hcv := grid_point hh hT hD hν
  have hpc := path_pair hT.le hγ hm hv
  have hgc := grid_pair hh
    (fun i => (mapped_coordinate i (hcm i)).comp_measurePreserving ⟨measurable_fst, hη.2.1⟩)
    (fun i => (mapped_coordinate i (hcv i)).comp_measurePreserving ⟨measurable_snd, hη.2.2⟩)
  let M := (seg T).prod γ
  let f : ℝ × (Path × Path) → ℝ := fun z => z.2.1 z.1
  let g : ℝ × (Path × Path) → ℝ := fun z => z.2.2 z.1
  let p : ℝ × (Path × Path) → ℝ := fun z => step h (z.1, G z.2.1)
  let q : ℝ × (Path × Path) → ℝ := fun z => step h (z.1, G z.2.2)
  have hf : MemLp f 2 M := hm.comp_measurePreserving (time_preserving T measurable_fst hγ.2.1)
  have hg : MemLp g 2 M := hv.comp_measurePreserving (time_preserving T measurable_snd hγ.2.2)
  have hp : MemLp p 2 M := (step_memLp hh hG hcm).comp_measurePreserving
    (time_preserving T measurable_fst hγ.2.1)
  have hq : MemLp q 2 M := (step_memLp hh hG hcv).comp_measurePreserving
    (time_preserving T measurable_snd hγ.2.2)
  have hpq : L2 M (p - q) =
      L2 ((seg T).prod η) (fun z => step h (z.1,z.2.1) - step h (z.1,z.2.2)) := by
    have hm' : Measurable (fun z : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) =>
        step h (z.1,z.2.1) - step h (z.1,z.2.2)) :=
      ((step_meas h).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).sub
        ((step_meas h).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
    exact time_l2_comp T hQ he hm'
  have hfp : L2 M (f - p) ≤ Real.sqrt C * Real.sqrt ((n : ℝ) * h ^ 2 / 2) := by
    calc
      _ = L2 ((seg T).prod μ) (fun z => z.2 z.1 - step h (z.1,G z.2)) :=
        time_l2_comp T measurable_fst hγ.2.1 (eval_cont.measurable.sub
          ((step_meas h).comp (measurable_fst.prodMk (hG.comp measurable_snd))))
      _ ≤ _ := grid_error hh hT hC hμ
  have hgq : L2 M (g - q) ≤ Real.sqrt D * Real.sqrt ((n : ℝ) * h ^ 2 / 2) := by
    calc
      _ = L2 ((seg T).prod ν) (fun z => z.2 z.1 - step h (z.1,G z.2)) :=
        time_l2_comp T measurable_snd hγ.2.2 (eval_cont.measurable.sub
          ((step_meas h).comp (measurable_fst.prodMk (hG.comp measurable_snd))))
      _ ≤ _ := grid_error hh hT hD hν
  have hr₁ := l2_dist hf hg hp hq
  have hr₂ := l2_dist hp hq hf hg
  rw [show p - f = -(f - p) by abel, show q - g = -(g - q) by abel, l2_neg, l2_neg] at hr₂
  refine ⟨hpc.1, hgc.1, ?_⟩
  rw [hpc.2, hgc.2, ← hpq, add_mul, abs_le]
  change -(Real.sqrt C * _ + Real.sqrt D * _) ≤ L2 M (f - g) - L2 M (p - q) ∧
    L2 M (f - g) - L2 M (p - q) ≤ Real.sqrt C * _ + Real.sqrt D * _
  exact ⟨by linarith only [hr₂, hfp, hgq], by linarith only [hr₁, hfp, hgq]⟩

set_option maxHeartbeats 800000 in
private lemma grid_estimate {n : ℕ} {h C D : ℝ} (hh : 0 ≤ h) (hT : 0 < node h n)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (μ ν : Measure Path)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IncrementBound (node h n) C μ) (hν : IncrementBound (node h n) D ν) :
    |transport μ ν (pathCost (node h n)) -
      transport (μ.map (evalGrid h n)) (ν.map (evalGrid h n)) (discCost h)| ≤
        (Real.sqrt C + Real.sqrt D) * Real.sqrt ((n : ℝ) * h ^ 2 / 2) := by
  let G := evalGrid h n
  let Q : Path × Path → (Fin n → ℝ) × (Fin n → ℝ) := fun z => (G z.1, G z.2)
  let q := pathCost (node h n)
  let r := discCost (n := n) h
  let B := (Real.sqrt C + Real.sqrt D) * Real.sqrt ((n : ℝ) * h ^ 2 / 2)
  have hG := evalGrid_meas h n
  have hprod := coupled_prod μ ν
  have hb := compare_costs hh hT hC hD hμ hν hprod (η := (μ.prod ν).map Q) rfl
  have hnq : (costs μ ν q).Nonempty := ⟨_, cost_mem hprod hb.1⟩
  have hnr : (costs (μ.map G) (ν.map G) r).Nonempty :=
    ⟨_, cost_mem (coupled_map hprod hG) hb.2.1⟩
  have hforward : transport (μ.map G) (ν.map G) r ≤ transport μ ν q + B := by
    apply transport_bound _ _ _ _ _ _ _ hnq
    rintro a ⟨γ, hγ₁, hγ₂, hγ₃, _, rfl⟩
    have hc : Coupled γ μ ν := ⟨hγ₁, hγ₂, hγ₃⟩
    have ht := compare_costs hh hT hC hD hμ hν hc (η := γ.map Q) rfl
    have hu := transport_le_cost (discCost_nonneg hh) (coupled_map hc hG) ht.2.1
    have hv := (abs_le.mp ht.2.2).1
    change -B ≤ _ at hv
    linarith
  have hback : transport μ ν q ≤ transport (μ.map G) (ν.map G) r + B := by
    apply transport_bound _ _ _ _ _ _ _ hnr
    rintro a ⟨η, hη₁, hη₂, hη₃, _, rfl⟩
    have hc : Coupled η (μ.map G) (ν.map G) := ⟨hη₁, hη₂, hη₃⟩
    obtain ⟨γ, hγ, he⟩ := lift_coupling μ ν hG η hc
    have ht := compare_costs hh hT hC hD hμ hν hγ he
    have hu := transport_le_cost (pathCost_nonneg hT.le) hγ ht.1
    have hv := (abs_le.mp ht.2.2).2
    change _ ≤ B at hv
    linarith
  change |transport μ ν q - transport (μ.map G) (ν.map G) r| ≤ B
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma grid_result (T C D : ℝ) (μ ν : Measure Path)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hT : 0 < T) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hμ : IncrementBound T C μ) (hν : IncrementBound T D ν)
    (n : ℕ) (hn : 0 < n) :
    |transport μ ν (pathCost T) -
      transport (gridLaw T n μ) (gridLaw T n ν) (gridCost T n)| ≤
        (Real.sqrt C + Real.sqrt D) * T / Real.sqrt (2 * (n : ℝ)) := by
  let h := T / (n : ℝ)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hh : 0 ≤ h := by dsimp [h]; positivity
  have ht : node h n = T := by
    unfold node h
    field_simp
  have hgrid : evalGrid h n = fun (f : Path) (i : Fin n) => f ((i.val : ℝ) * T / n) := by
    funext f i
    change f ((i.val : ℝ) * (T / (n : ℝ))) = _
    rw [mul_div_assoc]
  have hsq : (n : ℝ) * h ^ 2 / 2 = (T / Real.sqrt (2 * (n : ℝ))) ^ 2 := by
    change (n : ℝ) * (T / (n : ℝ)) ^ 2 / 2 = (T / Real.sqrt (2 * (n : ℝ))) ^ 2
    simp only [div_pow, Real.sq_sqrt (show 0 ≤ 2 * (n : ℝ) by positivity)]
    field_simp
  have he : Real.sqrt ((n : ℝ) * h ^ 2 / 2) = T / Real.sqrt (2 * (n : ℝ)) := by
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hres := grid_estimate hh (ht ▸ hT : 0 < node h n) hC hD μ ν
    (ht ▸ hμ : IncrementBound (node h n) C μ) (ht ▸ hν : IncrementBound (node h n) D ν)
  rw [ht, he, hgrid, ← mul_div_assoc] at hres
  exact hres

private noncomputable def affine (x b σ : ℝ) (f : Path) : Path :=
  ⟨fun t => x + b * t + σ * f t, by fun_prop⟩

private lemma affine_meas (x b σ : ℝ) : Measurable (affine x b σ) := by
  apply Continuous.measurable
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : Path × ℝ => x + b * z.2 + σ * z.1 z.2)
  exact (continuous_const.add (continuous_const.mul continuous_snd)).add
    (continuous_const.mul (eval_cont.comp (continuous_snd.prodMk continuous_fst)))

private lemma constantLaw_eq (W : Measure Path) (x b σ : ℝ) :
    constantLaw W x b σ = W.map (affine x b σ) := rfl

private lemma memLp_of_preserving {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {p : X → Y} {f : Y → ℝ}
    (hp : MeasurePreserving p μ ν) (hf : Measurable f)
    (hi : MemLp (f ∘ p) 2 μ) : MemLp f 2 ν := by
  apply (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
  rw [← hp.map_eq]
  exact (integrable_map_measure (hf.pow_const 2).aestronglyMeasurable hp.measurable.aemeasurable).mpr
    ((memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mp hi)

private lemma affine_square {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} (hf : MemLp f 2 μ)
    (hm : (∫ x, f x ∂μ) = 0) (a k : ℝ) :
    (∫ x, (a + k * f x) ^ 2 ∂μ) = a ^ 2 + k ^ 2 * ∫ x, f x ^ 2 ∂μ := by
  have hi := hf.integrable (by norm_num)
  have hs := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  have he : (fun x => (a + k * f x) ^ 2) =
      fun x => (a ^ 2 + (2 * a * k) * f x) + k ^ 2 * f x ^ 2 := by
    funext x
    ring
  have hsplit : (∫ x, a ^ 2 + (2 * a * k) * f x + k ^ 2 * f x ^ 2 ∂μ) =
      (∫ x, a ^ 2 + (2 * a * k) * f x ∂μ) + (∫ x, k ^ 2 * f x ^ 2 ∂μ) :=
    integral_add (f := fun x => a ^ 2 + (2 * a * k) * f x)
      (g := fun x => k ^ 2 * f x ^ 2) ((integrable_const _).add (hi.const_mul _)) (hs.const_mul _)
  have hsplit' : (∫ x, a ^ 2 + (2 * a * k) * f x ∂μ) =
      (∫ _ : X, a ^ 2 ∂μ) + (∫ x, (2 * a * k) * f x ∂μ) :=
    integral_add (f := fun _ : X => a ^ 2) (g := fun x => (2 * a * k) * f x)
      (integrable_const _) (hi.const_mul _)
  rw [he, hsplit, hsplit', integral_const_mul, integral_const_mul, hm]
  simp

private def Moments (T : ℝ) (W : Measure Path) : Prop :=
  ∀ t ∈ Icc 0 T, Integrable (fun f : Path => (f t) ^ 2) W ∧
    (∫ f : Path, f t ∂W) = 0 ∧ (∫ f : Path, (f t) ^ 2 ∂W) = t

private lemma affine_memLp {T : ℝ} {W : Measure Path} [IsProbabilityMeasure W]
    (hW : Moments T W) (x b σ : ℝ) :
    MemLp (fun z : ℝ × Path => z.2 z.1) 2 ((seg T).prod (W.map (affine x b σ))) := by
  letI := map_prob W (affine_meas x b σ)
  have hbase : MemLp (fun z : ℝ × Path => z.2 z.1) 2 ((seg T).prod W) :=
    time_memLp (B := T) eval_cont.measurable fun t ht =>
      let hm := hW t ⟨ht.1.le, ht.2⟩
      ⟨(memLp_two_iff_integrable_sq (eval_meas t).aestronglyMeasurable).mpr hm.1,
        hm.2.2.le.trans ht.2⟩
  have htime : MemLp (fun z : ℝ × Path => z.1) 2 ((seg T).prod W) := by
    apply time_memLp (B := T ^ 2) measurable_fst
    intro t ht
    refine ⟨memLp_const t, ?_⟩
    simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    exact pow_le_pow_left₀ ht.1.le ht.2 2
  apply memLp_of_preserving (time_preserving T (affine_meas x b σ) rfl) eval_cont.measurable
  exact ((memLp_const x).add (htime.const_mul b)).add (hbase.const_mul σ)

private lemma affine_centered {X : Type*} [MeasurableSpace X] {γ : Measure X}
    {W : Measure Path} [IsProbabilityMeasure W] {p : X → Path} (hp : Measurable p)
    {x b σ t : ℝ} (hmap : γ.map p = W.map (affine x b σ))
    (hW : Integrable (fun f : Path => (f t) ^ 2) W ∧
      (∫ f : Path, f t ∂W) = 0 ∧ (∫ f : Path, (f t) ^ 2 ∂W) = t) :
    MemLp (fun z => p z t - (x + b * t)) 2 γ ∧
      (∫ z, (p z t - (x + b * t)) ∂γ) = 0 ∧
      (∫ z, (p z t - (x + b * t)) ^ 2 ∂γ) = σ ^ 2 * t := by
  let F : Path → ℝ := fun f => f t - (x + b * t)
  have hF : Measurable F := (eval_meas t).sub measurable_const
  have hf := (memLp_two_iff_integrable_sq (eval_meas t).aestronglyMeasurable).mpr hW.1
  have hfa : F ∘ affine x b σ = fun f : Path => σ * f t := by
    funext f
    change x + b * t + σ * f t - (x + b * t) = _
    ring
  letI := map_prob W (affine_meas x b σ)
  have hmid : MemLp F 2 (W.map (affine x b σ)) :=
    memLp_of_preserving ⟨affine_meas x b σ, rfl⟩ hF (hfa ▸ hf.const_mul σ)
  have hPres : MeasurePreserving p γ (W.map (affine x b σ)) := ⟨hp, hmap⟩
  have hab (Q : Path → ℝ) (hQ : Measurable Q) :
      (∫ z, Q (p z) ∂γ) = ∫ f : Path, Q (affine x b σ f) ∂W := by
    rw [← integral_map hp.aemeasurable hQ.aestronglyMeasurable, hmap,
      integral_map (affine_meas x b σ).aemeasurable hQ.aestronglyMeasurable]
  refine ⟨hmid.comp_measurePreserving hPres, ?_, ?_⟩
  · change (∫ z, F (p z) ∂γ) = 0
    rw [hab F hF]
    change (∫ f, (F ∘ affine x b σ) f ∂W) = 0
    rw [hfa, integral_const_mul, hW.2.1, mul_zero]
  · change (∫ z, F (p z) ^ 2 ∂γ) = σ ^ 2 * t
    rw [hab (fun f => F f ^ 2) (hF.pow_const 2)]
    change (∫ f, ((F ∘ affine x b σ) f) ^ 2 ∂W) = _
    rw [hfa]
    simp only [mul_pow, integral_const_mul, hW.2.2]

private lemma centered_distance {X : Type*} [MeasurableSpace X] {γ : Measure X}
    [IsProbabilityMeasure γ] {f g : X → ℝ} (hf : MemLp f 2 γ) (hg : MemLp g 2 γ)
    (hf0 : (∫ z, f z ∂γ) = 0) (hg0 : (∫ z, g z ∂γ) = 0) (m : ℝ) :
    m ^ 2 + (L2 γ f - L2 γ g) ^ 2 ≤ ∫ z, (m + (f z - g z)) ^ 2 ∂γ := by
  have h₁ := l2_add (hf.sub hg) hg
  rw [sub_add_cancel] at h₁
  have h₂ := l2_add (hg.sub hf) hf
  rw [sub_add_cancel, show g - f = -(f - g) by abel, l2_neg] at h₂
  have habs : |L2 γ f - L2 γ g| ≤ L2 γ (f - g) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [sq_abs] at hsq
  have hmean : (∫ z, (f - g) z ∂γ) = 0 := by
    exact (integral_sub (hf.integrable (by norm_num)) (hg.integrable (by norm_num))).trans
      (by simp [hf0, hg0])
  have he := affine_square (hf.sub hg) hmean m 1
  change (∫ z, (m + 1 * (f z - g z)) ^ 2 ∂γ) =
    m ^ 2 + 1 ^ 2 * ∫ z, (f - g) z ^ 2 ∂γ at he
  simp only [one_pow, one_mul] at he
  rw [he, ← l2_sq γ (f - g)]
  linarith

private lemma path_fubini {μ ν : Measure Path} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {γ : Measure (Path × Path)} {T : ℝ} (hT : 0 ≤ T) (hγ : Coupled γ μ ν)
    (hμ : MemLp (fun z : ℝ × Path => z.2 z.1) 2 ((seg T).prod μ))
    (hν : MemLp (fun z : ℝ × Path => z.2 z.1) 2 ((seg T).prod ν)) :
    Integrable (pathCost T) γ ∧
    Integrable (fun t => ∫ z, (z.1 t - z.2 t) ^ 2 ∂γ) (seg T) ∧
    (∫ z, pathCost T z ∂γ) = ∫ t, (∫ z, (z.1 t - z.2 t) ^ 2 ∂γ) ∂seg T := by
  letI := hγ.1
  let F : ℝ × (Path × Path) → ℝ := fun z => z.2.1 z.1 - z.2.2 z.1
  have hl := hμ.comp_measurePreserving (time_preserving T measurable_fst hγ.2.1)
  have hr := hν.comp_measurePreserving (time_preserving T measurable_snd hγ.2.2)
  have hF : MemLp F 2 ((seg T).prod γ) := hl.sub hr
  have h := time_integral hT hF
  have hs := (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).mp hF
  exact ⟨h.1, hs.integral_prod_left, h.2.trans ((l2_sq _ _).trans (integral_prod _ hs))⟩

set_option maxHeartbeats 800000 in
private lemma affine_result (T : ℝ) (W : Measure Path) [IsProbabilityMeasure W]
    (hT : 0 < T) (hW : Moments T W) (x y b c σ τ : ℝ) (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) :
    transport (constantLaw W x b σ) (constantLaw W y c τ) (pathCost T) =
      Real.sqrt (∫ t in (0 : ℝ)..T, ((x - y) + (b - c) * t) ^ 2 + (σ - τ) ^ 2 * t) := by
  let A := affine x b σ
  let B := affine y c τ
  let μ := W.map A
  let ν := W.map B
  let q := pathCost T
  let m := fun t : ℝ => (x - y) + (b - c) * t
  let k := fun t : ℝ => m t ^ 2 + (σ - τ) ^ 2 * t
  let P : Path → Path × Path := fun f => (A f, B f)
  let η := W.map P
  have hA := affine_meas x b σ
  have hB := affine_meas y c τ
  have hP : Measurable P := hA.prodMk hB
  letI : IsProbabilityMeasure μ := map_prob W hA
  letI : IsProbabilityMeasure ν := map_prob W hB
  have hη : Coupled η μ ν := by
    refine ⟨map_prob W hP, ?_, ?_⟩
    · exact Measure.map_map measurable_fst hP
    · exact Measure.map_map measurable_snd hP
  have hM : MemLp (fun z : ℝ × Path => z.2 z.1) 2 ((seg T).prod μ) :=
    affine_memLp hW x b σ
  have hN : MemLp (fun z : ℝ × Path => z.2 z.1) 2 ((seg T).prod ν) :=
    affine_memLp hW y c τ
  have hq := path_fubini hT.le hη hM hN
  have hs : (∫ z, q z ∂η) = ∫ t, k t ∂seg T := by
    rw [hq.2.2]
    apply integral_congr_ae
    filter_upwards [ae_seg (T := T)] with t ht
    let H : Path × Path → ℝ := fun z => (z.1 t - z.2 t) ^ 2
    have hH : Measurable H := (((eval_meas t).comp measurable_fst).sub
      ((eval_meas t).comp measurable_snd)).pow_const 2
    change (∫ z, H z ∂W.map P) = _
    rw [integral_map hP.aemeasurable hH.aestronglyMeasurable]
    have hm := hW t ⟨ht.1.le, ht.2⟩
    have hf := (memLp_two_iff_integrable_sq (eval_meas t).aestronglyMeasurable).mpr hm.1
    have he : (fun f => H (P f)) = fun f : Path => (m t + (σ - τ) * f t) ^ 2 := by
      funext f
      change ((x + b * t + σ * f t) - (y + c * t + τ * f t)) ^ 2 = _
      dsimp [m]
      ring
    rw [he, affine_square hf hm.2.1, hm.2.2]
  have hk : Integrable k (seg T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp
      ((show Continuous k by dsimp [k, m]; fun_prop).intervalIntegrable 0 T)
  have hlower (γ : Measure (Path × Path)) (hγ : Coupled γ μ ν) :
      (∫ t, k t ∂seg T) ≤ ∫ z, q z ∂γ := by
    letI := hγ.1
    have hfib := path_fubini hT.le hγ hM hN
    rw [hfib.2.2]
    apply integral_mono_ae hk hfib.2.1
    filter_upwards [ae_seg (T := T)] with t ht
    have hm := hW t ⟨ht.1.le, ht.2⟩
    let f : Path × Path → ℝ := fun z => z.1 t - (x + b * t)
    let g : Path × Path → ℝ := fun z => z.2 t - (y + c * t)
    have hl := affine_centered measurable_fst hγ.2.1 hm
    have hr := affine_centered measurable_snd hγ.2.2 hm
    have h := centered_distance hl.1 hr.1 hl.2.1 hr.2.1 (m t)
    change m t ^ 2 + (L2 γ f - L2 γ g) ^ 2 ≤ ∫ z, (m t + (f z - g z)) ^ 2 ∂γ at h
    have hl' : L2 γ f = σ * Real.sqrt t := by
      rw [L2, hl.2.2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hσ]
    have hr' : L2 γ g = τ * Real.sqrt t := by
      rw [L2, hr.2.2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hτ]
    rw [hl', hr', ← sub_mul, mul_pow, Real.sq_sqrt ht.1.le] at h
    have he : (fun z => (m t + (f z - g z)) ^ 2) =
        fun z : Path × Path => (z.1 t - z.2 t) ^ 2 := by
      funext z
      dsimp [m, f, g]
      ring
    rw [he] at h
    exact h
  change transport μ ν q = _
  rw [transport_def, intervalIntegral.integral_of_le hT.le]
  congr 1
  change sInf (costs μ ν q) = ∫ t, k t ∂seg T
  have hmem : (∫ t, k t ∂seg T) ∈ costs μ ν q := hs ▸ cost_mem hη hq.1
  refine le_antisymm (csInf_le (costs_bdd μ ν (pathCost_nonneg hT.le)) hmem)
    (le_csInf ⟨_, hmem⟩ ?_)
  rintro a ⟨γ, h₁, h₂, h₃, _, rfl⟩
  exact hlower γ ⟨h₁, h₂, h₃⟩

end OMA.Mo98887

theorem OMA.solution : type_of% @OMA.S_mo_98887.main := by
  exact ⟨OMA.Mo98887.grid_result, OMA.Mo98887.affine_result⟩
