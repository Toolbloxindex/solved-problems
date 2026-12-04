import OMAStatements.S_mo_145742

-- Credit: @Toolbloxindex

open MeasureTheory Set OMA.S_mo_145742
open scoped ENNReal

namespace OMA.Mo145742

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem integrableLp (f : Lp ℝ 1 μ) : Integrable f μ :=
  memLp_one_iff_integrable.mp (Lp.memLp f)

noncomputable def setIntegralCLM (μ : Measure α) (s : Set α) :
    Lp ℝ 1 μ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x in s, f x ∂μ
      map_add' := by
        intro f g
        rw [← integral_add (integrableLp f).restrict (integrableLp g).restrict]
        exact integral_congr_ae ((Lp.coeFn_add f g).filter_mono ae_restrict_le)
      map_smul' := by
        intro a f
        rw [RingHom.id_apply, ← integral_smul]
        exact integral_congr_ae ((Lp.coeFn_smul a f).filter_mono ae_restrict_le) }
    1 (by
      intro f
      rw [one_mul, L1.norm_eq_integral_norm]
      exact (norm_integral_le_integral_norm _).trans
        (integral_mono_measure Measure.restrict_le_self
          (.of_forall fun x => norm_nonneg (f x)) (integrableLp f).norm))

noncomputable def weakIntegral (μ : Measure α) (s : Set α)
    (f : WeakSpace ℝ (Lp ℝ 1 μ)) : ℝ :=
  ∫ x in s, ((toWeakSpace ℝ (Lp ℝ 1 μ)).symm f) x ∂μ

theorem continuousWeakIntegral (μ : Measure α) (s : Set α) :
    Continuous (weakIntegral μ s) := by
  exact WeakBilin.eval_continuous (topDualPairing ℝ (Lp ℝ 1 μ)).flip (setIntegralCLM μ s)

theorem noCompactSlabs
    {K : Set (WeakSpace ℝ (Lp ℝ 1 μ))} (hK : IsClosed K)
    (u : ℕ → WeakSpace ℝ (Lp ℝ 1 μ)) (hu : ∀ n, u n ∈ K)
    (s : ℕ → Set α) (hs : ∀ i, MeasurableSet (s i))
    (hdisj : Pairwise (Function.onFun Disjoint s))
    (c : ℝ) (hc : 0 < c)
    (hmass : ∀ n, c ≤ weakIntegral μ (⋃ i, s i) (u n))
    (hzero : ∀ i j, i ≠ j → weakIntegral μ (s i) (u j) = 0) :
    ¬ IsCompact K := by
  intro hcompact
  let T (n : ℕ) := closure (u '' Ici n)
  have hdown (n : ℕ) : T (n + 1) ⊆ T n :=
    closure_mono (image_mono (Ici_subset_Ici.mpr (Nat.le_succ n)))
  have hnonempty (n : ℕ) : (T n).Nonempty :=
    ⟨u n, subset_closure (mem_image_of_mem u (mem_Ici.mpr le_rfl))⟩
  have ht0 : IsCompact (T 0) :=
    hcompact.of_isClosed_subset isClosed_closure
      (closure_minimal (by rintro _ ⟨n, -, rfl⟩; exact hu n) hK)
  obtain ⟨f, hf⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    T hdown hnonempty ht0 (fun _ => isClosed_closure)
  have hfMass : c ≤ weakIntegral μ (⋃ i, s i) f := by
    refine closure_minimal (t := (weakIntegral μ (⋃ i, s i)) ⁻¹' Ici c)
      ?_ (isClosed_Ici.preimage (continuousWeakIntegral μ _)) (mem_iInter.mp hf 0)
    rintro _ ⟨n, -, rfl⟩
    exact hmass n
  have hfZero (i : ℕ) : weakIntegral μ (s i) f = 0 := by
    refine closure_minimal (t := (weakIntegral μ (s i)) ⁻¹' {0})
      ?_ (isClosed_singleton.preimage (continuousWeakIntegral μ _)) (mem_iInter.mp hf (i + 1))
    rintro _ ⟨n, hn, rfl⟩
    have hn' : i + 1 ≤ n := hn
    exact hzero i n (by omega)
  have hsum : weakIntegral μ (⋃ i, s i) f = ∑' i, weakIntegral μ (s i) f :=
    integral_iUnion hs hdisj (integrableLp ((toWeakSpace ℝ (Lp ℝ 1 μ)).symm f)).integrableOn
  simp only [hfZero, tsum_zero] at hsum
  rw [hsum] at hfMass
  exact hc.not_ge hfMass

def slab (r : ℝ) : Set Phase :=
  Ioc (r ^ 2) (2 * r ^ 2) ×ˢ (Ioc 0 1 ×ˢ (Ioc 0 1 ×ˢ (univ : Set Velocity)))

def timeSlab (r : ℝ) : Set (ℝ × Phase) :=
  univ ×ˢ slab r

theorem measurableSlab (r : ℝ) : MeasurableSet (slab r) :=
  measurableSet_Ioc.prod (measurableSet_Ioc.prod (measurableSet_Ioc.prod MeasurableSet.univ))

theorem measurableTimeSlab (r : ℝ) : MeasurableSet (timeSlab r) :=
  MeasurableSet.univ.prod (measurableSlab r)

theorem phaseSlab (ν : Measure Velocity) [IsFiniteMeasure ν] (r : ℝ) :
    phaseMeasure ν (slab r) = ENNReal.ofReal (r ^ 2) * ν univ := by
  simp only [phaseMeasure, slab, Measure.prod_prod, Real.volume_Ioc,
    sub_zero, ENNReal.ofReal_one, one_mul]
  rw [show 2 * r ^ 2 - r ^ 2 = r ^ 2 by ring]

theorem boxSlab (ν : Measure Velocity) [IsFiniteMeasure ν] (r : ℝ)
    (hr : r ^ 2 ≤ 1 / 2) :
    boxMeasure ν (timeSlab r) = ENNReal.ofReal (r ^ 2) * ν univ := by
  have hsub : Ioc (r ^ 2) (2 * r ^ 2) ⊆ Ioc (0 : ℝ) 1 := by
    intro x hx
    exact ⟨(sq_nonneg r).trans_lt hx.1, hx.2.trans (by linarith)⟩
  simp only [boxMeasure, timeSlab, slab, Measure.prod_prod, Measure.restrict_apply_univ,
    Measure.restrict_apply measurableSet_Ioc, inter_self, inter_eq_left.mpr hsub,
    Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, one_mul, show (2 : ℝ) - 1 = 1 by norm_num]
  rw [show 2 * r ^ 2 - r ^ 2 = r ^ 2 by ring]

theorem prodUniv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite ν] :
    (μ.prod ν) univ = μ univ * ν univ := by
  simpa only [univ_prod_univ] using Measure.prod_prod (μ := μ) (ν := ν) univ univ

theorem boxFinite (ν : Measure Velocity) [IsFiniteMeasure ν] :
    IsFiniteMeasure (boxMeasure ν) := by
  constructor
  simp only [boxMeasure, prodUniv, Measure.restrict_apply_univ, Real.volume_Ioc,
    sub_zero, show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.ofReal_one, one_mul]
  exact measure_lt_top ν univ

noncomputable def spike (ε : ℝ) (_t : ℝ) : Phase → ℝ :=
  (slab (1 - ε)).indicator (fun _ => (1 - ε)⁻¹)

noncomputable def height (ε : ℝ) : ℝ :=
  2 * (1 - ε)⁻¹ + ε * ((1 - ε)⁻¹) ^ 2

theorem transformSpike (ε : ℝ) :
    transformed spike ε = (timeSlab (1 - ε)).indicator (fun _ => height ε) := by
  funext p
  have hmem : p ∈ timeSlab (1 - ε) ↔ p.2 ∈ slab (1 - ε) := by simp [timeSlab]
  by_cases hp : p.2 ∈ slab (1 - ε)
  · simp [transformed, spike, height, hp, hmem.mpr hp]
  · have hp' : p ∉ timeSlab (1 - ε) := fun h => hp (hmem.mp h)
    simp [transformed, spike, hp, hp']

theorem spikeSq (ν : Measure Velocity) [IsFiniteMeasure ν] (ε t : ℝ) :
    (∫ x, spike ε t x ^ 2 ∂phaseMeasure ν) ≤ (ν univ).toReal := by
  have hpow : (fun x => spike ε t x ^ 2) =
      (slab (1 - ε)).indicator (fun _ => ((1 - ε)⁻¹) ^ 2) := by
    funext x
    by_cases hx : x ∈ slab (1 - ε) <;> simp [spike, hx]
  rw [hpow, integral_indicator (measurableSlab _), setIntegral_const,
    Measure.real, phaseSlab, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
  by_cases h : 1 - ε = 0
  · simp [h, ENNReal.toReal_nonneg]
  · rw [inv_pow]
    have hne : (1 - ε) ^ 2 ≠ 0 := pow_ne_zero _ h
    calc
      _ = ((1 - ε) ^ 2 * ((1 - ε) ^ 2)⁻¹) * (ν univ).toReal := by ring
      _ = (ν univ).toReal := by simp [hne]
      _ ≤ (ν univ).toReal := le_rfl

noncomputable def scale (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (n + 1)

theorem scalePos (n : ℕ) : 0 < scale n := by
  unfold scale
  positivity

theorem scaleSucc (n : ℕ) : scale (n + 1) = (1 / 2 : ℝ) * scale n := by
  simp only [scale, pow_succ]
  ring

theorem scaleAnti : Antitone scale := by
  apply antitone_nat_of_succ_le
  intro n
  rw [scaleSucc]
  linarith [scalePos n]

theorem scaleLe (n : ℕ) : scale n ≤ 1 / 2 := by
  calc
    scale n ≤ scale 0 := scaleAnti (Nat.zero_le n)
    _ = _ := by norm_num [scale]

theorem slabsDisjoint : Pairwise (Function.onFun Disjoint (fun n => timeSlab (scale n))) := by
  have hlt (i j : ℕ) (hij : i < j) : Disjoint (timeSlab (scale i)) (timeSlab (scale j)) := by
    have hpow : scale j ≤ (1 / 2 : ℝ) * scale i := by
      calc
        _ ≤ scale (i + 1) := scaleAnti (by omega)
        _ = _ := scaleSucc i
    have hsquare := pow_le_pow_left₀ (scalePos j).le hpow 2
    have hsep : 2 * scale j ^ 2 ≤ scale i ^ 2 := by
      nlinarith [sq_nonneg (scale i)]
    refine Set.disjoint_left.mpr ?_
    intro p hp hq
    have hl : scale i ^ 2 < p.2.1 := hp.2.1.1
    have hu : p.2.1 ≤ 2 * scale j ^ 2 := hq.2.1.2
    exact (hl.trans_le (hu.trans hsep)).false
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt i j h
  · exact (hlt j i h).symm

end OMA.Mo145742

open OMA.Mo145742

theorem OMA.solution : type_of% @OMA.S_mo_145742.main := by
  classical
  intro ν hfinite hν
  letI : IsFiniteMeasure ν := hfinite
  letI : IsFiniteMeasure (boxMeasure ν) := boxFinite ν
  have hpos : 0 < (ν univ).toReal := ENNReal.toReal_pos hν.ne' (measure_ne_top ν univ)
  refine ⟨spike, (ν univ).toReal + 1, by positivity, ?_, ?_, ?_, ?_⟩
  · intro ε _ t x
    rfl
  · intro ε _ t
    exact (locallyIntegrable_const ((1 - ε)⁻¹)).indicator (measurableSlab _)
  · intro ε _ t _
    refine ⟨?_, (spikeSq ν ε t).trans_lt (by linarith)⟩
    apply memLp_indicator_const 2 (measurableSlab _) _ (Or.inr ?_)
    rw [phaseSlab]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν univ)
  have hLp (ε : ℝ) :
      MemLp ((timeSlab (1 - ε)).indicator (fun _ => height ε)) 1 (boxMeasure ν) :=
    memLp_indicator_const 1 (measurableTimeSlab _) _ (Or.inr (measure_ne_top _ _))
  let F (ε : ℝ) : WeakSpace ℝ (Lp ℝ 1 (boxMeasure ν)) :=
    toWeakSpace ℝ _ ((hLp ε).toLp _)
  have heq (ε : ℝ) :
      (weakToL1 (F ε) : ℝ × Phase → ℝ) =ᵐ[boxMeasure ν]
      (timeSlab (1 - ε)).indicator (fun _ => height ε) :=
    (hLp ε).coeFn_toLp
  refine ⟨F, ?_, ?_⟩
  · intro ε _
    rw [transformSpike]
    exact heq ε
  let e (n : ℕ) : ℝ := 1 - scale n
  let s (n : ℕ) := timeSlab (scale n)
  have eHalf (n : ℕ) : (1 / 2 : ℝ) ≤ e n := by
    dsimp [e]
    linarith [scaleLe n]
  have eMem (n : ℕ) : e n ∈ Ioc (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (by norm_num) (eHalf n), by dsimp [e]; linarith [scalePos n]⟩
  have er (n : ℕ) : 1 - e n = scale n := by
    dsimp [e]
    ring
  have hs (n : ℕ) : MeasurableSet (s n) := measurableTimeSlab _
  have hev (n : ℕ) (A : Set (ℝ × Phase)) :
      weakIntegral (boxMeasure ν) A (F (e n)) =
      ∫ p in A, (s n).indicator (fun _ => height (e n)) p ∂boxMeasure ν := by
    have hn : (weakToL1 (F (e n)) : ℝ × Phase → ℝ) =ᵐ[boxMeasure ν]
        (s n).indicator (fun _ => height (e n)) := by
      simpa only [er, s] using heq (e n)
    exact integral_congr_ae (hn.filter_mono ae_restrict_le)
  refine noCompactSlabs isClosed_closure (fun n => F (e n))
    (fun n => subset_closure (mem_image_of_mem F (eMem n)))
    s hs slabsDisjoint ((ν univ).toReal / 2) (half_pos hpos) ?_ ?_
  · intro n
    rw [hev, integral_indicator (hs n), setIntegral_const,
      Measure.real, Measure.restrict_apply (hs n),
      inter_eq_left.mpr (subset_iUnion s n)]
    have hsq : scale n ^ 2 ≤ 1 / 2 :=
      (pow_le_pow_left₀ (scalePos n).le (scaleLe n) 2).trans (by norm_num)
    have hmu : boxMeasure ν (s n) = ENNReal.ofReal (scale n ^ 2) * ν univ :=
      boxSlab ν _ hsq
    rw [hmu, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, height, er]
    have hcancel : scale n ^ 2 * (scale n)⁻¹ ^ 2 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (scalePos n).ne', one_pow]
    have hmain : scale n ^ 2 * (ν univ).toReal * (e n * (scale n)⁻¹ ^ 2) =
        (ν univ).toReal * e n := by
      calc
        _ = ((ν univ).toReal * e n) * (scale n ^ 2 * (scale n)⁻¹ ^ 2) := by ring
        _ = _ := by rw [hcancel, mul_one]
    rw [mul_add, hmain]
    calc
      (ν univ).toReal / 2 ≤ (ν univ).toReal * e n := by
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (eHalf n) hpos.le
      _ ≤ _ := le_add_of_nonneg_left (by positivity [scalePos n])
  · intro i j hne
    have hd : Disjoint (s j) (s i) := slabsDisjoint hne.symm
    rw [hev, integral_indicator (hs j), setIntegral_const, Measure.real,
      Measure.restrict_apply (hs j), hd.inter_eq, measure_empty]
    simp
