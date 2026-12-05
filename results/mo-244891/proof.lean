import OMAStatements.S_mo_244891

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ProbabilityTheory

namespace OMA.Mo244891Proof

variable {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
variable {n : ℕ}

noncomputable def sampleAverage (f : α → ℝ) (x : Fin n → α) : ℝ :=
  (∑ i, f (x i)) / (n : ℝ)

theorem integrable_sample_coord {f : α → ℝ} (hf : Integrable f ν) (i : Fin n) :
    Integrable (fun x : Fin n → α => f (x i)) (Measure.pi (fun _ : Fin n => ν)) :=
  ((measurePreserving_eval (fun _ : Fin n => ν) i).integrable_comp
    hf.aestronglyMeasurable).2 hf

theorem integral_sample_sum {f : α → ℝ} (hf : Integrable f ν) :
    (∫ x : Fin n → α, ∑ i, f (x i) ∂(Measure.pi (fun _ : Fin n => ν))) =
      (n : ℝ) * (∫ x, f x ∂ν) := by
  rw [integral_finsetSum _ (fun i _ => integrable_sample_coord ν hf i)]
  have heval (i : Fin n) :
      (∫ x : Fin n → α, f (x i) ∂(Measure.pi (fun _ : Fin n => ν))) =
        ∫ y, f y ∂ν := by
    have mp := measurePreserving_eval (fun _ : Fin n => ν) i
    exact (integral_map mp.aemeasurable (mp.map_eq.symm ▸ hf.aestronglyMeasurable)).symm.trans
      (congrArg (fun μ => ∫ y, f y ∂μ) mp.map_eq)
  simp only [heval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem bounded_sample_bound {f : α → ℝ} (hf : Measurable f) {R t : ℝ}
    (hlo : ∀ x, 0 ≤ f x) (hhi : ∀ x, f x ≤ R) (hn : 0 < n) (ht : 0 < t) :
    (Measure.pi (fun _ : Fin n => ν)).real
      {x | t / 2 ≤ |sampleAverage f x - ∫ y, f y ∂ν|} ≤
      R ^ 2 / ((n : ℝ) * t ^ 2) := by
  let μ := Measure.pi (fun _ : Fin n => ν)
  let X (i : Fin n) (x : Fin n → α) := f (x i)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hm (i : Fin n) : Measurable (X i) :=
    hf.comp (measurePreserving_eval (fun _ : Fin n => ν) i).measurable
  have hx (i : Fin n) : MemLp (X i) 2 μ :=
    MemLp.of_bound (hm i).aestronglyMeasurable R
      (Filter.Eventually.of_forall fun x => by
        change ‖f (x i)‖ ≤ R
        simpa [Real.norm_eq_abs, abs_of_nonneg (hlo (x i))] using hhi (x i))
  have hs : MemLp (∑ i, X i) 2 μ := by
    rw [show (∑ i, X i) = (fun x => ∑ i, X i x) from
      funext fun x => Finset.sum_apply x _ _]
    exact memLp_finsetSum _ (fun i _ => hx i)
  have hindep : iIndepFun X μ :=
    iIndepFun_pi (X := fun _ : Fin n => f) (fun _ => hf.aemeasurable)
  have hv (i : Fin n) : variance (X i) μ ≤ R ^ 2 / 4 := by
    rw [variance_eq_sub (hx i)]
    have hi := MemLp.integrable (by norm_num) (hx i)
    have hsq := (hx i).integrable_sq
    have hle : (∫ x, X i x ^ 2 ∂μ) ≤ R * (∫ x, X i x ∂μ) := by
      rw [← integral_const_mul]
      exact integral_mono hsq (hi.const_mul R) fun x => by
        change f (x i) ^ 2 ≤ R * f (x i)
        rw [sq]
        exact mul_le_mul_of_nonneg_right (hhi (x i)) (hlo (x i))
    change (∫ x, X i x ^ 2 ∂μ) - (∫ x, X i x ∂μ) ^ 2 ≤ R ^ 2 / 4
    nlinarith [sq_nonneg ((∫ x, X i x ∂μ) - R / 2)]
  have hvsum : variance (∑ i, X i) μ ≤ (n : ℝ) * (R ^ 2 / 4) := calc
    _ = ∑ i, variance (X i) μ := by
      rw [variance_sum hx]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_eq_single i]
      · exact covariance_self (hm i).aemeasurable
      · intro j _ hj
        exact (hindep.indepFun hj.symm).covariance_eq_zero (hx i) (hx j)
      · exact fun h => (h hi).elim
    _ ≤ ∑ _ : Fin n, R ^ 2 / 4 := Finset.sum_le_sum fun i _ => hv i
    _ = _ := by simp
  have hc : 0 < (n : ℝ) * (t / 2) := by positivity
  have hcheb := meas_ge_le_variance_div_sq hs hc
  change μ.real _ ≤ _
  refine (measureReal_mono (s₂ := {x | (n : ℝ) * (t / 2) ≤
      |(∑ i, X i) x - ∫ y, (∑ i, X i) y ∂μ|}) ?_).trans ?_
  · intro x hx'
    have hmean : (∫ y, (∑ i, X i) y ∂μ) = (n : ℝ) * (∫ y, f y ∂ν) := by
      simp only [Finset.sum_apply]
      exact integral_sample_sum ν (Integrable.of_bound hf.aestronglyMeasurable R
        (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs, abs_of_nonneg (hlo x)] using hhi x))
    change t / 2 ≤ |sampleAverage f x - ∫ y, f y ∂ν| at hx'
    change (n : ℝ) * (t / 2) ≤ |(∑ i, X i) x - ∫ y, (∑ i, X i) y ∂μ|
    rw [hmean, Finset.sum_apply]
    have hscale : (∑ i, X i x) - (n : ℝ) * (∫ y, f y ∂ν) =
        (n : ℝ) * (sampleAverage f x - ∫ y, f y ∂ν) := by
      dsimp [X, sampleAverage]
      field_simp
    rw [hscale, abs_mul, abs_of_pos hn']
    exact mul_le_mul_of_nonneg_left hx' hn'.le
  · have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at hreal
    refine hreal.trans ?_
    calc
      _ ≤ ((n : ℝ) * (R ^ 2 / 4)) / ((n : ℝ) * (t / 2)) ^ 2 :=
        div_le_div_of_nonneg_right hvsum (sq_nonneg _)
      _ = _ := by field_simp; ring


theorem truncated_sample_bound {f : α → ℝ} (hf : Measurable f) (hi : Integrable f ν)
    (hf₀ : ∀ x, 0 ≤ f x) {R t : ℝ} (hn : 0 < n) (hR : 0 < R) (ht : 0 < t) :
    (Measure.pi (fun _ : Fin n => ν)).real
      {x | t ≤ |sampleAverage f x - ∫ y, f y ∂ν|} ≤
      R ^ 2 / ((n : ℝ) * t ^ 2) + 4 * (∫ y, max (f y - R) 0 ∂ν) / t := by
  let μ := Measure.pi (fun _ : Fin n => ν)
  let F (x : α) := min (f x) R
  let G (x : α) := max (f x - R) 0
  let a := ∫ y, F y ∂ν
  let b := ∫ y, G y ∂ν
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hF : Measurable F := hf.min measurable_const
  have hF₀ (x : α) : 0 ≤ F x := le_min (hf₀ x) hR.le
  have hFR (x : α) : F x ≤ R := min_le_right _ _
  have hG₀ (x : α) : 0 ≤ G x := le_max_right _ _
  have hiF : Integrable F ν := hi.inf (integrable_const R)
  have hiG : Integrable G ν := (hi.sub (integrable_const R)).sup (integrable_const 0)
  have hsplit (x : α) : f x = F x + G x := by
    by_cases h : f x ≤ R
    · simp [F, G, min_eq_left h, max_eq_right (sub_nonpos.mpr h)]
    · have h' := le_of_lt (lt_of_not_ge h)
      rw [show F x = R from min_eq_right h',
        show G x = f x - R from max_eq_left (sub_nonneg.mpr h')]
      ring
  have hmean : (∫ y, f y ∂ν) = a + b := by
    calc
      _ = ∫ y, F y + G y ∂ν := integral_congr_ae (Filter.Eventually.of_forall hsplit)
      _ = _ := integral_add hiF hiG
  let A : Set (Fin n → α) := {x | t / 2 ≤ |sampleAverage F x - a|}
  let H (x : Fin n → α) := sampleAverage G x + b
  let B : Set (Fin n → α) := {x | t / 2 ≤ H x}
  have hb : 0 ≤ b := integral_nonneg hG₀
  have hg (x : Fin n → α) : 0 ≤ sampleAverage G x :=
    div_nonneg (Finset.sum_nonneg fun i _ => hG₀ (x i)) hn'.le
  have hAi : μ.real A ≤ R ^ 2 / ((n : ℝ) * t ^ 2) :=
    bounded_sample_bound ν hF hF₀ hFR hn ht
  have hiSum : Integrable (fun x : Fin n → α => ∑ i, G (x i)) μ :=
    integrable_finsetSum _ (fun i _ => integrable_sample_coord ν hiG i)
  have hiAvg : Integrable (sampleAverage (n := n) G) μ := hiSum.div_const _
  have hiH : Integrable H μ := hiAvg.add (integrable_const b)
  have hMeanAvg : (∫ x : Fin n → α, sampleAverage G x ∂μ) = b := by
    unfold sampleAverage
    rw [integral_div, integral_sample_sum ν hiG]
    dsimp [b]
    field_simp
  have hMeanH : (∫ x, H x ∂μ) = 2 * b := by
    change (∫ x, sampleAverage G x + b ∂μ) = 2 * b
    rw [integral_add hiAvg (integrable_const b), hMeanAvg]
    simp
    ring
  have hBi : μ.real B ≤ 4 * b / t := by
    have hMarkov := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun x => add_nonneg (hg x) hb) hiH (t / 2)
    change t / 2 * μ.real B ≤ ∫ x, H x ∂μ at hMarkov
    rw [hMeanH] at hMarkov
    apply (le_div_iff₀ ht).2
    linarith
  have hsub : {x : Fin n → α | t ≤ |sampleAverage f x - ∫ y, f y ∂ν|} ⊆ A ∪ B := by
    intro x hx
    by_contra hnAB
    have hA : |sampleAverage F x - a| < t / 2 :=
      lt_of_not_ge fun h => hnAB (Or.inl h)
    have hB : H x < t / 2 := lt_of_not_ge fun h => hnAB (Or.inr h)
    have hG : |sampleAverage G x - b| ≤ H x := by
      change |sampleAverage G x - b| ≤ sampleAverage G x + b
      exact abs_le.mpr ⟨by linarith [hg x], by linarith⟩
    have hsum : sampleAverage f x = sampleAverage F x + sampleAverage G x := by
      unfold sampleAverage
      rw [← add_div, ← Finset.sum_add_distrib]
      exact congrArg (fun s : ℝ => s / (n : ℝ)) (Finset.sum_congr rfl fun i _ => hsplit (x i))
    have htriangle := abs_add_le (sampleAverage F x - a) (sampleAverage G x - b)
    change t ≤ |sampleAverage f x - ∫ y, f y ∂ν| at hx
    rw [hsum, hmean, show sampleAverage F x + sampleAverage G x - (a + b) =
      (sampleAverage F x - a) + (sampleAverage G x - b) by ring] at hx
    linarith
  exact (measureReal_mono hsub).trans ((measureReal_union_le A B).trans (add_le_add hAi hBi))

end OMA.Mo244891Proof

open OMA.S_mo_244891 OMA.Mo244891Proof

theorem OMA.solution : type_of% @OMA.S_mo_244891.main := by
  intro d n P Q hP hQ hn ν μ m hmean R t hR ht
  have hw₀ (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ weight P Q x :=
    Real.exp_nonneg _
  have hwi : Integrable (weight P Q) ν := by
    by_contra h
    rw [integral_undef h] at hmean
    have hp := Real.sqrt_pos.2 hP.det_pos
    have hq := Real.sqrt_pos.2 hQ.det_pos
    exact (ne_of_gt (div_pos hp hq)) hmean.symm
  have hw : Measurable (weight P Q) := by
    unfold weight Matrix.mulVec dotProduct
    fun_prop
  rw [← hmean]
  exact truncated_sample_bound ν hw hwi hw₀ hn hR ht
