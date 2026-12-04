import OMAStatements.S_arxiv_2304_04823

namespace OMA.S_arxiv_2304_04823

open Real MeasureTheory Filter
open scoped Topology

theorem index_hasDerivAt_tanh (x : ℝ) : HasDerivAt tanh (sechSq x) x := by
  have ht : tanh = fun y : ℝ => sinh y / cosh y := funext Real.tanh_eq_sinh_div_cosh
  rw [ht]
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  apply h.congr_deriv
  unfold sechSq
  rw [← pow_two, ← pow_two, Real.cosh_sq_sub_sinh_sq]

theorem index_sechSq_eq (x : ℝ) : sechSq x = 1 - tanh x ^ 2 := by
  rw [sechSq, tanh_eq_sinh_div_cosh, div_pow]
  field_simp [(cosh_pos x).ne']
  nlinarith [cosh_sq_sub_sinh_sq x]

theorem index_sechSq_nonneg (x : ℝ) : 0 ≤ sechSq x := by
  unfold sechSq
  positivity

theorem index_continuous_sechSq : Continuous sechSq := by
  unfold sechSq
  exact continuous_const.div (continuous_cosh.pow 2) (fun x => pow_ne_zero _ (cosh_pos x).ne')

theorem index_integrable_sechSq : Integrable sechSq := by
  apply integrable_of_intervalIntegral_norm_bounded (a := fun t : ℝ => -t)
    (b := fun t : ℝ => t) (l := atTop) 2
  · intro t
    exact (index_continuous_sechSq.intervalIntegrable (-t) t).1
  · exact tendsto_neg_atTop_atBot
  · exact tendsto_id
  · apply Eventually.of_forall
    intro t
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (index_sechSq_nonneg _)]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => index_hasDerivAt_tanh x)
      (index_continuous_sechSq.intervalIntegrable (-t) t)]
    linarith [tanh_lt_one t, neg_one_lt_tanh (-t)]

theorem index_integrable_sechSq_pow_succ (n : ℕ) :
    Integrable (fun x => sechSq x ^ (n + 1)) := by
  apply index_integrable_sechSq.mono' (index_continuous_sechSq.pow _).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  have h₀ := index_sechSq_nonneg x
  have h₁ : sechSq x ≤ 1 := by rw [index_sechSq_eq]; linarith [sq_nonneg (tanh x)]
  change ‖sechSq x ^ (n + 1)‖ ≤ sechSq x
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h₀ _), pow_succ]
  calc
    sechSq x ^ n * sechSq x ≤ 1 * sechSq x :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ h₀ h₁) h₀
    _ = sechSq x := one_mul _

theorem index_integrable (ε : ℝ) : Integrable (indexIntegrand ε) := by
  have h₂ : Integrable (fun x => sechSq x ^ 2) := index_integrable_sechSq_pow_succ 1
  have h₃ : Integrable (fun x => sechSq x ^ 3) := index_integrable_sechSq_pow_succ 2
  have h :=
    ((index_integrable_sechSq.const_mul (-1 / 2 + ε ^ 2 + 4 * ε ^ 4)).add
      (h₂.const_mul (-(3 / 2) * ε ^ 2 - 12 * ε ^ 4))).add
      (h₃.const_mul (9 * ε ^ 4))
  apply h.congr
  apply Eventually.of_forall
  intro x
  simp only [Pi.add_apply, indexIntegrand]
  ring

theorem index_tanh_atTop : Tendsto tanh atTop (𝓝 1) := by
  have he : Tendsto (fun x : ℝ => exp (-x)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hc : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have h := (hc.sub (he.pow 2)).div (hc.add (he.pow 2)) (by norm_num)
  convert h using 1
  · funext x
    change tanh x = (1 - exp (-x) ^ 2) / (1 + exp (-x) ^ 2)
    rw [tanh_eq, exp_neg]
    field_simp [Real.exp_ne_zero]
  · norm_num

theorem index_tanh_atBot : Tendsto tanh atBot (𝓝 (-1)) := by
  have h := (index_tanh_atTop.comp tendsto_neg_atBot_atTop).neg
  simpa only [Function.comp_apply, tanh_neg, neg_neg] using h

noncomputable def indexPrimitivePolynomial (ε t : ℝ) : ℝ :=
  (-1 / 2 - ε ^ 2 / 2 + ε ^ 4) * t +
    (ε ^ 2 / 2 - 2 * ε ^ 4) * t ^ 3 + (9 / 5 * ε ^ 4) * t ^ 5

theorem index_hasDerivAt_primitive (ε x : ℝ) :
    HasDerivAt (fun t => indexPrimitivePolynomial ε (tanh t)) (indexIntegrand ε x) x := by
  have ht := index_hasDerivAt_tanh x
  have h := ((ht.const_mul (-1 / 2 - ε ^ 2 / 2 + ε ^ 4)).add
    ((ht.fun_pow 3).const_mul (ε ^ 2 / 2 - 2 * ε ^ 4))).add
    ((ht.fun_pow 5).const_mul (9 / 5 * ε ^ 4))
  apply h.congr_deriv
  unfold indexIntegrand
  rw [index_sechSq_eq]
  norm_num
  ring

end OMA.S_arxiv_2304_04823

open OMA.S_arxiv_2304_04823 Real MeasureTheory Filter in
open scoped Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2304_04823.main := by
  intro ε
  have hcont : Continuous (indexPrimitivePolynomial ε) := by
    unfold indexPrimitivePolynomial
    fun_prop
  refine ⟨index_integrable ε, ?_⟩
  rw [integral_of_hasDerivAt_of_tendsto (index_hasDerivAt_primitive ε) (index_integrable ε)
    ((hcont.tendsto (-1)).comp index_tanh_atBot) ((hcont.tendsto 1).comp index_tanh_atTop)]
  unfold indexPrimitivePolynomial
  ring
