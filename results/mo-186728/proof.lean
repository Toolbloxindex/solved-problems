import OMAStatements.S_mo_186728

-- Credit: @Toolbloxindex

open MeasureTheory

namespace McDiarmidCounterexample

noncomputable def marginal : Fin 1 → Measure Bool :=
  fun _ ↦ (PMF.uniformOfFintype Bool).toMeasure

instance (i : Fin 1) : IsProbabilityMeasure (marginal i) := by
  unfold marginal
  infer_instance

noncomputable def sample (x : Fin 1 → Bool) : ℝ :=
  if x 0 then 1 / 2 else -(1 / 2)

lemma measurable_sample : StronglyMeasurable sample :=
  StronglyMeasurable.of_discrete

lemma bounded_changes (x : Fin 1 → Bool) (i : Fin 1) (y : Bool) :
    ‖sample x - sample (Function.update x i y)‖ ≤ 1 := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  cases hx : x 0 <;> cases y <;>
    norm_num [sample, hx, Function.update_self, Real.norm_eq_abs]

lemma singleton_mass (b : Bool) :
    Measure.pi marginal {fun _ ↦ b} = (2 : ENNReal)⁻¹ := by
  have hbox : ({fun _ : Fin 1 ↦ b} : Set (Fin 1 → Bool)) =
      Set.univ.pi (fun _ ↦ {b}) := by
    ext x
    simp [funext_iff]
  rw [hbox, Measure.pi_pi, Fin.prod_univ_one]
  rw [marginal, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b)]
  simp [PMF.uniformOfFintype_apply]

lemma mean_zero : ∫ x, sample x ∂(Measure.pi marginal) = 0 := by
  have hf : Integrable sample (Measure.pi marginal) := Integrable.of_finite
  rw [integral_fintype hf]
  let e := (Equiv.funUnique (Fin 1) Bool).symm
  rw [← e.sum_comp (fun x ↦ (Measure.pi marginal).real {x} • sample x)]
  rw [Fintype.sum_bool]
  change (Measure.pi marginal).real {fun _ ↦ true} • (1 / 2 : ℝ) +
    (Measure.pi marginal).real {fun _ ↦ false} • (-(1 / 2) : ℝ) = 0
  simp only [measureReal_def, singleton_mass, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, smul_eq_mul]
  norm_num

end McDiarmidCounterexample

open McDiarmidCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_186728.main) := by
  intro h
  have bound := h 1 Bool marginal (fun _ ↦ inferInstance) ℝ sample (fun _ ↦ 1)
    measurable_sample bounded_changes (1 / 4) (by norm_num)
  rw [mean_zero] at bound
  have hevent : {x : Fin 1 → Bool | (1 / 4 : ℝ) < ‖sample x - 0‖} = Set.univ := by
    ext x
    cases hx : x 0 <;> norm_num [sample, hx, Real.norm_eq_abs]
  rw [hevent, measure_univ, Fin.sum_univ_one] at bound
  have hlt : ENNReal.ofReal (Real.exp (-2 * (1 / 4 : ℝ) ^ 2 / 1 ^ 2)) < 1 := by
    apply ENNReal.ofReal_lt_one.mpr
    apply Real.exp_lt_one_iff.mpr
    norm_num
  exact (not_le_of_gt hlt) bound
