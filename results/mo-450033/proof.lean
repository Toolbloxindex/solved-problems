import OMAStatements.S_mo_450033

open scoped Manifold ContDiff Topology

namespace OMA.P_mo_450033

noncomputable def shear :
    Diffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) ∞ where
  toFun p := (p.1, p.2 + Real.smoothTransition (p.1 - 1))
  invFun p := (p.1, p.2 - Real.smoothTransition (p.1 - 1))
  left_inv p := by simp
  right_inv p := by simp
  contMDiff_toFun := by
    apply ContDiff.contMDiff
    exact contDiff_fst.prodMk
      (contDiff_snd.add (Real.smoothTransition.contDiff.comp (contDiff_fst.sub contDiff_const)))
  contMDiff_invFun := by
    apply ContDiff.contMDiff
    exact contDiff_fst.prodMk
      (contDiff_snd.sub (Real.smoothTransition.contDiff.comp (contDiff_fst.sub contDiff_const)))

lemma shear_eq_id {p : ℝ × ℝ} (hp : p.1 ≤ 1) : shear p = p := by
  change (p.1, p.2 + Real.smoothTransition (p.1 - 1)) = p
  rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hp), add_zero]

lemma shear_eventuallyEq_id : (shear : ℝ × ℝ → ℝ × ℝ) =ᶠ[𝓝 (0, 0)] id := by
  have h : {p : ℝ × ℝ | p.1 < 1} ∈ 𝓝 ((0, 0) : ℝ × ℝ) :=
    (isOpen_lt continuous_fst continuous_const).mem_nhds (by norm_num)
  filter_upwards [h] with p hp
  exact shear_eq_id (le_of_lt hp)

end OMA.P_mo_450033

open OMA.P_mo_450033 in
theorem OMA.solution : type_of% @OMA.S_mo_450033.main := by
  intro h
  have hfix : shear ((0, 0) : ℝ × ℝ) = (0, 0) := shear_eq_id (by norm_num)
  have hmove := @h (ℝ × ℝ) _ _ _ (ℝ × ℝ) _ _ _ _ _ (0, 0) shear hfix (by
    intro n
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id]
    exact (shear_eventuallyEq_id.iteratedFDeriv ℝ n).eq_of_nhds) (2, 0)
  have hsnd := congrArg Prod.snd hmove
  change (0 : ℝ) + Real.smoothTransition (2 - 1) = 0 at hsnd
  rw [Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 - 1 by norm_num)] at hsnd
  norm_num at hsnd
