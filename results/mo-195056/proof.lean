import OMAStatements.S_mo_195056

open CategoryTheory OMA.S_mo_195056

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_195056.main) := by
  intro h
  have hcup : cupOne (0 : RealSingularCochain PUnit 1)
      (fun _ => 1 : RealSingularCochain PUnit 1) = 0 := by
    funext σ
    change (0 : ℝ) * 1 = 0
    exact zero_mul _
  obtain ⟨γ, hγ⟩ := h PUnit 0 0 (fun _ => 1) hcup
  let σ : SimplexCategory.toTop.obj (SimplexCategory.mk 1) ⟶ TopCat.of PUnit :=
    TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩
  have hσ := congrFun hγ σ
  change (1 : ℝ) = 0 * γ _ at hσ
  exact one_ne_zero (hσ.trans (zero_mul _))
