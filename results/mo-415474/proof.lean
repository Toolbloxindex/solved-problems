import OMAStatements.S_mo_415474

-- Problem: Subquotients of representations and character
-- Credit: @Toolbloxindex

theorem OMA.solution : type_of% @OMA.S_mo_415474.main := by
  intro K U V W _ _ _ _ _ _ _ _ _ _ f g hf hg hd
  have hUV : Module.finrank K U ≤ Module.finrank K V :=
    LinearMap.finrank_le_finrank_of_injective hf
  have hWU : Module.finrank K W ≤ Module.finrank K U :=
    LinearMap.finrank_le_finrank_of_surjective hg
  have hU : Module.finrank K U = Module.finrank K V :=
    le_antisymm hUV (hd.symm ▸ hWU)
  exact ⟨⟨hf, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hU).mp hf⟩,
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hU.trans hd)).mpr hg, hg⟩⟩
