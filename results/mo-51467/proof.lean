import OMAStatements.S_mo_51467

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor Opposite

theorem OMA.solution : type_of% @OMA.S_mo_51467.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro C D E _ _ _ J F _ _ _ _ _ _ P _
    refine ⟨(J.sheafifyCompIso F P).symm, ?_⟩
    change J.toSheafify (P ⋙ F) ≫ (J.sheafifyCompIso F P).inv =
      whiskerRight (J.toSheafify P) F
    simp only [GrothendieckTopology.toSheafify_comp_sheafifyCompIso_inv]
  · intro C D A _ _ _ J K G _ _ _ _ _
    exact ⟨G.pushforwardContinuousSheafificationCompatibility A J K⟩
  · intro C D E _ _ _ J F _ _ _
    exact J.preservesSheafification_iff_of_adjunctions_of_hasSheafCompose F
      (sheafificationAdjunction J D) (sheafificationAdjunction J E)
