import OMAStatements.S_mo_333463

namespace OMA.Mo333463

open CategoryTheory CategoryTheory.Limits MonoidalCategory

theorem tensorUnitEndComm {C : Type*} [Category C] [MonoidalCategory C]
    (f g : End (𝟙_ C)) : f * g = g * f := by
  have hr (a : End (𝟙_ C)) :
      (a ▷ (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom ≫ a := by
    rw [unitors_equal, rightUnitor_naturality]
  have h₁ : (f ⊗ₘ g) ≫ (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom ≫ f ≫ g := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc, leftUnitor_naturality,
      ← Category.assoc, hr, Category.assoc]
  have h₂ : (f ⊗ₘ g) ≫ (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom ≫ g ≫ f := by
    rw [MonoidalCategory.tensorHom_def', Category.assoc, hr,
      ← Category.assoc, leftUnitor_naturality, Category.assoc]
  exact (cancel_epi (λ_ (𝟙_ C)).hom).mp (h₂.symm.trans h₁)

theorem biproductOffDiagonal {C : Type*} [Category C] [Abelian C] {n : ℕ} (S : Fin n → C)
    [HasBiproduct S] (comm : ∀ f g : End (⨁ S), f * g = g * f)
    (f : End (⨁ S)) (i j : Fin n) (h : i ≠ j) :
    biproduct.ι S i ≫ f ≫ biproduct.π S j = 0 := by
  classical
  have hc : f ≫ (biproduct.π S j ≫ biproduct.ι S j) =
      (biproduct.π S j ≫ biproduct.ι S j) ≫ f :=
    comm (biproduct.π S j ≫ biproduct.ι S j) f
  have hh := congrArg (fun x => biproduct.ι S i ≫ x ≫ biproduct.π S j) hc
  simpa [Category.assoc, biproduct.ι_π_ne_assoc S h] using hh

theorem simpleEndSemisimple {C : Type*} [Category C] [Abelian C] (X : C) [Simple X] :
    IsSemisimpleRing (End X) := by
  classical
  have : Nontrivial (End X) := by
    refine ⟨⟨1, 0, ?_⟩⟩
    intro h
    exact Simple.not_isZero X ((IsZero.iff_id_eq_zero X).mpr h)
  let divisionRing : DivisionRing (End X) := DivisionRing.ofIsUnitOrEqZero fun a => by
    by_cases h : a = 0
    · exact Or.inr h
    · exact Or.inl ((isUnit_iff_isIso a).mpr (isIso_of_hom_simple h))
  infer_instance

theorem biproductEndSemisimple {C : Type*} [Category C] [Abelian C] {n : ℕ} (S : Fin n → C)
    [HasBiproduct S] [∀ i, Simple (S i)] (comm : ∀ f g : End (⨁ S), f * g = g * f) :
    IsSemisimpleRing (End (⨁ S)) := by
  classical
  have (i : Fin n) : IsSemisimpleRing (End (S i)) := simpleEndSemisimple (S i)
  let diagonal : (∀ i, End (S i)) →+* End (⨁ S) :=
    { toFun := biproduct.map
      map_one' := by
        change biproduct.map (fun i => 𝟙 (S i)) = 𝟙 (⨁ S)
        apply biproduct.hom_ext'
        intro i
        simp
      map_zero' := by
        change biproduct.map (fun i => (0 : End (S i))) = 0
        apply biproduct.hom_ext'
        intro i
        simp
      map_mul' := by
        intro f g
        apply biproduct.hom_ext'
        intro i
        change biproduct.ι S i ≫ biproduct.map (fun j => g j ≫ f j) =
          biproduct.ι S i ≫ biproduct.map g ≫ biproduct.map f
        simp [Category.assoc]
      map_add' := by
        intro f g
        apply biproduct.hom_ext'
        intro i
        change biproduct.ι S i ≫ biproduct.map (fun j => f j + g j) =
          biproduct.ι S i ≫ (biproduct.map f + biproduct.map g)
        simp only [biproduct.ι_map, Preadditive.comp_add]
        exact Preadditive.add_comp (S i) (S i) (⨁ S) (f i) (g i) (biproduct.ι S i) }
  have hinj : Function.Injective diagonal := by
    intro f g h
    change biproduct.map f = biproduct.map g at h
    funext i
    simpa using congrArg (fun (t : End (⨁ S)) => biproduct.ι S i ≫ t ≫ biproduct.π S i) h
  have hsurj : Function.Surjective diagonal := by
    intro f
    refine ⟨fun i => biproduct.ι S i ≫ f ≫ biproduct.π S i, ?_⟩
    change biproduct.map (fun i => biproduct.ι S i ≫ f ≫ biproduct.π S i) = f
    apply biproduct.hom_ext
    intro j
    apply biproduct.hom_ext'
    intro i
    simp only [Category.assoc, biproduct.ι_map_assoc]
    by_cases h : i = j
    · subst j
      simp
    · simp [biproduct.ι_π_ne S h, biproductOffDiagonal S comm f i j h]
  exact (RingEquiv.ofBijective diagonal ⟨hinj, hsurj⟩).isSemisimpleRing

end OMA.Mo333463

open CategoryTheory CategoryTheory.Limits MonoidalCategory OMA.Mo333463 in
theorem OMA.solution : type_of% @OMA.S_mo_333463.main := by
  intro K _ C _ _ _ _ _ n S _ _ e
  refine ⟨tensorUnitEndComm, ?_⟩
  let conjugation : End (⨁ S) ≃+* End (𝟙_ C) :=
    MulEquiv.toRingEquiv e.symm.conj (by
      intro f g
      change e.symm.inv ≫ ((f : (⨁ S) ⟶ (⨁ S)) + g) ≫ e.symm.hom =
        (e.symm.inv ≫ f ≫ e.symm.hom) + (e.symm.inv ≫ g ≫ e.symm.hom)
      rw [Preadditive.add_comp, Preadditive.comp_add])
  have : IsSemisimpleRing (End (⨁ S)) := by
    apply biproductEndSemisimple S
    intro f g
    apply conjugation.injective
    simp only [map_mul, tensorUnitEndComm (conjugation f) (conjugation g)]
  exact conjugation.isSemisimpleRing
