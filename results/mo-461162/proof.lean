import OMAStatements.S_mo_461162

open CategoryTheory Opposite TopologicalSpace TopCat OMA.S_mo_461162

universe u v

-- Testing the sheaf condition against the one-point type gives the condition on sections.
private lemma concrete_sheaf {X : TopCat.{u}} (F : X.Presheaf (Type v)) (hF : F.IsSheaf) :
    Presieve.IsSheaf (Opens.grothendieckTopology X) F := by
  let G := F ⋙ coyoneda.obj (op (PUnit.{v+1} : Type v))
  have iso : G ≅ F :=
    NatIso.ofComponents
      (fun U => by
        change (PUnit.{v+1} ⟶ F.obj U) ≅ F.obj U
        exact Equiv.toIso
          { toFun := fun f => f PUnit.unit
            invFun := fun s => TypeCat.ofHom (fun _ => s)
            left_inv := fun f => by
              ext x
              cases x
              rfl
            right_inv := fun _ => rfl })
      (fun _ => rfl)
  exact Presieve.isSheaf_iso _ iso (hF _)

private lemma cover_gluing {X : TopCat.{u}} (F : X.Presheaf (Type v))
    (hF : Presieve.IsSheaf (Opens.grothendieckTopology X) F)
    {ι : Type u} (A : ι → Opens X) (V : Opens X)
    (hcover : (⨆ i, A i) = V) (hle : ∀ i, A i ≤ V)
    (s : (i : ι) → F.obj (op (A i)))
    (hs : Presieve.Arrows.Compatible F (fun i => homOfLE (hle i)) s) :
    ∃! t : F.obj (op V), ∀ i, F.map (homOfLE (hle i)).op t = s i := by
  let π := fun i => homOfLE (hle i)
  apply (Presieve.isSheafFor_arrows_iff F π).mp _ s hs
  apply (Presieve.isSheafFor_iff_generate _).mpr
  apply hF
  intro x hx
  have hx' : x ∈ ⨆ i, A i := hcover ▸ hx
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx'
  refine ⟨A i, π i, ?_, hi⟩
  exact Sieve.le_generate (Presieve.ofArrows A π) _ (π i) (Presieve.ofArrows.mk i)

-- Apply gluing to the empty cover of the empty open.
private lemma bot_subsingleton {X : TopCat.{u}} (F : X.Presheaf (Type v))
    (hF : Presieve.IsSheaf (Opens.grothendieckTopology X) F) :
    Subsingleton (F.obj (op (⊥ : Opens X))) := by
  let A : PEmpty.{u+1} → Opens X := fun i => PEmpty.elim i
  have hA : (⨆ i, A i) = ⊥ := by simp
  obtain ⟨s, _, hs⟩ := cover_gluing F hF A ⊥ hA (fun i => PEmpty.elim i)
    (fun i => PEmpty.elim i) (fun i => PEmpty.elim i)
  exact ⟨fun a b => (hs a (fun i => PEmpty.elim i)).trans
      (hs b (fun i => PEmpty.elim i)).symm⟩

private lemma punit_isSheaf (X : TopCat.{u}) :
    Presheaf.IsSheaf (X := X) ((Functor.const (Opens X)ᵒᵖ).obj (PUnit.{v+1} : Type v)) :=
  CategoryTheory.Presheaf.isSheaf_of_isTerminal _ Limits.Types.isTerminalPUnit

private lemma point_cover {X : TopCat.{u}} [DiscreteTopology X] (U : Opens X) :
    (⨆ x : U, pointOpen (x : X)) = U := by
  apply le_antisymm
  · exact iSup_le (fun x => Set.singleton_subset_iff.mpr x.2)
  · intro x hx
    apply Opens.mem_iSup.mpr
    exact ⟨⟨x, hx⟩, rfl⟩

private lemma point_inf {X : TopCat.{u}} [DiscreteTopology X] {U : Opens X}
    {x y : U} (h : x ≠ y) : pointOpen (x : X) ⊓ pointOpen (y : X) = ⊥ := by
  apply le_antisymm _ bot_le
  intro z hz
  change z = (x : X) ∧ z = (y : X) at hz
  exact (h (Subtype.ext (hz.1.symm.trans hz.2))).elim


private lemma point_bijective (X : TopCat.{u}) [DiscreteTopology X]
    (F : X.Presheaf (Type v)) (hF : F.IsSheaf) (U : Opens X) :
    Function.Bijective (pointRestrictions F U) := by
  let A := fun x : U => pointOpen (x : X)
  let hle : ∀ x, A x ≤ U := fun x => Set.singleton_subset_iff.mpr x.2
  have sheaf := concrete_sheaf F hF
  have empty_sections := bot_subsingleton F sheaf
  have glue (s : (x : U) → F.obj (op (A x))) :
      ∃! t, pointRestrictions F U t = s := by
    have hc : Presieve.Arrows.Compatible F (fun x => homOfLE (hle x)) s := by
      intro x y W f g _
      by_cases h : x = y
      · subst y
        rw [Subsingleton.elim f g]
      · have hW : W = ⊥ := by
          apply le_antisymm _ bot_le
          calc
            W ≤ A x ⊓ A y := le_inf (leOfHom f) (leOfHom g)
            _ = ⊥ := point_inf h
        have hWsections : Subsingleton (F.obj (op W)) := by
          rw [hW]
          exact empty_sections
        exact Subsingleton.elim _ _
    obtain ⟨t, ht, hu⟩ := cover_gluing F sheaf A U (point_cover U) hle s hc
    exact ⟨t, funext ht, fun a ha => hu a (congrFun ha)⟩
  constructor
  · intro a b hab
    obtain ⟨t, _, ht⟩ := glue (pointRestrictions F U a)
    exact (ht a rfl).trans (ht b hab.symm).symm
  · intro s
    obtain ⟨t, ht, _⟩ := glue s
    exact ⟨t, ht⟩

-- The terminal sheaf on two points has one global section and two tagged singleton sections.
private lemma coproduct_fails :
    ¬ (∀ (X : TopCat.{u}) [DiscreteTopology X] (F : X.Presheaf (Type v)),
      F.IsSheaf → ∀ U : Opens X,
      Nonempty (F.obj (op U) ≃ Σ x : U, F.obj (op (pointOpen (x : X))))) := by
  intro h
  let : TopologicalSpace (ULift.{u} Bool) := ⊥
  let : DiscreteTopology (ULift.{u} Bool) := ⟨rfl⟩
  let X := TopCat.of (ULift.{u} Bool)
  let F : X.Presheaf (Type v) := (Functor.const (Opens X)ᵒᵖ).obj PUnit.{v+1}
  obtain ⟨e⟩ := h X F (punit_isSheaf X) ⊤
  let a : (⊤ : Opens X) := ⟨ULift.up false, trivial⟩
  let b : (⊤ : Opens X) := ⟨ULift.up true, trivial⟩
  have hs : Subsingleton (F.obj (op (⊤ : Opens X))) :=
    inferInstanceAs (Subsingleton PUnit.{v+1})
  have hab : (⟨a, PUnit.unit⟩ : Σ x : (⊤ : Opens X), F.obj (op (pointOpen (x : X)))) =
      ⟨b, PUnit.unit⟩ := e.symm.injective (hs.elim _ _)
  have hbool : false = true := congrArg (fun x => x.1.1.down) hab
  exact Bool.noConfusion hbool

theorem OMA.solution : type_of% @OMA.S_mo_461162.main := by
  exact ⟨point_bijective, coproduct_fails⟩
