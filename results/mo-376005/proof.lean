import OMAStatements.S_mo_376005

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

private theorem mo376005_appTop_iso_of_projection_eq
    {X S : Scheme} (f : X ⟶ S) [EffectiveEpi f]
    (h : (pullback.fst f f).appTop = (pullback.snd f f).appTop) :
    IsIso f.appTop := by
  let F := Scheme.Γ.rightOp
  let adj := ΓSpec.adjunction
  let e := (adj.homEquiv X (F.obj X)) (𝟙 (F.obj X))
  have he {Z : Scheme} (g₁ g₂ : Z ⟶ X) (hg : g₁ ≫ f = g₂ ≫ f) :
      g₁ ≫ e = g₂ ≫ e := by
    let l := pullback.lift g₁ g₂ hg
    have hsections : g₁.appTop = g₂.appTop := calc
      g₁.appTop = (l ≫ pullback.fst f f).appTop := by simp only [l, pullback.lift_fst]
      _ = (l ≫ pullback.snd f f).appTop := by simp only [Scheme.Hom.comp_appTop, h]
      _ = g₂.appTop := by simp only [l, pullback.lift_snd]
    rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left]
    have hmap : F.map g₁ = F.map g₂ := congrArg Quiver.Hom.op hsections
    rw [hmap]
  let g := EffectiveEpi.desc f e he
  have hg : f ≫ g = e := EffectiveEpi.fac f e he
  let φ := (adj.homEquiv S (F.obj X)).symm g
  have hinv : F.map f ≫ φ = 𝟙 _ := by
    rw [← adj.homEquiv_naturality_left_symm, hg]
    exact Equiv.symm_apply_apply _ _
  have : F.IsLeftAdjoint := ⟨Scheme.Spec, ⟨adj⟩⟩
  have : Epi (F.map f) := inferInstance
  have hother : φ ≫ F.map f = 𝟙 _ := by
    apply (cancel_epi (F.map f)).mp
    rw [← Category.assoc, hinv, Category.id_comp, Category.comp_id]
  have : IsIso f.appTop.op := show IsIso (F.map f) from ⟨⟨φ, hinv, hother⟩⟩
  exact isIso_of_op f.appTop

private theorem mo376005_field_image_closed_ne_univ {k : Type*} [Field k]
    {X : Scheme} (q : X ⟶ Spec (CommRingCat.of (Polynomial k)))
    [IsProper (q ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k)))] :
    IsClosed (Set.range q) ∧ Set.range q ≠ Set.univ := by
  let p := Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k))
  have : IsProper (q ≫ p) := inferInstance
  have : IsProper q := IsProper.of_comp q p
  constructor
  · have hq : IsClosedMap q := q.isClosedMap
    simpa using hq Set.univ isClosed_univ
  · intro hs
    have : Surjective q := ⟨Set.range_eq_univ.mp hs⟩
    have : UniversallyClosed p := UniversallyClosed.of_comp_surjective q p
    have hi : IsIntegralHom p :=
      IsIntegralHom.iff_universallyClosed_and_isAffineHom.mpr ⟨inferInstance, inferInstance⟩
    have hC : (Polynomial.C : k →+* Polynomial k).IsIntegral :=
      IsIntegralHom.SpecMap_iff.mp hi
    have hx : IsIntegral k (Polynomial.X : Polynomial k) := hC Polynomial.X
    exact Polynomial.transcendental_X k hx.isAlgebraic

private theorem mo376005_field_image_subsingleton {k : Type*} [Field k]
    {X : Scheme} [PreconnectedSpace X] (q : X ⟶ Spec (CommRingCat.of (Polynomial k)))
    [IsProper (q ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k)))] :
    (Set.range q).Subsingleton := by
  obtain ⟨hclosed, hproper⟩ := mo376005_field_image_closed_ne_univ q
  let Z : Set (PrimeSpectrum (Polynomial k)) := Set.range q
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal Z).mp hclosed
  have hI₀ : I ≠ ⊥ := by
    intro h
    apply hproper
    change Z = Set.univ
    rw [hI, h]
    simp [PrimeSpectrum.zeroLocus]
  obtain ⟨a, haI, ha⟩ := (Submodule.ne_bot_iff I).mp hI₀
  let ρ := PrimeSpectrum.comap (AdjoinRoot.mk a)
  have hsubset : Z ⊆ Set.range ρ := by
    intro x hx
    have hax : a ∈ x.asIdeal := by
      rw [hI] at hx
      exact hx haI
    apply (PrimeSpectrum.mem_range_comap_iff (AdjoinRoot.mk a)).2
    rw [Ideal.comap_map_of_surjective _ AdjoinRoot.mk_surjective]
    apply sup_eq_left.mpr
    intro b hb
    exact x.asIdeal.mem_of_dvd (AdjoinRoot.mk_eq_zero.mp hb) hax
  have : Module.Finite k (AdjoinRoot a) := (AdjoinRoot.powerBasis ha).finite
  have : IsArtinianRing (AdjoinRoot a) := IsArtinianRing.of_finite k _
  let e := (PrimeSpectrum.isEmbedding_comap_of_surjective (AdjoinRoot a)
    (AdjoinRoot.mk a) AdjoinRoot.mk_surjective).toHomeomorph
  let q' : X → PrimeSpectrum (AdjoinRoot a) :=
    fun x => e.symm ⟨q x, hsubset (Set.mem_range_self x)⟩
  have hc : Continuous q' := e.symm.continuous.comp (q.continuous.subtype_mk _)
  have hs := (isPreconnected_range hc).subsingleton
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  exact congrArg Subtype.val (e.symm.injective (hs (Set.mem_range_self x) (Set.mem_range_self y)))

private theorem mo376005_into_spec_ext {A : CommRingCat} {T : Scheme}
    {g h : T ⟶ Spec A} (happ : g.appTop = h.appTop) : g = h := by
  let e := ΓSpec.adjunction.homEquiv T (op A)
  let φ : A ⟶ Γ(T, ⊤) := (e.symm g).unop
  let ψ : A ⟶ Γ(T, ⊤) := (e.symm h).unop
  have hg : e φ.op = g := e.apply_symm_apply g
  have hh : e ψ.op = h := e.apply_symm_apply h
  have hφ : (Scheme.ΓSpecIso A).hom ≫ φ = (Scheme.ΓSpecIso A).hom ≫ ψ := by
    calc
      _ = (e φ.op).appTop := (ΓSpec_adjunction_homEquiv_eq (X := T) (B := A) φ).symm
      _ = g.appTop := congrArg Scheme.Hom.appTop hg
      _ = h.appTop := happ
      _ = (e ψ.op).appTop := (congrArg Scheme.Hom.appTop hh).symm
      _ = _ := ΓSpec_adjunction_homEquiv_eq (X := T) (B := A) ψ
  have hcancel : φ = ψ := (cancel_epi (Scheme.ΓSpecIso A).hom).mp hφ
  rw [← hg, ← hh, hcancel]

private theorem mo376005_field_point_comparison {k : Type*} [Field k]
    {T : Scheme} [PreconnectedSpace T] (f : T ⟶ Spec (CommRingCat.of k)) [IsProper f]
    (a b : Spec (CommRingCat.of k) ⟶ T) (ha : a ≫ f = 𝟙 _) (hb : b ≫ f = 𝟙 _) :
    a.appTop = b.appTop := by
  ext s
  let K := CommRingCat.of k
  let R := CommRingCat.of (Polynomial k)
  let C : K ⟶ R := CommRingCat.ofHom Polynomial.C
  let μ : K ⟶ Γ(T, ⊤) := (Scheme.ΓSpecIso K).inv ≫ f.appTop
  let φ : R ⟶ Γ(T, ⊤) := CommRingCat.ofHom (Polynomial.eval₂RingHom μ.hom s)
  let q := (ΓSpec.adjunction.homEquiv T (op R)) φ.op
  have hC : C ≫ φ = μ := by
    ext x
    change Polynomial.eval₂RingHom μ.hom s (Polynomial.C x) = μ.hom x
    simp [Polynomial.eval₂RingHom]
  have hq : q ≫ Spec.map C = f := by
    apply mo376005_into_spec_ext
    apply (cancel_epi (Scheme.ΓSpecIso K).inv).1
    rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
      Category.assoc, ΓSpecIso_inv_ΓSpec_adjunction_homEquiv φ, hC]
  have hop : IsProper (q ≫ Spec.map C) := by
    rw [hq]
    infer_instance
  have hs : (Set.range q).Subsingleton := mo376005_field_image_subsingleton q
  let x : PrimeSpectrum k := ⟨⊥, Ideal.isPrime_bot⟩
  let v (j : Spec K ⟶ T) : k := (Scheme.ΓSpecIso K).hom (j.appTop s)
  let eval (j : Spec K ⟶ T) : R ⟶ K := CommRingCat.ofHom (Polynomial.evalRingHom (v j))
  have hEval (j : Spec K ⟶ T) (hj : j ≫ f = 𝟙 _) : j ≫ q = Spec.map (eval j) := by
    apply mo376005_into_spec_ext
    rw [Scheme.Hom.comp_appTop, ΓSpec_adjunction_homEquiv_eq φ]
    apply (cancel_mono (Scheme.ΓSpecIso K).hom).1
    simp only [Category.assoc, Scheme.ΓSpecIso_naturality]
    apply (cancel_epi (Scheme.ΓSpecIso R).hom).2
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro c
      have hEvalC : (eval j).hom (Polynomial.C c) = c := by
        change Polynomial.eval (v j) (Polynomial.C c) = c
        rw [Polynomial.eval_C]
      rw [hEvalC]
      change (Scheme.ΓSpecIso K).hom (j.appTop (φ (C c))) = c
      have hh := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hC) c
      change φ (C c) = μ c at hh
      rw [hh]
      change (Scheme.ΓSpecIso K).hom (j.appTop (f.appTop ((Scheme.ΓSpecIso K).inv c))) = c
      rw [← CommRingCat.comp_apply f.appTop j.appTop, ← Scheme.Hom.comp_appTop, hj,
        Scheme.Hom.id_appTop]
      change ((Scheme.ΓSpecIso K).inv ≫ (Scheme.ΓSpecIso K).hom) c = c
      rw [Iso.inv_hom_id]
      rfl
    · have hEvalX : (eval j).hom Polynomial.X = v j := by
        change Polynomial.eval (v j) Polynomial.X = v j
        rw [Polynomial.eval_X]
      rw [hEvalX]
      change (Scheme.ΓSpecIso K).hom (j.appTop (Polynomial.eval₂RingHom μ.hom s Polynomial.X)) = v j
      simp [v, Polynomial.eval₂RingHom]
  have hx : (a ≫ q) x = (b ≫ q) x :=
    hs ⟨a x, rfl⟩ ⟨b x, rfl⟩
  rw [hEval a ha, hEval b hb] at hx
  have hm : Polynomial.X - Polynomial.C (v a) ∈ ((Spec.map (eval a)) x).asIdeal := by
    change Polynomial.eval (v a) _ = 0
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
  rw [hx] at hm
  change Polynomial.eval (v b) _ = 0 at hm
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hm
  have hv : v a = v b := (sub_eq_zero.mp hm).symm
  calc
    a.appTop s = ((Scheme.ΓSpecIso K).hom ≫ (Scheme.ΓSpecIso K).inv) (a.appTop s) := by simp
    _ = (Scheme.ΓSpecIso K).inv (v a) := rfl
    _ = (Scheme.ΓSpecIso K).inv (v b) := congrArg _ hv
    _ = ((Scheme.ΓSpecIso K).hom ≫ (Scheme.ΓSpecIso K).inv) (b.appTop s) := rfl
    _ = b.appTop s := by simp

private theorem mo376005_geometric_point_comparison {k : Type*} [Field k]
    {X S : Scheme} (f : X ⟶ S) [IsProper f] [GeometricallyConnected f]
    (a b : Spec (CommRingCat.of k) ⟶ X) (hab : a ≫ f = b ≫ f) :
    a.appTop = b.appTop := by
  let π := pullback.snd f (a ≫ f)
  let α := pullback.lift (f := f) (g := a ≫ f) a (𝟙 _) (by simp)
  let β := pullback.lift (f := f) (g := a ≫ f) b (𝟙 _) (by simpa using hab.symm)
  have : IsProper π := inferInstance
  have : GeometricallyConnected π := inferInstance
  have : ConnectedSpace ↥(pullback f (a ≫ f)) :=
    GeometricallyConnected.connectedSpace_of_subsingleton π
  have h := mo376005_field_point_comparison π α β
    (by simp only [π, α, pullback.lift_snd]) (by simp only [π, β, pullback.lift_snd])
  calc
    a.appTop = (α ≫ pullback.fst f (a ≫ f)).appTop := by simp only [α, pullback.lift_fst]
    _ = (β ≫ pullback.fst f (a ≫ f)).appTop := by simp only [Scheme.Hom.comp_appTop, h]
    _ = b.appTop := by simp only [β, pullback.lift_fst]

private theorem mo376005_projection_eq_of_isReduced {X S : Scheme}
    (f : X ⟶ S) [IsProper f] [GeometricallyConnected f] [IsReduced (pullback f f)] :
    (pullback.fst f f).appTop = (pullback.snd f f).appTop := by
  let a := pullback.fst f f
  let b := pullback.snd f f
  let F := Scheme.Γ.rightOp
  let adj := ΓSpec.adjunction
  let e := (adj.homEquiv X (F.obj X)) (𝟙 (F.obj X))
  have he : a ≫ e = b ≫ e := by
    refine ext_of_fromSpecResidueField_eq _ _ (terminal.from _) Set.univ dense_univ ?_
      (Subsingleton.elim _ _)
    intro z _
    let j := (pullback f f).fromSpecResidueField z
    change j ≫ (a ≫ e) = j ≫ (b ≫ e)
    rw [← Category.assoc, ← Category.assoc, ← adj.homEquiv_naturality_left,
      ← adj.homEquiv_naturality_left]
    have h : (j ≫ a).appTop = (j ≫ b).appTop := by
      apply mo376005_geometric_point_comparison f
      calc
        (j ≫ a) ≫ f = j ≫ (a ≫ f) := Category.assoc _ _ _
        _ = j ≫ (b ≫ f) := congrArg (fun k : pullback f f ⟶ S => j ≫ k) pullback.condition
        _ = (j ≫ b) ≫ f := (Category.assoc _ _ _).symm
    have hmap : F.map (j ≫ a) = F.map (j ≫ b) := congrArg Quiver.Hom.op h
    rw [hmap]
  have hmap : F.map a = F.map b := by
    rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left] at he
    have h' := (adj.homEquiv _ _).injective he
    change F.map a ≫ 𝟙 _ = F.map b ≫ 𝟙 _ at h'
    simpa only [Category.comp_id] using h'
  exact congrArg Quiver.Hom.unop hmap

private theorem mo376005_field_appTop_iso {k : Type*} [Field k]
    {T : Scheme} (f : T ⟶ Spec (CommRingCat.of k)) [IsProper f] [Flat f]
    [GeometricallyConnected f] [GeometricallyReduced f] : IsIso f.appTop := by
  have hT : AlgebraicGeometry.IsReduced T :=
    GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian f
  have hNT : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian f
  have : AlgebraicGeometry.IsReduced (pullback f f) := inferInstance
  exact mo376005_appTop_iso_of_projection_eq f (mo376005_projection_eq_of_isReduced f)

private theorem mo376005_appTop_iso_of_section_kernel_eq_zero
    {X S : Scheme} (f : X ⟶ S) (j : S ⟶ X) (hj : j ≫ f = 𝟙 S)
    (hker : ∀ s : Γ(X, ⊤), j.appTop s = 0 → s = 0) : IsIso f.appTop := by
  have hcomp : f.appTop ≫ j.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop, hj, Scheme.Hom.id_appTop]
  refine ⟨⟨j.appTop, hcomp, ?_⟩⟩
  ext s
  change f.appTop (j.appTop s) = s
  have hcancel (r : Γ(S, ⊤)) : j.appTop (f.appTop r) = r := by
    change (f.appTop ≫ j.appTop) r = r
    rw [hcomp]
    rfl
  exact sub_eq_zero.mp (hker _ (by rw [map_sub, hcancel, sub_self]))

private theorem mo376005_appTop_section_comp_eq_id
    {X S : Scheme} (f : X ⟶ S) [IsIso f.appTop] (j : S ⟶ X)
    (hj : j ≫ f = 𝟙 S) : j.appTop ≫ f.appTop = 𝟙 _ := by
  have hcomp : f.appTop ≫ j.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop, hj, Scheme.Hom.id_appTop]
  apply (cancel_epi f.appTop).mp
  rw [← Category.assoc, hcomp, Category.id_comp, Category.comp_id]

private theorem mo376005_projection_eq_of_snd_iso
    {X S : Scheme} (f : X ⟶ S) [IsIso (pullback.snd f f).appTop] :
    (pullback.fst f f).appTop = (pullback.snd f f).appTop := by
  let j := pullback.diagonal f
  have ha : (pullback.fst f f).appTop ≫ j.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop, pullback.diagonal_fst, Scheme.Hom.id_appTop]
  have hb : j.appTop ≫ (pullback.snd f f).appTop = 𝟙 _ :=
    mo376005_appTop_section_comp_eq_id _ j (pullback.diagonal_snd f)
  calc
    (pullback.fst f f).appTop = (pullback.fst f f).appTop ≫
        (j.appTop ≫ (pullback.snd f f).appTop) := by rw [hb, Category.comp_id]
    _ = (pullback.snd f f).appTop := by rw [← Category.assoc, ha, Category.id_comp]

private theorem mo376005_app_iso_of_restrict_appTop_iso
    {X S : Scheme} (f : X ⟶ S) (V : S.Opens) (h : IsIso (f ∣_ V).appTop) :
    IsIso (f.app V) := by
  have hV : V.ι ''ᵁ ⊤ = V := by simp
  rw [← hV]
  rw [morphismRestrict_appTop] at h
  have cancel {R : CommRingCat} {V₁ V₂ : X.Opens} (a : R ⟶ Γ(X, V₁))
      (e : V₂ = V₁) (ha : IsIso (a ≫ X.presheaf.map (eqToHom e).op)) : IsIso a := by
    subst V₂
    simpa using ha
  exact cancel _ _ h


open scoped BigOperators
open MvPolynomial

private theorem mo376005_lift_polynomial {A σ : Type*} [CommRing A] [IsLocalRing A]
    (o : MonomialOrder σ) (g : MvPolynomial σ (IsLocalRing.ResidueField A)) (hg : g ≠ 0) :
    ∃ p : MvPolynomial σ A, MvPolynomial.map (IsLocalRing.residue A) p = g ∧
      o.degree p = o.degree g ∧ IsUnit (o.leadingCoeff p) := by
  classical
  choose c hc using IsLocalRing.residue_surjective (R := A)
  let p : MvPolynomial σ A := ∑ d ∈ g.support, monomial d (c (coeff d g))
  have hpc (d : σ →₀ ℕ) :
      coeff d p = if d ∈ g.support then c (coeff d g) else 0 := by
    simp [p, coeff_sum, coeff_monomial]
  have hmap : MvPolynomial.map (IsLocalRing.residue A) p = g := by
    ext d
    rw [coeff_map, hpc]
    by_cases hd : d ∈ g.support
    · simp [hd, hc]
    · have hzero : coeff d g = 0 := by simpa [mem_support_iff] using hd
      simp [hd, hzero]
  have hs : p.support = g.support := by
    ext d
    by_cases hd : d ∈ g.support
    · have hne : c (coeff d g) ≠ 0 := by
        intro he
        have h := hc (coeff d g)
        rw [he, map_zero] at h
        exact (mem_support_iff.mp hd) h.symm
      simpa [mem_support_iff, hpc, hd] using hne
    · simp [mem_support_iff, hpc, hd]
  have hdeg : o.degree p = o.degree g := by
    simp only [MonomialOrder.degree, hs]
  refine ⟨p, hmap, hdeg, ?_⟩
  have hn : IsLocalRing.residue A (o.leadingCoeff p) ≠ 0 := by
    have he := congrArg (coeff (o.degree p)) hmap
    change coeff (o.degree p) (MvPolynomial.map (IsLocalRing.residue A) p) =
      coeff (o.degree p) g at he
    rw [coeff_map] at he
    change IsLocalRing.residue A (coeff (o.degree p) p) ≠ 0
    rw [he, hdeg]
    exact (o.leadingCoeff_ne_zero_iff).mpr hg
  apply IsLocalRing.notMem_maximalIdeal.mp
  intro hm
  have hh : o.leadingCoeff p ∈ RingHom.ker (IsLocalRing.residue A) := by
    rwa [IsLocalRing.ker_residue]
  exact hn (RingHom.mem_ker.mp hh)

private theorem mo376005_finite_leading {k σ : Type*} [Field k] [Finite σ]
    (o : MonomialOrder σ) (I : Ideal (MvPolynomial σ k)) :
    ∃ T : Finset (MvPolynomial σ k),
      (∀ g ∈ T, g ∈ I ∧ g ≠ 0) ∧
      ∀ g ∈ I, g ≠ 0 → ∃ t ∈ T, o.degree t ≤ o.degree g := by
  classical
  let S : Set (MvPolynomial σ k) := {g | g ∈ I ∧ g ≠ 0}
  let μ : MvPolynomial σ k → MvPolynomial σ k := fun g => monomial (o.degree g) 1
  let L : Ideal (MvPolynomial σ k) := Ideal.span (μ '' S)
  obtain ⟨F, hF⟩ := IsNoetherian.noetherian L
  have hF' : (↑F : Set (MvPolynomial σ k)) ⊆ ↑L := by
    rw [← hF]
    exact Submodule.subset_span
  obtain ⟨G, hG, hFG⟩ := Submodule.subset_span_finite_of_subset_span hF'
  have hg (g : G) : g.val ∈ μ '' S := hG g.property
  choose t ht hμ using hg
  let T := G.attach.image t
  refine ⟨T, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
    exact ht q
  · intro g hg hg₀
    have hL : μ g ∈ L := Ideal.subset_span ⟨g, ⟨hg, hg₀⟩, rfl⟩
    have hspan : L ≤ Ideal.span (↑G : Set (MvPolynomial σ k)) := by
      rw [← hF]
      exact Ideal.span_le.mpr hFG
    have hrange : (↑G : Set (MvPolynomial σ k)) =
        (fun d => monomial d (1 : k)) '' (o.degree '' (↑T : Set (MvPolynomial σ k))) := by
      ext p
      constructor
      · intro hp
        let q : G := ⟨p, hp⟩
        exact ⟨o.degree (t q), ⟨t q, Finset.mem_image.mpr ⟨q, Finset.mem_attach _ _, rfl⟩, rfl⟩, hμ q⟩
      · rintro ⟨_, ⟨_, htG, rfl⟩, rfl⟩
        obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp htG
        change μ (t q) ∈ (↑G : Set (MvPolynomial σ k))
        rw [hμ q]
        exact q.property
    have hG' := hspan hL
    rw [hrange, mem_ideal_span_monomial_image] at hG'
    have hmem : o.degree g ∈ (μ g).support := by
      simp [μ, support_monomial]
    obtain ⟨_, ⟨t, htT, rfl⟩, htdeg⟩ := hG' _ hmem
    exact ⟨t, htT, htdeg⟩

private theorem mo376005_finite_coefficient_ideal {A B ι : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [Finite ι] (m : Ideal A) (b : ι → B)
    (hb : ∀ i, b i ∈ Ideal.map (algebraMap A B) m) :
    ∃ K : Ideal A, K.FG ∧ K ≤ m ∧ ∀ i, b i ∈ Ideal.map (algebraMap A B) K := by
  classical
  letI := Fintype.ofFinite ι
  have hsub : (↑(Finset.univ.image b) : Set B) ⊆
      ↑(Ideal.span ((algebraMap A B) '' (m : Set A))) := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hb i
  obtain ⟨F, hF, hspan⟩ := Submodule.subset_span_finite_of_subset_span hsub
  have hel (i : F) : ∃ a : A, a ∈ m ∧ algebraMap A B a = i.val := hF i.property
  choose a ha he using hel
  let K : Ideal A := Ideal.span (↑(F.attach.image a) : Set A)
  refine ⟨K, ⟨_, rfl⟩, ?_, ?_⟩
  · apply Ideal.span_le.mpr
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact ha i
  · intro i
    apply (Ideal.span_le.mpr ?_ : Ideal.span (↑F : Set B) ≤ Ideal.map (algebraMap A B) K)
    exact hspan (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    intro x hx
    let j : F := ⟨x, hx⟩
    rw [← show algebraMap A B (a j) = x from he j]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span
      (Finset.mem_image.mpr ⟨j, Finset.mem_attach _ _, rfl⟩))

universe v

private theorem mo376005_spanning_lifts {A : Type*} {B : Type v} {C : Type*} [CommRing A] [IsLocalRing A]
    [CommRing B] [Algebra A B] [Algebra.FiniteType A B]
    [CommRing C] [Algebra (IsLocalRing.ResidueField A) C]
    (q : B →+* C) (hq : q.comp (algebraMap A B) =
      (algebraMap (IsLocalRing.ResidueField A) C).comp (IsLocalRing.residue A))
    (hker : RingHom.ker q ≤ Ideal.map (algebraMap A B) (IsLocalRing.maximalIdeal A)) :
    ∃ (ι : Type v) (b : ι → B) (K : Ideal A), K.FG ∧ K ≤ IsLocalRing.maximalIdeal A ∧
      LinearIndependent (IsLocalRing.ResidueField A) (q ∘ b) ∧
      Submodule.span A (Set.range b) ⊔ K • ⊤ = ⊤ := by
  classical
  obtain ⟨σ, φ, hφ⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial (R := A) (S := B)).mp inferInstance
  let k := IsLocalRing.ResidueField A
  let ψ : MvPolynomial σ k →ₐ[k] C := aeval (fun i => q (φ (X i)))
  have hcomp (p : MvPolynomial σ A) : ψ (MvPolynomial.map (IsLocalRing.residue A) p) = q (φ p) := by
    have he : ψ.toRingHom.comp (MvPolynomial.map (IsLocalRing.residue A)) =
        q.comp φ.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          MvPolynomial.map_C]
        change ψ (algebraMap k (MvPolynomial σ k) (IsLocalRing.residue A a)) =
          q (φ (algebraMap A (MvPolynomial σ A) a))
        rw [AlgHom.commutes, AlgHom.commutes]
        exact (DFunLike.congr_fun hq a).symm
      · intro i
        simp [ψ]
    exact DFunLike.congr_fun he p
  letI : LinearOrder σ := LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
  let o : MonomialOrder σ := MonomialOrder.degLex
  obtain ⟨T, hT, hcover⟩ := mo376005_finite_leading o (RingHom.ker ψ.toRingHom)
  have hLift (i : T) := mo376005_lift_polynomial o i.val (hT i.val i.property).2
  choose p hp hdeg hunit using hLift
  let ι := {n : σ →₀ ℕ // ∀ i : T, ¬ o.degree i.val ≤ n}
  let b : ι → B := fun i => φ (monomial i.val 1)
  have hzero (i : T) : φ (p i) ∈
      Ideal.map (algebraMap A B) (IsLocalRing.maximalIdeal A) := by
    apply hker
    rw [RingHom.mem_ker, ← hcomp, hp]
    exact RingHom.mem_ker.mp (hT i.val i.property).1
  obtain ⟨K, hKfg, hKle, hK⟩ :=
    mo376005_finite_coefficient_ideal (IsLocalRing.maximalIdeal A) (fun i => φ (p i)) hzero
  refine ⟨ι, b, K, hKfg, hKle, ?_, ?_⟩
  · have hb (i : ι) : q (b i) = ψ (monomial i.val 1) := by
      rw [← hcomp, map_monomial, map_one]
    rw [show q ∘ b = fun i => ψ (monomial i.val 1) from funext hb]
    apply linearIndependent_iff.mpr
    intro l hl
    let r : MvPolynomial σ k := (Finsupp.linearCombination k (fun i : ι => monomial i.val 1)) l
    have hr : ψ r = 0 := by
      simpa only [r, Finsupp.linearCombination_apply, Finsupp.sum,
        map_sum, map_smul] using hl
    have hcoeff (d : σ →₀ ℕ) (hd : ∃ i : T, o.degree i.val ≤ d) : coeff d r = 0 := by
      rw [show r = ∑ i ∈ l.support, l i • monomial i.val 1 from rfl, coeff_sum]
      apply Finset.sum_eq_zero
      intro i _
      have hne : i.val ≠ d := by
        intro he
        obtain ⟨t, ht⟩ := hd
        exact i.property t (he.symm ▸ ht)
      simp [smul_monomial, coeff_monomial, hne]
    have hr0 : r = 0 := by
      by_contra hn
      obtain ⟨t, ht, hd⟩ := hcover r (RingHom.mem_ker.mpr hr) hn
      exact (o.leadingCoeff_ne_zero_iff.mpr hn)
        (hcoeff (o.degree r) ⟨⟨t, ht⟩, hd⟩)
    have hli : LinearIndependent k (fun i : ι => (monomial i.val 1 : MvPolynomial σ k)) := by
      exact (basisMonomials σ k).linearIndependent.comp Subtype.val Subtype.val_injective
    exact linearIndependent_iff.mp hli l hr0
  · apply top_unique
    intro x _
    obtain ⟨f, rfl⟩ := hφ x
    obtain ⟨g, r, hfr, _, hr⟩ := MonomialOrder.div (m := o) hunit f
    rw [hfr, map_add]
    apply Submodule.add_mem
    · apply (le_sup_right : K • (⊤ : Submodule A B) ≤ _)
      rw [Ideal.smul_top_eq_map]
      rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
      apply Submodule.sum_mem
      intro i _
      change φ (g i • p i) ∈ Ideal.map (algebraMap A B) K
      rw [smul_eq_mul, map_mul]
      exact Ideal.mul_mem_left _ _ (hK i)
    · apply (le_sup_left : Submodule.span A (Set.range b) ≤ _)
      have hsum := congrArg φ (MvPolynomial.as_sum r)
      rw [map_sum] at hsum
      rw [hsum]
      apply Submodule.sum_mem
      intro d hd
      let i : ι := ⟨d, fun j => by simpa only [hdeg] using hr d hd j⟩
      have hm : monomial d (coeff d r) = coeff d r • monomial d 1 := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      rw [hm, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)


private theorem mo376005_lift_independent {A M N ι : Type*}
    [CommRing A] [IsLocalRing A] [AddCommGroup M] [Module A M] [Module.Flat A M]
    [AddCommGroup N] [Module (IsLocalRing.ResidueField A) N]
    (q : M →ₛₗ[IsLocalRing.residue A] N) (v : ι → M)
    (hv : LinearIndependent (IsLocalRing.ResidueField A) (q ∘ v)) :
    LinearIndependent A v := by
  classical
  let k := IsLocalRing.ResidueField A
  let r := IsLocalRing.residue A
  refine linearIndependent_iff'.mpr ?_
  intro s c hc i hi
  let F := s → A
  let f : F := fun j => c j.val
  let x : F →ₗ[A] M := (Pi.basisFun A s).constr A (fun j => v j.val)
  have ex (w : F) : x w = ∑ j : s, w j • v j.val := by
    rw [Module.Basis.constr_apply, Finsupp.sum_fintype]
    · rfl
    · intro
      exact zero_smul _ _
  have hx : x f = 0 := by
    rw [ex]
    exact (Finset.sum_attach s (fun j => c j • v j)).trans hc
  obtain ⟨n, a, y, hxy, ha⟩ := Module.Flat.exists_factorization_of_apply_eq_zero_of_free hx
  let E := Finsupp.linearEquivFunOnFinite A A (Fin n)
  let a' : F →ₗ[A] (Fin n → A) := E.toLinearMap ∘ₗ a
  let y' : (Fin n → A) →ₗ[A] M := y ∘ₗ E.symm.toLinearMap
  have ht (w : F) : y' (a' w) = x w := by
    rw [hxy]
    simp [y', a']
  have hz : a' f = 0 := by simp [a', ha]
  let mat := LinearMap.toMatrix' a'
  let a₀ : (s → k) →ₗ[k] (Fin n → k) := Matrix.toLin' (mat.map r)
  let y₀ : (Fin n → k) →ₗ[k] N :=
    (Pi.basisFun k (Fin n)).constr k (fun j => q (y' (Pi.single j 1)))
  have hy₀ (w : Fin n → A) : y₀ (fun j => r (w j)) = q (y' w) := by
    have he (z : Fin n → A) : z = ∑ j : Fin n, z j • Pi.single j (1 : A) := by
      simpa only [Pi.basisFun_repr, Pi.basisFun_apply] using
        ((Pi.basisFun A (Fin n)).sum_repr z).symm
    rw [Module.Basis.constr_apply, Finsupp.sum_fintype]
    · simp only [Pi.basisFun_repr]
      conv_rhs => rw [he w]
      simp only [map_sum, map_smul, LinearMap.map_smulₛₗ]
      rfl
    · intro
      exact zero_smul _ _
  have hcol (j : s) : a₀ (Pi.single j 1) = fun l => r (a' (Pi.single j 1) l) := by
    ext l
    change Matrix.toLin' (mat.map r) (Pi.single j 1) l = _
    rw [← LinearMap.toMatrix'_apply, LinearMap.toMatrix'_toLin']
    change r (LinearMap.toMatrix' a' l j) = _
    rw [LinearMap.toMatrix'_apply]
  have hya (j : s) : y₀ (a₀ (Pi.single j 1)) = q (v j.val) := by
    rw [hcol, hy₀, ht]
    congr 1
    rw [← Pi.basisFun_apply, Module.Basis.constr_basis]
  have ha₀ : a₀.ker = ⊥ := by
    apply LinearMap.ker_eq_bot.mpr
    have hv' : LinearIndependent k (fun j : s => q (v j.val)) :=
      hv.comp Subtype.val Subtype.val_injective
    have hcomp : LinearIndependent k (fun j : s => (y₀ ∘ₗ a₀) (Pi.basisFun k s j)) := by
      simp only [LinearMap.comp_apply, Pi.basisFun_apply, hya]
      exact hv'
    have hker : (y₀ ∘ₗ a₀).ker = ⊥ := by
      apply LinearMap.ker_eq_bot.mpr
      apply (injective_iff_map_eq_zero _).mpr
      intro w hw
      have hc' : (Pi.basisFun k s).constr k (fun j => (y₀ ∘ₗ a₀) (Pi.basisFun k s j)) =
          y₀ ∘ₗ a₀ := (Pi.basisFun k s).constr_eq k (fun _ => rfl)
      have hw' : (Finsupp.linearCombination k (fun j => (y₀ ∘ₗ a₀) (Pi.basisFun k s j)))
          ((Pi.basisFun k s).repr w) = 0 := by
        have hsum := (Pi.basisFun k s).constr_apply k
          (fun j => (y₀ ∘ₗ a₀) (Pi.basisFun k s j)) w
        rw [hc', hw] at hsum
        rw [Finsupp.linearCombination_apply]
        exact hsum.symm
      simpa using congrArg (Pi.basisFun k s).repr.symm
        (linearIndependent_iff.mp hcomp _ hw')
    intro z z' hz
    apply LinearMap.ker_eq_bot.mp hker
    exact congrArg y₀ hz
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective a₀ ha₀
  choose t ht' using IsLocalRing.residue_surjective (R := A)
  let LM : Matrix s (Fin n) A := (LinearMap.toMatrix' L).map t
  have hLM : LM.map r = LinearMap.toMatrix' L := by
    ext j l
    exact ht' _
  have hred : (LM * mat).map r = 1 := by
    rw [Matrix.map_mul, hLM, ← show LinearMap.toMatrix' a₀ = mat.map r from
      LinearMap.toMatrix'_toLin' _, ← LinearMap.toMatrix'_comp, hL, LinearMap.toMatrix'_id]
  have hdet : r (LM * mat).det = 1 := by
    rw [RingHom.map_det]
    change ((LM * mat).map r).det = 1
    rw [hred, Matrix.det_one]
  have hu : IsUnit (LM * mat).det := by
    apply IsLocalRing.notMem_maximalIdeal.mp
    intro hm
    have hmem : (LM * mat).det ∈ RingHom.ker (IsLocalRing.residue A) := by
      rwa [IsLocalRing.ker_residue]
    have hw : r (LM * mat).det = 0 := RingHom.mem_ker.mp hmem
    rw [hdet] at hw
    exact one_ne_zero hw
  have hmat : mat.mulVec f = 0 := by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    exact hz
  have hfinal : f = 0 := by
    calc
      f = ((LM * mat)⁻¹ * (LM * mat)).mulVec f := by
        rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
      _ = 0 := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hmat]
        simp
  exact congrFun hfinal ⟨i, hi⟩


private theorem mo376005_mem_span_of_torsion {A M : Type*}
    [CommRing A] [IsLocalRing A] [AddCommGroup M] [Module A M] [Module.Flat A M]
    (x : M) (hx : ∀ a ∈ IsLocalRing.maximalIdeal A, ∃ n : ℕ, a ^ n • x = 0)
    (W : Submodule A M) (K : Ideal A) (hK : K.FG) (hm : K ≤ IsLocalRing.maximalIdeal A)
    (hW : W ⊔ K • ⊤ = ⊤) : x ∈ W := by
  classical
  let I : Ideal A := (LinearMap.toSpanSingleton A M x).ker
  have hrad : K ≤ I.radical := by
    intro a ha
    obtain ⟨n, hn⟩ := hx a (hm ha)
    exact ⟨n, hn⟩
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad hK
  have hpow (d : ℕ) : W ⊔ K ^ d • ⊤ = ⊤ := by
    induction d with
    | zero => simp
    | succ d ih =>
      calc
        W ⊔ K ^ (d + 1) • ⊤ = W ⊔ K • (K ^ d • ⊤) := by
          rw [pow_succ', Submodule.mul_smul]
        _ = W ⊔ K • (W ⊔ K ^ d • ⊤) := by
          rw [Submodule.smul_sup, ← sup_assoc, sup_eq_left.mpr
            (Submodule.smul_le.mpr fun r _ m hm' => W.smul_mem r hm')]
        _ = ⊤ := by rw [ih, hW]
  let J := K ^ n
  let f : A →ₗ[A] M := LinearMap.toSpanSingleton A M x
  have hcomp : f ∘ₗ (Submodule.subtype J) = 0 := by
    ext a
    exact hn a.property
  haveI : Module.Finite A J := Module.Finite.of_fg hK.pow
  obtain ⟨d, a, y, he, hj⟩ := Module.Flat.exists_factorization_of_comp_eq_zero_of_free hcomp
  have hh (i : Fin d) (r : A) (hr : r ∈ J) : (a 1) i * r = 0 := by
    have hh := DFunLike.congr_fun hj (⟨r, hr⟩ : J)
    change a r = 0 at hh
    have heq : a (r • (1 : A)) = 0 := by simpa using hh
    rw [map_smul] at heq
    have hh' := DFunLike.congr_fun heq i
    change r * (a 1) i = 0 at hh'
    rwa [mul_comm]
  have hsmul (i : Fin d) (b : M) : (a 1) i • b ∈ W := by
    have hb : b ∈ W ⊔ J • ⊤ := by rw [hpow n]; exact Submodule.mem_top
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hb
    have hz : (a 1) i • v = 0 := by
      apply Submodule.smul_induction_on (p := fun v : M => (a 1) i • v = 0) hv
      · intro r hr z hz
        rw [smul_smul, hh i r hr, zero_smul]
      · intro u v hu hv
        rw [smul_add, hu, hv, add_zero]
    rw [← huv, smul_add, hz, add_zero]
    exact W.smul_mem _ hu
  have hx' : x = y (a 1) := by
    have hh := DFunLike.congr_fun he 1
    simpa [f] using hh
  have hy : y (a 1) = ∑ i ∈ (a 1).support, (a 1) i • y (Finsupp.single i 1) := by
    calc
      _ = y (∑ i ∈ (a 1).support, Finsupp.single i ((a 1) i)) :=
        congrArg y (Finsupp.sum_single (a 1)).symm
      _ = _ := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [← Finsupp.smul_single_one, map_smul]
  rw [hx', hy]
  exact Submodule.sum_mem _ (fun i _ => hsmul i _)


open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

private theorem mo376005_exists_affine_cover_map {X : Scheme} [CompactSpace X] :
    ∃ (U : Scheme) (u : U ⟶ X), IsAffine U ∧ Flat u ∧
      LocallyOfFiniteType u ∧ Surjective u := by
  classical
  let C := X.affineCover.finiteSubcover
  haveI (i : C.I₀) : IsAffine (C.X i) := by
    change IsAffine (X.affineCover.finiteSubcover.X i)
    rw [Scheme.OpenCover.finiteSubcover_X X.affineCover i]
    infer_instance
  let U := ∐ C.X
  let u : U ⟶ X := Sigma.desc C.f
  have hU : IsAffine U := by
    dsimp [U]
    infer_instance
  have hf : Flat u := by
    letI : IsZariskiLocalAtSource @Flat := HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Flat)
    apply IsZariskiLocalAtSource.sigmaDesc (P := @Flat)
    intro i
    infer_instance
  have ht : LocallyOfFiniteType u := by
    letI : IsZariskiLocalAtSource @LocallyOfFiniteType :=
      HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.FiniteType)
    apply IsZariskiLocalAtSource.sigmaDesc (P := @LocallyOfFiniteType)
    intro i
    infer_instance
  have hs : Surjective u := by
    constructor
    intro x
    obtain ⟨y, hy⟩ := C.covers x
    refine ⟨Sigma.ι C.X (C.idx x) y, ?_⟩
    change (Sigma.ι C.X (C.idx x) ≫ u) y = x
    simpa [u] using hy
  exact ⟨U, u, hU, hf, ht, hs⟩

private theorem mo376005_eq_of_family {X : Scheme} {ι : Type*} (U : ι → Scheme)
    (u : ∀ i, U i ⟶ X) (hExt : ∀ {Y : Scheme} (f g : X ⟶ Y),
      (∀ i, u i ≫ f = u i ≫ g) → f = g)
    (s t : Γ(X, ⊤)) (h : ∀ i, (u i).appTop s = (u i).appTop t) : s = t := by
  let R := CommRingCat.of (Polynomial (Γ(X, ⊤)))
  let φ (a : Γ(X, ⊤)) : R ⟶ Γ(X, ⊤) :=
    CommRingCat.ofHom (Polynomial.evalRingHom a)
  have he : X.toSpecΓ ≫ Spec.map (φ s) = X.toSpecΓ ≫ Spec.map (φ t) := by
    apply hExt
    intro i
    have hh : φ s ≫ (u i).appTop = φ t ≫ (u i).appTop := by
      apply CommRingCat.hom_ext
      apply Polynomial.ringHom_ext
      · intro a
        change (u i).appTop (Polynomial.eval s (Polynomial.C a)) =
          (u i).appTop (Polynomial.eval t (Polynomial.C a))
        simp only [Polynomial.eval_C]
      · change (u i).appTop (Polynomial.eval s Polynomial.X) =
          (u i).appTop (Polynomial.eval t Polynomial.X)
        simpa only [Polynomial.eval_X] using h i
    calc
      _ = (U i).toSpecΓ ≫ Spec.map (φ s ≫ (u i).appTop) := by
        rw [← Category.assoc, Scheme.toSpecΓ_naturality, Category.assoc, Spec.map_comp]
      _ = (U i).toSpecΓ ≫ Spec.map (φ t ≫ (u i).appTop) := by rw [hh]
      _ = _ := by
        rw [← Category.assoc, Scheme.toSpecΓ_naturality, Category.assoc, Spec.map_comp]
  have hp := congrArg Scheme.Hom.appTop he
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop,
    Scheme.ΓSpecIso_naturality, Scheme.ΓSpecIso_naturality] at hp
  have hφ : φ s = φ t := (cancel_epi (Scheme.ΓSpecIso R).hom).mp hp
  have hh := congrArg (fun f : R ⟶ Γ(X, ⊤) => f (Polynomial.X : Polynomial (Γ(X, ⊤)))) hφ
  change Polynomial.eval s Polynomial.X = Polynomial.eval t Polynomial.X at hh
  simpa only [Polynomial.eval_X] using hh

private theorem mo376005_appTop_injective_of_epi {X Y : Scheme} (g : X ⟶ Y)
    [Epi g] : Function.Injective g.appTop := by
  intro s t h
  exact mo376005_eq_of_family (fun _ : Unit => X) (fun _ => g)
    (fun f₁ f₂ h' => (cancel_epi g).mp (h' ())) s t (fun _ => h)

private theorem mo376005_desc_element {X U : Scheme} (u : U ⟶ X) [EffectiveEpi u]
    (b : Γ(U, ⊤)) (hb : (pullback.fst u u).appTop b = (pullback.snd u u).appTop b) :
    ∃ a : Γ(X, ⊤), u.appTop a = b := by
  let E := RingHom.eqLocus (pullback.fst u u).appTop.hom (pullback.snd u u).appTop.hom
  let R := CommRingCat.of E
  let φ : R ⟶ Γ(U, ⊤) := CommRingCat.ofHom E.subtype
  let adj := ΓSpec.adjunction
  let e := (adj.homEquiv U (op R)) φ.op
  have he {Z : Scheme} (g₁ g₂ : Z ⟶ U) (hg : g₁ ≫ u = g₂ ≫ u) : g₁ ≫ e = g₂ ≫ e := by
    let l := pullback.lift g₁ g₂ hg
    have hpb : φ ≫ (pullback.fst u u).appTop = φ ≫ (pullback.snd u u).appTop := by
      ext z
      exact z.property
    have happ : φ ≫ g₁.appTop = φ ≫ g₂.appTop := calc
      _ = (φ ≫ (pullback.fst u u).appTop) ≫ l.appTop := by
        rw [Category.assoc, ← Scheme.Hom.comp_appTop, pullback.lift_fst]
      _ = (φ ≫ (pullback.snd u u).appTop) ≫ l.appTop := by rw [hpb]
      _ = _ := by rw [Category.assoc, ← Scheme.Hom.comp_appTop, pullback.lift_snd]
    let F := Scheme.Γ.rightOp
    have heq : F.map g₁ ≫ φ.op = F.map g₂ ≫ φ.op := congrArg Quiver.Hom.op happ
    calc
      _ = (adj.homEquiv Z (op R)) (F.map g₁ ≫ φ.op) :=
        (adj.homEquiv_naturality_left g₁ φ.op).symm
      _ = (adj.homEquiv Z (op R)) (F.map g₂ ≫ φ.op) := congrArg (adj.homEquiv Z (op R)) heq
      _ = _ := adj.homEquiv_naturality_left g₂ φ.op
  let g := EffectiveEpi.desc u e he
  let ψ := ((adj.homEquiv X (op R)).symm g).unop
  have hψ : ψ ≫ u.appTop = φ := by
    have hh : Scheme.Γ.rightOp.map u ≫ (adj.homEquiv X (op R)).symm g = φ.op := by
      rw [← adj.homEquiv_naturality_left_symm, EffectiveEpi.fac u e he]
      exact Equiv.symm_apply_apply _ _
    exact congrArg Quiver.Hom.unop hh
  exact ⟨ψ (⟨b, hb⟩ : E), DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hψ) ⟨b, hb⟩⟩


open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct

universe u

private noncomputable def mo376005_scalar {A : CommRingCat} {U : Scheme} (f : U ⟶ Spec A) :
    A ⟶ Γ(U, ⊤) :=
  (Scheme.ΓSpecIso A).inv ≫ f.appTop

private theorem mo376005_scalar_comp {A : CommRingCat} {U V : Scheme}
    (f : U ⟶ Spec A) (v : V ⟶ U) :
    mo376005_scalar (v ≫ f) = mo376005_scalar f ≫ v.appTop := by
  rw [mo376005_scalar, mo376005_scalar, Scheme.Hom.comp_appTop, Category.assoc]

private theorem mo376005_affine_base_change {A R : CommRingCat.{u}} [Algebra A R]
    {U P : Scheme.{u}} [IsAffine U] (f : U ⟶ Spec A)
    (a : P ⟶ U) (b : P ⟶ Spec R)
    (h : IsPullback a b f (Spec.map (CommRingCat.ofHom (algebraMap A R)))) :
    letI : Algebra A Γ(U, ⊤) := (mo376005_scalar f).hom.toAlgebra
    ∃ e : Γ(P, ⊤) ⟶ CommRingCat.of (R ⊗[A] Γ(U, ⊤)),
      IsIso e ∧ a.appTop ≫ e = CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom := by
  let B := Γ(U, ⊤)
  let r : A ⟶ R := CommRingCat.ofHom (algebraMap A R)
  letI : Algebra A B := (mo376005_scalar f).hom.toAlgebra
  let T := CommRingCat.of (R ⊗[A] B)
  let ρ : B ⟶ T := CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom
  let ι : R ⟶ T := CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom
  let eU := U.isoSpec
  have heU : eU.hom ≫ Spec.map (mo376005_scalar f) = f := by
    change U.toSpecΓ ≫ Spec.map (mo376005_scalar f) = f
    rw [mo376005_scalar, Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality,
      Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  have hh : IsPullback (Spec.map ρ) (Spec.map ι) (Spec.map (mo376005_scalar f))
      (Spec.map r) := by
    apply isPullback_SpecMap_of_isPushout
    exact (CommRingCat.isPushout_tensorProduct A R B).flip
  have hsquare : IsPullback eU.inv (Spec.map (mo376005_scalar f))
      f (𝟙 (Spec A)) := by
    apply IsPullback.of_horiz_isIso
    refine ⟨?_⟩
    calc
      eU.inv ≫ f = eU.inv ≫ (eU.hom ≫ Spec.map (mo376005_scalar f)) :=
        congrArg (fun g => eU.inv ≫ g) heU.symm
      _ = Spec.map (mo376005_scalar f) ≫ 𝟙 _ := by simp
  have h0 : IsPullback (Spec.map ρ ≫ eU.inv) (Spec.map ι) f (Spec.map r) :=
    by simpa only [Category.comp_id] using hh.paste_horiz hsquare
  let e0 : Spec T ≅ P := h0.isoPullback ≪≫ h.isoPullback.symm
  have he0 : e0.hom ≫ a = Spec.map ρ ≫ eU.inv := by
    change (h0.isoPullback.hom ≫ h.isoPullback.inv) ≫ a = _
    rw [Category.assoc, h.isoPullback_inv_fst, h0.isoPullback_hom_fst]
  have hight : eU.inv.appTop ≫ (Scheme.ΓSpecIso B).hom = 𝟙 _ := by
    have hh := congrArg Scheme.Hom.appTop eU.hom_inv_id
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop] at hh
    have htop : eU.hom.appTop = (Scheme.ΓSpecIso B).hom := by
      exact Scheme.toSpecΓ_appTop U
    rwa [htop] at hh
  let e : Γ(P, ⊤) ⟶ T := e0.hom.appTop ≫ (Scheme.ΓSpecIso T).hom
  have hIso : IsIso e0.hom.appTop := by
    change IsIso (Scheme.Γ.map e0.hom.op)
    infer_instance
  refine ⟨e, ?_, ?_⟩
  · change IsIso (e0.hom.appTop ≫ (Scheme.ΓSpecIso T).hom)
    infer_instance
  · rw [show e = e0.hom.appTop ≫ (Scheme.ΓSpecIso T).hom from rfl, ← Category.assoc,
    ← Scheme.Hom.comp_appTop, he0, Scheme.Hom.comp_appTop,
    Category.assoc, Scheme.ΓSpecIso_naturality, ← Category.assoc, hight, Category.id_comp]

private theorem mo376005_residue_ker {A : Type*} [CommRing A] [IsLocalRing A]
    {U P : Scheme} [IsAffine U] (f : U ⟶ Spec (CommRingCat.of A))
    (a : P ⟶ U) (b : P ⟶ Spec (CommRingCat.of (IsLocalRing.ResidueField A)))
    (h : IsPullback a b f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue A)))) :
    letI : Algebra A Γ(U, ⊤) := (mo376005_scalar f).hom.toAlgebra
    RingHom.ker a.appTop.hom ≤ Ideal.map (algebraMap A Γ(U, ⊤)) (IsLocalRing.maximalIdeal A) := by
  let k := IsLocalRing.ResidueField A
  let B := Γ(U, ⊤)
  letI : Algebra A B := (mo376005_scalar f).hom.toAlgebra
  letI : Algebra A k := (IsLocalRing.residue A).toAlgebra
  obtain ⟨e, _, he⟩ := mo376005_affine_base_change f a b h
  let J := Ideal.map (algebraMap A B) (IsLocalRing.maximalIdeal A)
  let Q := B ⧸ J
  let t : k →ₐ[A] Q := Ideal.Quotient.liftₐ (IsLocalRing.maximalIdeal A)
    (Algebra.ofId A Q) (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_map_of_mem (algebraMap A B) hx))
  let q : B →ₐ[A] Q := Ideal.Quotient.mkₐ A J
  let L : k →ₗ[A] B →ₗ[A] Q :=
    { toFun := fun a => (LinearMap.mul A Q (t a)).comp q.toLinearMap
      map_add' := by
        intro a b
        ext x
        simp [add_mul]
      map_smul' := by
        intro a b
        ext x
        change t.toLinearMap (a • b) * q x = a • (t b * q x)
        rw [map_smul, smul_mul_assoc]
        rfl }
  let l : (k ⊗[A] B) →ₗ[A] Q := TensorProduct.lift L
  intro x hx
  have hh := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) x
  change e (a.appTop x) = (1 : k) ⊗ₜ[A] x at hh
  have hx' : a.appTop x = 0 := hx
  rw [hx', map_zero] at hh
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  have hl := congrArg l hh.symm
  change l ((1 : k) ⊗ₜ[A] x) = l 0 at hl
  rw [map_zero] at hl
  change q x = 0
  simpa [l, L] using hl


open scoped TensorProduct

private theorem mo376005_flat_prod {A M N : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] [Module.Flat A M]
    [AddCommGroup N] [Module A N] [Module.Flat A N] : Module.Flat A (M × N) := by
  apply Module.Flat.iff_rTensor_injective.mpr
  intro I hI x y he
  let e := TensorProduct.prodRight A A I M N
  let e' := TensorProduct.prodRight A A A M N
  have hc (z : I ⊗[A] (M × N)) :
      e' (LinearMap.rTensor (M × N) I.subtype z) =
        (LinearMap.rTensor M I.subtype (e z).1, LinearMap.rTensor N I.subtype (e z).2) := by
    induction z using TensorProduct.induction_on with
    | zero => simp <;> rfl
    | tmul a b =>
      simp only [e, e', LinearMap.rTensor_tmul, TensorProduct.prodRight_tmul]
    | add z₁ z₂ h₁ h₂ =>
      simp only [map_add, h₁, h₂, Prod.fst_add, Prod.snd_add]
      rfl
  have hh := congrArg e' he
  rw [hc, hc] at hh
  apply e.injective
  apply Prod.ext
  · exact (Module.Flat.iff_rTensor_injective.mp (inferInstance : Module.Flat A M) (I := I) hI)
      (congrArg Prod.fst hh)
  · exact (Module.Flat.iff_rTensor_injective.mp (inferInstance : Module.Flat A N) (I := I) hI)
      (congrArg Prod.snd hh)


open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

private theorem mo376005_scalar_change {A R : CommRingCat} (r : A ⟶ R)
    {U V : Scheme} (f : U ⟶ Spec A) (g : V ⟶ Spec R) (a : V ⟶ U)
    (h : a ≫ f = g ≫ Spec.map r) :
    mo376005_scalar f ≫ a.appTop = r ≫ mo376005_scalar g := by
  rw [← mo376005_scalar_comp, h, mo376005_scalar, Scheme.Hom.comp_appTop, ← Category.assoc,
    ← Scheme.ΓSpecIso_inv_naturality, Category.assoc, ← mo376005_scalar]

private noncomputable def mo376005_semilinear {A R : CommRingCat} (r : A ⟶ R)
    {U V : Scheme} (f : U ⟶ Spec A) (g : V ⟶ Spec R) (a : V ⟶ U)
    (h : a ≫ f = g ≫ Spec.map r) :
    letI : Algebra A Γ(U, ⊤) := (mo376005_scalar f).hom.toAlgebra
    letI : Algebra R Γ(V, ⊤) := (mo376005_scalar g).hom.toAlgebra
    Γ(U, ⊤) →ₛₗ[r.hom] Γ(V, ⊤) := by
  letI : Algebra A Γ(U, ⊤) := (mo376005_scalar f).hom.toAlgebra
  letI : Algebra R Γ(V, ⊤) := (mo376005_scalar g).hom.toAlgebra
  refine ⟨⟨a.appTop, map_add _⟩, ?_⟩
  intro t x
  have ht := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (mo376005_scalar_change r f g a h)) t
  change a.appTop (mo376005_scalar f t * x) =
    mo376005_scalar g (r t) * a.appTop x
  rw [map_mul]
  exact congrArg (fun z => z * a.appTop x) ht

private noncomputable def mo376005_linear {A : CommRingCat} {U V : Scheme}
    (f : U ⟶ Spec A) (g : V ⟶ Spec A) (a : V ⟶ U) (h : a ≫ f = g) :
    letI : Algebra A Γ(U, ⊤) := (mo376005_scalar f).hom.toAlgebra
    letI : Algebra A Γ(V, ⊤) := (mo376005_scalar g).hom.toAlgebra
    Γ(U, ⊤) →ₗ[A] Γ(V, ⊤) :=
  mo376005_semilinear (𝟙 A) f g a (by simpa using h)

private theorem mo376005_flat_scalar {A : CommRingCat} {U : Scheme} [IsAffine U]
    (f : U ⟶ Spec A) [Flat f] :
    letI : Algebra A Γ(U, ⊤) := (mo376005_scalar f).hom.toAlgebra
    Module.Flat A Γ(U, ⊤) := by
  letI : Algebra A Γ(U, ⊤) := (mo376005_scalar f).hom.toAlgebra
  apply RingHom.flat_algebraMap_iff.mp
  exact RingHom.Flat.comp (RingHom.Flat.of_bijective
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A).inv)) f.flat_appTop

private theorem mo376005_finite_type_scalar {A : CommRingCat} {U : Scheme} [IsAffine U]
    (f : U ⟶ Spec A) [LocallyOfFiniteType f] :
    letI : Algebra A Γ(U, ⊤) := (mo376005_scalar f).hom.toAlgebra
    Algebra.FiniteType A Γ(U, ⊤) := by
  letI : Algebra A Γ(U, ⊤) := (mo376005_scalar f).hom.toAlgebra
  apply RingHom.finiteType_algebraMap.mp
  have hh : f.appTop.hom.FiniteType := by
    exact HasRingHomProperty.appTop @LocallyOfFiniteType f inferInstance
  exact hh.comp (RingHom.FiniteType.of_surjective _
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A).inv).2)

private theorem mo376005_kernel_local {A : Type*} [CommRing A] [IsLocalRing A]
    {X U : Scheme} [IsAffine U] (f : X ⟶ Spec (CommRingCat.of A))
    [IsProper f] [Flat f] [GeometricallyConnected f] [GeometricallyReduced f]
    (j : Spec (CommRingCat.of A) ⟶ X) (hj : j ≫ f = 𝟙 _)
    (u : U ⟶ X) [IsAffineHom u] [Flat u] [LocallyOfFiniteType u] [Surjective u]
    (s : Γ(X, ⊤)) (hs : j.appTop s = 0)
    (ht : letI : Algebra A Γ(U, ⊤) := (mo376005_scalar (u ≫ f)).hom.toAlgebra
      ∀ a ∈ IsLocalRing.maximalIdeal A, ∃ n : ℕ, a ^ n • u.appTop s = 0) :
    u.appTop s = 0 := by
  classical
  let k := IsLocalRing.ResidueField A
  let r := CommRingCat.ofHom (IsLocalRing.residue A)
  let c := Spec.map r
  let X' := pullback f c
  let x : X' ⟶ X := pullback.fst f c
  let f' : X' ⟶ Spec (CommRingCat.of k) := pullback.snd f c
  let j' : Spec (CommRingCat.of k) ⟶ X' :=
    pullback.lift (c ≫ j) (𝟙 _) (by simp [Category.assoc, hj])
  have hj' : j' ≫ f' = 𝟙 _ := pullback.lift_snd _ _ _
  have hxj : j' ≫ x = c ≫ j := pullback.lift_fst _ _ _
  let U' := pullback u x
  let v : U' ⟶ U := pullback.fst u x
  let u' : U' ⟶ X' := pullback.snd u x
  have hu' : v ≫ u = u' ≫ x := pullback.condition
  have huPB : IsPullback v (u' ≫ f') (u ≫ f) c :=
    (IsPullback.of_hasPullback u x).paste_vert (IsPullback.of_hasPullback f c)
  let V := pullback u u
  let a : V ⟶ U := pullback.fst u u
  let b : V ⟶ U := pullback.snd u u
  let g : U ⟶ Spec (CommRingCat.of A) := u ≫ f
  let ga := a ≫ g
  have hab : a ≫ u = b ≫ u := pullback.condition
  have gb : b ≫ g = ga := by
    change b ≫ u ≫ f = a ≫ u ≫ f
    rw [← Category.assoc, ← Category.assoc, hab]
  let W := pullback u j
  let w : W ⟶ U := pullback.fst u j
  let t : W ⟶ Spec (CommRingCat.of A) := pullback.snd u j
  have hwj : w ≫ u = t ≫ j := pullback.condition
  have hw : w ≫ g = t := by
    change w ≫ u ≫ f = t
    rw [← Category.assoc, hwj, Category.assoc, hj, Category.comp_id]
  have hV : IsAffine V := isAffine_of_isAffineHom b
  have hW : IsAffine W := isAffine_of_isAffineHom t
  let V' := pullback u' u'
  let a' : V' ⟶ U' := pullback.fst u' u'
  let b' : V' ⟶ U' := pullback.snd u' u'
  let g' := u' ≫ f'
  let ga' := a' ≫ g'
  have hab' : a' ≫ u' = b' ≫ u' := pullback.condition
  have gb' : b' ≫ g' = ga' := by
    change b' ≫ u' ≫ f' = a' ≫ u' ≫ f'
    rw [← Category.assoc, ← Category.assoc, hab']
  let W' := pullback u' j'
  let w' : W' ⟶ U' := pullback.fst u' j'
  let t' : W' ⟶ Spec (CommRingCat.of k) := pullback.snd u' j'
  have hwj' : w' ≫ u' = t' ≫ j' := pullback.condition
  have hw' : w' ≫ g' = t' := by
    change w' ≫ u' ≫ f' = t'
    rw [← Category.assoc, hwj', Category.assoc, hj', Category.comp_id]
  let α : V' ⟶ V := pullback.lift (f := u) (g := u) (a' ≫ v) (b' ≫ v) (by
    calc
      (a' ≫ v) ≫ u = (a' ≫ u') ≫ x := by rw [Category.assoc, hu', ← Category.assoc]
      _ = (b' ≫ u') ≫ x := by rw [hab']
      _ = (b' ≫ v) ≫ u := by
        symm
        rw [Category.assoc, hu', ← Category.assoc])
  let β : W' ⟶ W := pullback.lift (f := u) (g := j) (w' ≫ v) (t' ≫ c) (by
    calc
      (w' ≫ v) ≫ u = (w' ≫ u') ≫ x := by rw [Category.assoc, hu', ← Category.assoc]
      _ = (t' ≫ j') ≫ x := by rw [hwj']
      _ = (t' ≫ c) ≫ j := by rw [Category.assoc, hxj, ← Category.assoc])
  have ha : α ≫ a = a' ≫ v := pullback.lift_fst _ _ _
  have hb : α ≫ b = b' ≫ v := pullback.lift_snd _ _ _
  have hβ : β ≫ w = w' ≫ v := pullback.lift_fst _ _ _
  have hβt : β ≫ t = t' ≫ c := pullback.lift_snd _ _ _
  have hv : v ≫ g = g' ≫ c := huPB.w
  have hα : α ≫ ga = ga' ≫ c := by
    change α ≫ a ≫ g = (a' ≫ g') ≫ c
    rw [← Category.assoc, ha, Category.assoc, hv, ← Category.assoc]
  letI : Algebra A Γ(U, ⊤) := (mo376005_scalar g).hom.toAlgebra
  letI : Algebra A Γ(V, ⊤) := (mo376005_scalar ga).hom.toAlgebra
  letI : Algebra A Γ(W, ⊤) := (mo376005_scalar t).hom.toAlgebra
  letI : Algebra k Γ(U', ⊤) := (mo376005_scalar g').hom.toAlgebra
  letI : Algebra k Γ(V', ⊤) := (mo376005_scalar ga').hom.toAlgebra
  letI : Algebra k Γ(W', ⊤) := (mo376005_scalar t').hom.toAlgebra
  have hBU : Module.Flat A Γ(U, ⊤) := mo376005_flat_scalar g
  have hBV : Module.Flat A Γ(V, ⊤) := mo376005_flat_scalar ga
  have hBW : Module.Flat A Γ(W, ⊤) := mo376005_flat_scalar t
  have hfin : Algebra.FiniteType A Γ(U, ⊤) := mo376005_finite_type_scalar g
  let d : Γ(U, ⊤) →ₗ[A] (Γ(V, ⊤) × Γ(W, ⊤)) :=
    (mo376005_linear g ga a rfl - mo376005_linear g ga b gb).prod (mo376005_linear g t w hw)
  let d' : Γ(U', ⊤) →ₗ[k] (Γ(V', ⊤) × Γ(W', ⊤)) :=
    (mo376005_linear g' ga' a' rfl - mo376005_linear g' ga' b' gb').prod
      (mo376005_linear g' t' w' hw')
  let qV := mo376005_semilinear r ga ga' α hα
  let qW := mo376005_semilinear r t t' β hβt
  let q : (Γ(V, ⊤) × Γ(W, ⊤)) →ₛₗ[IsLocalRing.residue A] (Γ(V', ⊤) × Γ(W', ⊤)) :=
    { toFun := fun z => (qV z.1, qW z.2)
      map_add' := fun x y => Prod.ext (map_add qV _ _) (map_add qW _ _)
      map_smul' := fun t x => Prod.ext (map_smulₛₗ qV t _) (map_smulₛₗ qW t _) }
  have heq (z : Γ(U, ⊤)) : q (d z) = d' (v.appTop z) := by
    apply Prod.ext
    · change α.appTop (a.appTop z - b.appTop z) = a'.appTop (v.appTop z) - b'.appTop (v.appTop z)
      rw [map_sub, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
        ← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, ha, hb,
        Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, CommRingCat.comp_apply]
    · change β.appTop (w.appTop z) = w'.appTop (v.appTop z)
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hβ,
        Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  have hd' : Function.Injective d' := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    have hz₁ : a'.appTop z = b'.appTop z := sub_eq_zero.mp (congrArg Prod.fst hz)
    have hz₂ : w'.appTop z = 0 := congrArg Prod.snd hz
    haveI : EffectiveEpi u' := inferInstance
    obtain ⟨m, hm⟩ := mo376005_desc_element u' z hz₁
    have hh : t'.appTop (j'.appTop m) = 0 := by
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ← hwj',
        Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hm, hz₂]
    haveI : EffectiveEpi t' := inferInstance
    have hzero : j'.appTop m = 0 :=
      mo376005_appTop_injective_of_epi t' (hh.trans (map_zero t'.appTop.hom).symm)
    haveI : IsIso f'.appTop := mo376005_field_appTop_iso f'
    have hret := mo376005_appTop_section_comp_eq_id f' j' hj'
    have hm' : m = 0 := by
      have hh := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hret) m
      change f'.appTop (j'.appTop m) = m at hh
      rw [hzero, map_zero] at hh
      exact hh.symm
    rw [← hm, hm', map_zero]
  have hdz : d (u.appTop s) = 0 := by
    apply Prod.ext
    · change a.appTop (u.appTop s) - b.appTop (u.appTop s) = 0
      rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
        ← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, hab, sub_self]
    · change w.appTop (u.appTop s) = 0
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hwj,
        Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hs, map_zero]
  have hq := congrArg CommRingCat.Hom.hom (mo376005_scalar_change r g g' v hv)
  have hker := mo376005_residue_ker g v g' huPB
  obtain ⟨ι, e, K, hK, hKm, he, hspan⟩ :=
    mo376005_spanning_lifts v.appTop.hom hq hker
  have hi : LinearIndependent k (q ∘ d ∘ e) := by
    rw [show q ∘ d ∘ e = d' ∘ (v.appTop.hom ∘ e) from funext (fun z => heq (e z))]
    exact he.map' d' (LinearMap.ker_eq_bot.mpr hd')
  have hprod : Module.Flat A (Γ(V, ⊤) × Γ(W, ⊤)) := mo376005_flat_prod
  have hi' : LinearIndependent A (d ∘ e) := mo376005_lift_independent q _ hi
  have hs' := mo376005_mem_span_of_torsion (u.appTop s) ht _ K hK hKm hspan
  rw [← Finsupp.range_linearCombination] at hs'
  obtain ⟨l, hl⟩ := hs'
  have hzero : Finsupp.linearCombination A (d ∘ e) l = 0 := by
    rw [← hl, Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at hdz
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum, Function.comp_apply, map_smul] using hdz
  have := linearIndependent_iff.mp hi' l hzero
  rw [this, map_zero] at hl
  exact hl.symm


open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct

private theorem mo376005_kernel_affine {A : Type u} [CommRing A] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of A))
    [IsProper f] [Flat f] [GeometricallyConnected f] [GeometricallyReduced f]
    (j : Spec (CommRingCat.of A) ⟶ X) (hj : j ≫ f = 𝟙 _)
    (s : Γ(X, ⊤)) (hs : j.appTop s = 0) : s = 0 := by
  classical
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨U, u, hU, hfu, htu, hsu⟩ := mo376005_exists_affine_cover_map (X := X)
  have hAu : IsAffineHom (u ≫ f) := inferInstance
  have hAu' : IsAffineHom u := IsAffineHom.of_comp u f
  haveI : EffectiveEpi u := inferInstance
  apply mo376005_appTop_injective_of_epi u
  rw [map_zero]
  let g := u ≫ f
  let B := Γ(U, ⊤)
  letI : Algebra A B := (mo376005_scalar g).hom.toAlgebra
  let z : B := u.appTop s
  change z = 0
  by_contra hn
  let I : Ideal A := (LinearMap.toSpanSingleton A B z).ker
  have hI : I ≠ ⊤ := by
    intro he
    have hu : (1 : A) ∈ I := he.symm ▸ Submodule.mem_top
    have hh : (1 : A) • z = 0 := hu
    exact hn (by simpa using hh)
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hI
  haveI : m.IsPrime := hm.isPrime
  obtain ⟨p, hp, _⟩ := Ideal.exists_minimalPrimes_le hIm
  haveI : p.IsPrime := hp.1.1
  let R := Localization.AtPrime p
  let r : CommRingCat.of A ⟶ CommRingCat.of R := CommRingCat.ofHom (algebraMap A R)
  let c := Spec.map r
  let Y := pullback f c
  let x : Y ⟶ X := pullback.fst f c
  let f' : Y ⟶ Spec (CommRingCat.of R) := pullback.snd f c
  let j' : Spec (CommRingCat.of R) ⟶ Y :=
    pullback.lift (c ≫ j) (𝟙 _) (by simp [Category.assoc, hj])
  have hj' : j' ≫ f' = 𝟙 _ := pullback.lift_snd _ _ _
  have hxj : j' ≫ x = c ≫ j := pullback.lift_fst _ _ _
  let U' := pullback u x
  let a : U' ⟶ U := pullback.fst u x
  let u' : U' ⟶ Y := pullback.snd u x
  have hUa : a ≫ u = u' ≫ x := pullback.condition
  have huPB : IsPullback a (u' ≫ f') (u ≫ f) c :=
    (IsPullback.of_hasPullback u x).paste_vert (IsPullback.of_hasPullback f c)
  have hAf' : IsAffineHom (u' ≫ f') :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom) huPB hAu
  have hAu'': IsAffineHom u' :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasPullback u x) hAu'
  have hU' : IsAffine U' := isAffine_of_isAffineHom (u' ≫ f')
  let s' := x.appTop s
  have hsj' : j'.appTop s' = 0 := by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hxj,
      Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hs, map_zero]
  have hsz : u'.appTop s' = a.appTop z := by
    change u'.appTop (x.appTop s) = a.appTop (u.appTop s)
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
      ← Scheme.Hom.comp_appTop, hUa]
  have hrp : IsLocalRing.maximalIdeal R ≤ (Ideal.map (algebraMap A R) I).radical := by
    rw [Ideal.radical_eq_sInf]
    apply le_sInf
    intro q hq
    haveI : q.IsPrime := hq.2
    let q₀ := Ideal.comap (algebraMap A R) q
    have hlo : I ≤ q₀ := Ideal.map_le_iff_le_comap.mp hq.1
    have hup : q₀ ≤ p := by
      rw [← IsLocalization.AtPrime.comap_maximalIdeal R p]
      exact Ideal.comap_mono (IsLocalRing.le_maximalIdeal hq.2.ne_top)
    have hqp : p ≤ q₀ := hp.2 ⟨Ideal.IsPrime.comap (algebraMap A R), hlo⟩ hup
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p R]
    exact Ideal.map_le_iff_le_comap.mpr hqp
  let g' := u' ≫ f'
  letI : Algebra R Γ(U', ⊤) := (mo376005_scalar g').hom.toAlgebra
  let l := mo376005_semilinear r g g' a huPB.w
  have hl (t : A) (ht : t ∈ I) : (algebraMap A R t) • a.appTop z = 0 := by
    change r.hom t • l z = 0
    rw [← map_smulₛₗ]
    exact map_zero l ▸ congrArg l (show t • z = 0 from ht)
  have htor : ∀ t ∈ IsLocalRing.maximalIdeal R, ∃ n : ℕ, t ^ n • u'.appTop s' = 0 := by
    intro t ht
    obtain ⟨n, hn'⟩ := hrp ht
    refine ⟨n, ?_⟩
    rw [hsz]
    have hle : Ideal.map (algebraMap A R) I ≤ (LinearMap.toSpanSingleton R Γ(U', ⊤) (a.appTop z)).ker :=
      Ideal.map_le_iff_le_comap.mpr (fun x hx => hl x hx)
    exact hle hn'
  have hh := mo376005_kernel_local f' j' hj' u' s' hsj' htor
  rw [hsz] at hh
  obtain ⟨e, _, he⟩ := mo376005_affine_base_change.{u} (A := CommRingCat.of A) (R := CommRingCat.of R) g a g' huPB
  have he' := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) z
  change e (a.appTop z) = (1 : R) ⊗ₜ[A] z at he'
  rw [hh, map_zero] at he'
  let L : B →ₗ[A] (R ⊗[A] B) := (TensorProduct.mk A R B) 1
  haveI : IsLocalizedModule p.primeCompl L := IsLocalization.tensorProduct_isLocalizedModule _ R
  obtain ⟨t, ht⟩ := (IsLocalizedModule.eq_zero_iff p.primeCompl L).1 he'.symm
  exact t.property (hp.1.2 ht)

private theorem mo376005_kernel {X S : Scheme} (f : X ⟶ S)
    [IsProper f] [Flat f] [GeometricallyConnected f] [GeometricallyReduced f]
    (j : S ⟶ X) (hj : j ≫ f = 𝟙 S)
    (s : Γ(X, ⊤)) (hs : j.appTop s = 0) : s = 0 := by
  let C := S.affineCover
  let V : X.OpenCover := Precoverage.ZeroHypercover.pullback₁ f C
  apply mo376005_eq_of_family V.X V.f V.hom_ext
  intro i
  rw [map_zero]
  let c := C.f i
  let a := pullback.fst f c
  let b := pullback.snd f c
  let j' := pullback.lift (f := f) (g := c) (c ≫ j) (𝟙 _) (by simp [Category.assoc, hj])
  have ha : j' ≫ a = c ≫ j := pullback.lift_fst _ _ _
  have hb : j' ≫ b = 𝟙 _ := pullback.lift_snd _ _ _
  have hp' : IsProper b := show IsProper (pullback.snd f c) by infer_instance
  have hf' : Flat b := show Flat (pullback.snd f c) by infer_instance
  have hc' : GeometricallyConnected b :=
    show GeometricallyConnected (pullback.snd f c) by infer_instance
  have hr' : GeometricallyReduced b :=
    show GeometricallyReduced (pullback.snd f c) by infer_instance
  change a.appTop s = 0
  have hh : j'.appTop (a.appTop s) = 0 := by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ha,
      Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hs, map_zero]
  exact @mo376005_kernel_affine _ _ _ b hp' hf' hc' hr' j' hb (a.appTop s) hh

theorem OMA.solution : type_of% @OMA.S_mo_376005.main := by
  intro X S f hp hf hc hr
  rw [NatTrans.isIso_iff_isIso_app]
  intro U
  change IsIso (f.app U.unop)
  apply mo376005_app_iso_of_restrict_appTop_iso
  let g := f ∣_ U.unop
  change IsIso g.appTop
  have : EffectiveEpi g := inferInstance
  apply mo376005_appTop_iso_of_projection_eq
  have : IsIso (pullback.snd g g).appTop :=
    mo376005_appTop_iso_of_section_kernel_eq_zero (pullback.snd g g)
      (pullback.diagonal g) (pullback.diagonal_snd g)
      (mo376005_kernel (pullback.snd g g) (pullback.diagonal g) (pullback.diagonal_snd g))
  exact mo376005_projection_eq_of_snd_iso g
