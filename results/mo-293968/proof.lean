import OMAStatements.S_mo_293968
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory
open OMA.S_mo_293968
universe u

noncomputable def supportPointFunctions (X : Scheme.{u}) : X.Etaleᵒᵖ ⥤ IntModules.{u} where
  obj T := ModuleCat.of _ ((unop T).left → ULift.{u} ℤ)
  map f := ModuleCat.ofHom (LinearMap.funLeft _ _ f.unop.left)
  map_id := by intro T; ext x t; rfl
  map_comp := by intro T V W f g; ext x t; rfl

lemma supportPullbackPoint {T V W : Scheme.{u}} (f : T ⟶ W) (g : V ⟶ W)
    (t : T) (v : V) (h : f t = g v) :
    ∃ p : (pullback f g : Scheme), pullback.fst f g p = t ∧ pullback.snd f g p = v := by
  let a : PUnit.{u+1} ⟶ Scheme.forget.obj T := TypeCat.ofHom (fun _ => t)
  let b : PUnit.{u+1} ⟶ Scheme.forget.obj V := TypeCat.ofHom (fun _ => v)
  have ab : a ≫ Scheme.forget.map f = b ≫ Scheme.forget.map g := by
    ext x
    exact h
  let q := pullback.lift a b ab PUnit.unit
  obtain ⟨p, hp⟩ := Scheme.pullbackComparison_forget_surjective f g q
  refine ⟨p, ?_, ?_⟩
  · have hh := ConcreteCategory.congr_hom (pullbackComparison_comp_fst Scheme.forget f g) p
    change pullback.fst (Scheme.forget.map f) (Scheme.forget.map g)
      ((pullbackComparison Scheme.forget f g) p) = pullback.fst f g p at hh
    rw [hp] at hh
    exact hh.symm.trans (ConcreteCategory.congr_hom (pullback.lift_fst a b ab) PUnit.unit)
  · have hh := ConcreteCategory.congr_hom (pullbackComparison_comp_snd Scheme.forget f g) p
    change pullback.snd (Scheme.forget.map f) (Scheme.forget.map g)
      ((pullbackComparison Scheme.forget f g) p) = pullback.snd f g p at hh
    rw [hp] at hh
    exact hh.symm.trans (ConcreteCategory.congr_hom (pullback.lift_snd a b ab) PUnit.unit)

lemma supportCoverPoint {X : Scheme.{u}} {W : X.Etale}
    (S : Sieve W) (hS : S ∈ X.smallEtaleTopology W) (w : W.left) :
    ∃ (T : X.Etale) (f : T ⟶ W), S f ∧ ∃ t : T.left, f.left t = w := by
  let I := Σ T : X.Etale, { f : T ⟶ W // S f }
  let Y : I → X.Etale := fun a => a.1
  let f : (a : I) → Y a ⟶ W := fun a => a.2.1
  have hs : Sieve.ofArrows Y f = S := by
    apply le_antisymm
    · intro T g hg
      obtain ⟨V, k, l, ⟨a⟩, rfl⟩ := hg
      exact S.downward_closed a.2.2 k
    · intro T g hg
      exact ⟨T, 𝟙 T, g, Presieve.ofArrows.mk (⟨T, g, hg⟩ : I), Category.id_comp g⟩
  have hw : w ∈ ⋃ a, Set.range ((f a).left) := by
    have he := (Scheme.ofArrows_mem_smallEtaleTopology_iff f).mp (hs.symm ▸ hS)
    rw [he]
    exact Set.mem_univ _
  obtain ⟨a, t, ht⟩ := Set.mem_iUnion.mp hw
  exact ⟨a.1, a.2.1, a.2.2, t, ht⟩

lemma supportPointFunctions_isSheaf (X : Scheme.{u}) :
    Presheaf.IsSheaf X.smallEtaleTopology (supportPointFunctions X) := by
  classical
  intro E W S hS x hx
  choose T f hf t ht using (fun w : W.left => supportCoverPoint S hS w)
  let sec {V : X.Etale} (g : V ⟶ W) (hg : S g) :
      E ⟶ (supportPointFunctions X).obj (op V) := x g hg
  let L : (E : Type u) →ₗ[ULift.{u} ℤ] (W.left → ULift.{u} ℤ) :=
    { toFun := fun e w => sec (f w) (hf w) e (t w)
      map_add' := by
        intro a b
        funext w
        exact congrArg (fun k : (T w).left → ULift.{u} ℤ => k (t w))
          ((sec (f w) (hf w)).hom.map_add a b)
      map_smul' := by
        intro r a
        funext w
        exact congrArg (fun k : (T w).left → ULift.{u} ℤ => k (t w))
          ((sec (f w) (hf w)).hom.map_smul r a) }
  let glue : E ⟶ (supportPointFunctions X).obj (op W) := ModuleCat.ofHom L
  -- Compatibility on a scheme pullback makes the chosen lift irrelevant.
  have hagree {V : X.Etale} (g : V ⟶ W) (hg : S g) (v : V.left) (e : E) :
      glue e (g.left v) = sec g hg e v := by
    let w := g.left v
    obtain ⟨p, hp₁, hp₂⟩ := supportPullbackPoint (f w).left g.left (t w) v (ht w)
    have : Etale W.hom := W.prop
    have : Etale (T w).hom := (T w).prop
    have hw : g.left ≫ W.hom = V.hom := MorphismProperty.Over.w g
    have hw' : (f w).left ≫ W.hom = (T w).hom := MorphismProperty.Over.w (f w)
    have : Etale (g.left ≫ W.hom) := hw.symm ▸ V.prop
    have : Etale g.left := Etale.of_comp g.left W.hom
    let a := pullback.fst (f w).left g.left
    let b := pullback.snd (f w).left g.left
    have hab : a ≫ (f w).left = b ≫ g.left := pullback.condition
    let H : X.Etale := MorphismProperty.Over.mk ⊤ (a ≫ (T w).hom) inferInstance
    let k : H ⟶ T w := MorphismProperty.Over.homMk a (by rfl)
    let l : H ⟶ V := MorphismProperty.Over.homMk b (by
      change b ≫ V.hom = a ≫ (T w).hom
      rw [← hw, ← hw', ← Category.assoc, ← Category.assoc, hab])
    have heq : k ≫ f w = l ≫ g := by
      exact MorphismProperty.Comma.Hom.ext hab (Subsingleton.elim _ _)
    have hh := hx k l (hf w) hg heq
    have he := congrArg (fun m : E ⟶ (supportPointFunctions X).obj (op H) => m e p) hh
    change sec (f w) (hf w) e (pullback.fst (f w).left g.left p) =
      sec g hg e (pullback.snd (f w).left g.left p) at he
    rw [hp₁, hp₂] at he
    exact he
  refine ⟨glue, ?_, ?_⟩
  · intro V g hg
    change glue ≫ (supportPointFunctions X).map g.op = sec g hg
    apply ModuleCat.homEquiv.injective
    apply LinearMap.ext
    intro e
    funext v
    exact hagree g hg v e
  · intro m hm
    let m' : E ⟶ (supportPointFunctions X).obj (op W) := m
    apply (ModuleCat.homEquiv (M := E) (N := (supportPointFunctions X).obj (op W))).injective
    apply LinearMap.ext
    intro e
    funext w
    have he := congrArg
      (fun a : E ⟶ (supportPointFunctions X).obj (op (T w)) => a e (t w))
      (hm (f w) (hf w))
    change m' e ((f w).left (t w)) = sec (f w) (hf w) e (t w) at he
    rw [ht] at he
    exact he

noncomputable def supportPointSheaf (X : Scheme.{u}) :
    Sheaf X.smallEtaleTopology IntModules.{u} :=
  ⟨supportPointFunctions X, supportPointFunctions_isSheaf X⟩

abbrev supportRing := PowerSeries (PowerSeries (ULift.{u} ℚ))

lemma support_ring_dim (K : Type u) [Field K] :
    (2 : WithBot ℕ∞) ≤ ringKrullDim (PowerSeries (PowerSeries K)) := by
  let R := PowerSeries (PowerSeries K)
  let f := PowerSeries.constantCoeff (R := PowerSeries K)
  let m : PrimeSpectrum R := IsLocalRing.closedPoint R
  -- The kernel of the outer constant coefficient map is the middle prime.
  let p : PrimeSpectrum R := ⟨RingHom.ker f, RingHom.ker_isPrime f⟩
  have hp : (⊥ : PrimeSpectrum R) < p := by
    refine bot_lt_iff_ne_bot.mpr ?_
    intro h
    have hm : (PowerSeries.X : R) ∈ p.asIdeal := PowerSeries.constantCoeff_X
    rw [h, PrimeSpectrum.asIdeal_bot] at hm
    exact PowerSeries.X_ne_zero (Ideal.mem_bot.mp hm)
  have hpm : p < m := by
    refine lt_of_le_of_ne (IsLocalRing.le_maximalIdeal p.isPrime.ne_top) ?_
    intro h
    have hm : PowerSeries.C (PowerSeries.X : PowerSeries K) ∈ m.asIdeal := by
      change ¬ IsUnit (PowerSeries.C (PowerSeries.X : PowerSeries K))
      intro hu
      have hz := (hu.map f).map (PowerSeries.constantCoeff (R := K))
      change IsUnit (PowerSeries.constantCoeff (PowerSeries.constantCoeff (PowerSeries.C PowerSeries.X))) at hz
      rw [PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X] at hz
      exact not_isUnit_zero hz
    rw [← h] at hm
    change f (PowerSeries.C PowerSeries.X) = 0 at hm
    exact PowerSeries.X_ne_zero ((PowerSeries.constantCoeff_C _).symm.trans hm)
  change ((2 : ℕ) : WithBot ℕ∞) ≤ Order.krullDim (PrimeSpectrum R)
  apply Order.le_krullDim_iff.mpr
  let s : LTSeries (PrimeSpectrum R) := RelSeries.singleton _ ⊥
  let t := s.snoc p (by simpa [s] using hp)
  refine ⟨t.snoc m ?_, rfl⟩
  simpa [t, RelSeries.last_snoc] using hpm

noncomputable abbrev supportX := Spec (CommRingCat.of supportRing.{u})
noncomputable abbrev supportZ := Spec (CommRingCat.of (IsLocalRing.ResidueField supportRing.{u}))
noncomputable abbrev supportI : supportZ.{u} ⟶ supportX.{u} :=
  Spec.map (CommRingCat.ofHom (IsLocalRing.residue supportRing.{u}))

noncomputable instance : IsClosedImmersion supportI.{u} := by
  exact IsClosedImmersion.spec_of_quotient_mk (R := CommRingCat.of supportRing.{u})
    (IsLocalRing.maximalIdeal supportRing.{u})

lemma support_closed (z : supportZ.{u}) :
    supportI z = IsLocalRing.closedPoint supportRing.{u} := by
  change PrimeSpectrum.comap (IsLocalRing.residue supportRing.{u}) z = _
  apply PrimeSpectrum.ext
  apply le_antisymm
  · exact IsLocalRing.le_maximalIdeal (PrimeSpectrum.comap _ z).isPrime.ne_top
  · intro x hx
    change x ∈ Ideal.comap (IsLocalRing.residue supportRing.{u}) z.asIdeal
    change x ∈ IsLocalRing.maximalIdeal supportRing.{u} at hx
    rw [← IsLocalRing.ker_residue] at hx
    change IsLocalRing.residue supportRing.{u} x = 0 at hx
    simp [Ideal.mem_comap, hx]

def supportRingEquiv {R S : CommRingCat.{u}} (e : R ≅ S) : R ≃+* S where
  toFun := e.hom.hom
  invFun := e.inv.hom
  left_inv := fun a => ConcreteCategory.congr_hom (C := CommRingCat) e.hom_inv_id a
  right_inv := fun a => ConcreteCategory.congr_hom (C := CommRingCat) e.inv_hom_id a
  map_mul' := e.hom.hom.map_mul
  map_add' := e.hom.hom.map_add

lemma support_stalk_dim (z : supportZ.{u}) :
    (2 : WithBot ℕ∞) ≤ ringKrullDim (supportX.{u}.presheaf.stalk (supportI z)) := by
  rw [support_closed]
  exact (ringKrullDim_eq_of_ringEquiv (supportRingEquiv
    (stalkClosedPointIso (CommRingCat.of supportRing.{u})))).symm ▸ support_ring_dim _

lemma support_generic_not_in_image :
    (⊥ : PrimeSpectrum supportRing.{u}) ∉ Set.range supportI.{u} := by
  rintro ⟨z, hz⟩
  have he : IsLocalRing.closedPoint supportRing.{u} = ⊥ := (support_closed z).symm.trans hz
  have hm : (PowerSeries.X : supportRing.{u}) ∈
      (IsLocalRing.closedPoint supportRing.{u}).asIdeal := by
    change ¬ IsUnit (PowerSeries.X : supportRing.{u})
    intro h
    have hu := h.map (PowerSeries.constantCoeff (R := PowerSeries (ULift.{u} ℚ)))
    rw [PowerSeries.constantCoeff_X] at hu
    exact not_isUnit_zero hu
  rw [he, PrimeSpectrum.asIdeal_bot] at hm
  exact PowerSeries.X_ne_zero (Ideal.mem_bot.mp hm)

lemma supportTensor_nonzero {X Y Z : Scheme.{u}} (j : Y ⟶ X) (i : Z ⟶ X)
    (hdense : Dense (Set.range j)) (z : Z) :
    ¬ IsZero (sheafifiedTensor (etaleDirectImagePresheaf j (supportPointSheaf Y))
      (etaleDirectImagePresheaf i (supportPointSheaf Z))) := by
  let W : X.Etale := MorphismProperty.Over.mk ⊤ (𝟙 X) (inferInstance : Etale (𝟙 X))
  let P := etaleDirectImagePresheaf j (supportPointSheaf Y)
  let Q := etaleDirectImagePresheaf i (supportPointSheaf Z)
  let R := P ⊗ Q
  let C := (presheafToSheaf X.smallEtaleTopology IntModules.{u}).obj R
  let η := toSheafify X.smallEtaleTopology R
  let p : P.obj (op W) := fun _ => 1
  let q : Q.obj (op W) := fun _ => 1
  let s : R.obj (op W) := TensorProduct.tmul _ p q
  intro hzero
  change IsZero C at hzero
  have hid := (IsZero.iff_id_eq_zero C).mp hzero
  have he := congrArg (fun a : C ⟶ C => a.hom.app (op W)) hid
  change 𝟙 (C.obj.obj (op W)) = 0 at he
  have heq : η.app (op W) s = η.app (op W) 0 := by
    rw [map_zero]
    exact ConcreteCategory.congr_hom he _
  -- Vanishing after sheafification gives an étale covering sieve of local vanishings.
  let S := Presheaf.equalizerSieve s 0
  have hS : S ∈ X.smallEtaleTopology W :=
    Presheaf.IsLocallyInjective.equalizerSieve_mem
      (J := X.smallEtaleTopology) (φ := η) s 0 heq
  obtain ⟨T, f, hf, t, ht⟩ := supportCoverPoint S hS (i z)
  have ht' : T.hom t = i z := by
    have hw : f.left ≫ W.hom = T.hom := MorphismProperty.Over.w f
    have hh := congrArg (fun g : T.left ⟶ X => g t) hw
    change f.left t = T.hom t at hh
    exact hh.symm.trans ht
  obtain ⟨ti, _, _⟩ := supportPullbackPoint T.hom i t z ht'
  have : Etale T.hom := T.prop
  have hOpen : IsOpen (Set.range T.hom) := T.hom.isOpenMap.isOpen_range
  have hne : (Set.range T.hom).Nonempty := ⟨T.hom t, t, rfl⟩
  obtain ⟨w, ⟨tu, htu⟩, ⟨y, hy⟩⟩ := hdense.inter_open_nonempty _ hOpen hne
  obtain ⟨tj, _, _⟩ := supportPullbackPoint T.hom j tu y (htu.trans hy.symm)
  change R.map f.op s = R.map f.op 0 at hf
  rw [map_zero] at hf
  change TensorProduct.map (P.map f.op).hom (Q.map f.op).hom (TensorProduct.tmul _ p q) = 0 at hf
  rw [TensorProduct.map_tmul] at hf
  -- Evaluation at one point of each pullback takes the two factors to one.
  let vj : (P.obj (op T) : Type u) →ₗ[ULift.{u} ℤ] ULift.{u} ℤ := LinearMap.proj tj
  let vi : (Q.obj (op T) : Type u) →ₗ[ULift.{u} ℤ] ULift.{u} ℤ := LinearMap.proj ti
  let test := (TensorProduct.lid (ULift.{u} ℤ) (ULift.{u} ℤ)).toLinearMap.comp
      (TensorProduct.map vj vi)
  have htest := congrArg (fun a => test a) hf
  change TensorProduct.lid _ _ (TensorProduct.map vj vi (TensorProduct.tmul _
    ((P.map f.op) p) ((Q.map f.op) q))) = test 0 at htest
  rw [TensorProduct.map_tmul, TensorProduct.lid_tmul, map_zero] at htest
  change (1 : ULift.{u} ℤ) * 1 = 0 at htest
  exact one_ne_zero (by simpa only [one_mul] using htest)

lemma support_dense :
    Dense (Set.range (Scheme.Opens.ι (openComplement supportI.{u}))) := by
  rw [Scheme.Opens.range_ι]
  apply (openComplement supportI.{u}).isOpen.dense
  exact ⟨(⊥ : PrimeSpectrum supportRing.{u}), support_generic_not_in_image⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_293968.main) := by
  intro h
  have hz := h supportX supportZ supportI support_stalk_dim (supportPointSheaf _) (supportPointSheaf _)
  exact supportTensor_nonzero _ _ support_dense
    (IsLocalRing.closedPoint (IsLocalRing.ResidueField supportRing)) hz
