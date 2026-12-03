import OMAStatements.S_mo_377400

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

private abbrev K := ULift.{u} ℚ
private abbrev YR := MvPolynomial (Fin 4) K.{u}
private abbrev XR := Polynomial YR.{u}
private abbrev SR := MvPolynomial (Fin 3) K.{u}
private noncomputable abbrev yvar (i : Fin 4) : YR.{u} := MvPolynomial.X i
private noncomputable abbrev plane : Scheme.{u} := Spec (CommRingCat.of YR.{u})
private noncomputable abbrev total : Scheme.{u} := Spec (CommRingCat.of XR.{u})
private noncomputable abbrev base : Scheme.{u} := Spec (CommRingCat.of SR.{u})


private noncomputable abbrev specHom {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom f)

private theorem specHom_comp {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    (f : A →+* B) (g : B →+* D) : specHom g ≫ specHom f = specHom (g.comp f) :=
  (Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom g)).symm

private theorem specHom_injective {A B : Type u} [CommRing A] [CommRing B] :
    Function.Injective (@specHom A B _ _) := by
  intro a b hab
  exact congrArg (fun h => h.unop.hom) (Scheme.Spec.map_injective hab)

private noncomputable def homOfSpec {A B : Type u} [CommRing A] [CommRing B]
    (f : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A)) : A →+* B :=
  (Scheme.Spec.preimage f).unop.hom

private theorem specHom_homOfSpec {A B : Type u} [CommRing A] [CommRing B]
    (f : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A)) : specHom (homOfSpec f) = f := by
  exact Scheme.Spec.map_preimage f

private noncomputable def actionVars (t : XR.{u}) (i : Fin 4) : XR.{u} :=
  if i = 2 then Polynomial.C (yvar.{u} 2) + t * Polynomial.C (yvar.{u} 0)
  else if i = 3 then Polynomial.C (yvar.{u} 3) + t * Polynomial.C (yvar.{u} 1)
  else Polynomial.C (yvar.{u} i)

private noncomputable def action (t : XR.{u}) : YR.{u} →+* XR.{u} :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C) (actionVars.{u} t)

private noncomputable def pr : total.{u} ⟶ plane.{u} := Spec.map (CommRingCat.ofHom Polynomial.C)
private noncomputable def act : total.{u} ⟶ plane.{u} := Spec.map (CommRingCat.ofHom (action.{u} Polynomial.X))

private noncomputable def paramEval : XR.{u} →+* YR.{u} := Polynomial.evalRingHom 0

private theorem paramEval_action (i : Fin 4) :
    paramEval.{u} (action.{u} Polynomial.X (yvar.{u} i)) = yvar.{u} i := by
  fin_cases i <;> simp [paramEval, action, actionVars]

private theorem paramEval_action_eq : paramEval.{u}.comp (action.{u} Polynomial.X) = RingHom.id YR.{u} := by
  apply MvPolynomial.ringHom_ext
  · simp [paramEval, action]
  · exact paramEval_action

private noncomputable def zeroSection : plane.{u} ⟶ total.{u} := Spec.map (CommRingCat.ofHom paramEval.{u})

private theorem section_pr : zeroSection.{u} ≫ pr.{u} = 𝟙 plane.{u} := by
  rw [zeroSection, pr, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom (paramEval.{u}.comp Polynomial.C)) = _
  have h : paramEval.{u}.comp Polynomial.C = RingHom.id YR.{u} := RingHom.ext (by simp [paramEval])
  rw [h, CommRingCat.ofHom_id, Spec.map_id]

private theorem section_act : zeroSection.{u} ≫ act.{u} = 𝟙 plane.{u} := by
  rw [zeroSection, act, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom (paramEval.{u}.comp (action.{u} Polynomial.X))) = _
  simp only [paramEval_action_eq, CommRingCat.ofHom_id, Spec.map_id]

private noncomputable def invariantVars (i : Fin 3) : YR.{u} :=
  if i = 2 then yvar.{u} 0 * yvar.{u} 3 - yvar.{u} 1 * yvar.{u} 2 else yvar.{u} (Fin.castSucc i)

private noncomputable def invHom : SR.{u} →+* YR.{u} := MvPolynomial.eval₂Hom MvPolynomial.C invariantVars.{u}
private noncomputable def invMap : plane.{u} ⟶ base.{u} := Spec.map (CommRingCat.ofHom invHom.{u})

private theorem invariant_act : pr.{u} ≫ invMap.{u} = act.{u} ≫ invMap.{u} := by
  rw [pr, invMap, act, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  change Polynomial.C.comp invHom.{u} = (action.{u} Polynomial.X).comp invHom.{u}
  apply MvPolynomial.ringHom_ext
  · simp [action, invHom]
  · intro i
    fin_cases i
    · simp [action, actionVars, invHom, invariantVars]
    · simp [action, actionVars, invHom, invariantVars]
    · have hh (j : Fin 4) : action.{u} Polynomial.X (yvar.{u} j) = actionVars.{u} Polynomial.X j := by
        simp [action]
      have hv : invHom.{u} (MvPolynomial.X 2) = yvar.{u} 0 * yvar.{u} 3 - yvar.{u} 1 * yvar.{u} 2 := by
        simp [invHom, invariantVars]
      change Polynomial.C (invHom.{u} (MvPolynomial.X 2)) =
        action.{u} Polynomial.X (invHom.{u} (MvPolynomial.X 2))
      simp only [hv, map_sub, map_mul, hh]
      simp [actionVars]
      ring


private noncomputable def shiftEnd (t : XR.{u}) : XR.{u} →+* XR.{u} := Polynomial.eval₂RingHom (action.{u} t) Polynomial.X

private theorem shiftEnd_comp (t t' : XR.{u}) (h : shiftEnd.{u} t t' = t')
    (ht : t + t' = 0) : (shiftEnd.{u} t).comp (shiftEnd.{u} t') = RingHom.id XR.{u} := by
  apply Polynomial.ringHom_ext
  · have H : ((shiftEnd.{u} t).comp (shiftEnd.{u} t')).comp Polynomial.C = Polynomial.C := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [shiftEnd, action]
      · intro i
        have hs (j : Fin 4) : shiftEnd.{u} t (Polynomial.C (yvar.{u} j)) = actionVars.{u} t j := by
          simp [shiftEnd, action]
        have hs' (j : Fin 4) : shiftEnd.{u} t' (Polynomial.C (yvar.{u} j)) = actionVars.{u} t' j := by
          simp [shiftEnd, action]
        change shiftEnd.{u} t (shiftEnd.{u} t' (Polynomial.C (yvar.{u} i))) = _
        rw [hs']
        fin_cases i <;> simp [actionVars, hs, h]
        all_goals rw [add_assoc, ← add_mul, ht, zero_mul, add_zero]
    exact RingHom.congr_fun H
  · simp [shiftEnd]

private theorem pushout_legs_eq [HasPushout pr.{u} act.{u}] : pushout.inl pr.{u} act.{u} = pushout.inr pr.{u} act.{u} := by
  have h := congrArg (fun m => zeroSection.{u} ≫ m) (pushout.condition (f := pr.{u}) (g := act.{u}))
  simpa only [← Category.assoc, section_pr, section_act, Category.id_comp] using h

private theorem pr_surjective : Surjective pr.{u} := by
  constructor
  intro p
  exact ⟨zeroSection.{u} p, by
    change (zeroSection.{u} ≫ pr.{u}) p = p
    rw [section_pr]
    rfl⟩

private theorem act_surjective : Surjective act.{u} := by
  constructor
  intro p
  exact ⟨zeroSection.{u} p, by
    change (zeroSection.{u} ≫ act.{u}) p = p
    rw [section_act]
    rfl⟩

section
variable {R : Type*} [CommRing R] [IsDomain R]

private noncomputable def toFrac (c : R) (hc : c ≠ 0) : Localization.Away c →+* FractionRing R :=
  IsLocalization.Away.lift c (g := algebraMap R (FractionRing R))
    (isUnit_iff_ne_zero.mpr (fun h => hc ((IsFractionRing.injective R (FractionRing R)) (h.trans (map_zero _).symm))))

private theorem toFrac_algebra (c : R) (hc : c ≠ 0) (r : R) :
    toFrac c hc (algebraMap _ _ r) = algebraMap R (FractionRing R) r :=
  IsLocalization.Away.lift_eq _ _ _

private theorem toFrac_mul_pow (c : R) (hc : c ≠ 0) (r : Localization.Away c) :
    ∃ a : R, ∃ n : ℕ, toFrac c hc r * algebraMap R (FractionRing R) c ^ n =
      algebraMap R (FractionRing R) a := by
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers c) r
  obtain ⟨n, hn⟩ := b.property
  refine ⟨a, n, ?_⟩
  have he := congrArg (toFrac c hc) (IsLocalization.mk'_spec (Localization.Away c) a b)
  simpa only [map_mul, toFrac_algebra, ← map_pow, hn] using he

private theorem toFrac_injective (c : R) (hc : c ≠ 0) : Function.Injective (toFrac c hc) := by
  apply (injective_iff_map_eq_zero _).2
  intro r hr
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers c) r
  have h := congrArg (toFrac c hc) (IsLocalization.mk'_spec (Localization.Away c) a b)
  rw [map_mul, hr, zero_mul, toFrac_algebra, ← map_zero (algebraMap R (FractionRing R))] at h
  have he := IsFractionRing.injective R (FractionRing R) h
  subst a
  simp

variable [UniqueFactorizationMonoid R]

private theorem fraction_den_dvd (c : R) (hc : c ≠ 0) (r : Localization.Away c) :
    ∃ n : ℕ, (IsFractionRing.den R (toFrac c hc r) : R) ∣ c ^ n := by
  obtain ⟨a, n, ha⟩ := toFrac_mul_pow c hc r
  let e := toFrac c hc r
  let d : R := IsFractionRing.den R e
  let b := IsFractionRing.num R e
  have he : e * algebraMap R (FractionRing R) d = algebraMap R (FractionRing R) b := by
    rw [← IsFractionRing.mk'_num_den R e]
    exact IsLocalization.mk'_spec (FractionRing R) b (IsFractionRing.den R e)
  have hh : b * c ^ n = a * d := by
    apply IsFractionRing.injective R (FractionRing R)
    rw [map_mul, map_pow, map_mul, ← he, ← ha]
    ring
  refine ⟨n, ?_⟩
  have hrel : IsRelPrime d b := (IsFractionRing.num_den_reduced R e).symm
  exact hrel.dvd_of_dvd_mul_left (hh ▸ dvd_mul_left d a)


private theorem common_dvd_pow_gcd [GCDMonoid R] {a b d : R} (hd : d ≠ 0)
    {n m : ℕ} (h₁ : d ∣ a ^ n) (h₂ : d ∣ b ^ m) : ∃ k : ℕ, d ∣ (gcd a b) ^ k := by
  induction d using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hd rfl).elim
  | h₂ d h => exact ⟨0, h.dvd⟩
  | h₃ d p _ hp ih =>
    have hpa : p ∣ a := hp.dvd_of_dvd_pow ((dvd_mul_right p d).trans h₁)
    have hpb : p ∣ b := hp.dvd_of_dvd_pow ((dvd_mul_right p d).trans h₂)
    obtain ⟨k, hk⟩ := ih (fun h => hd (by simp [h]))
      ((dvd_mul_left d p).trans h₁) ((dvd_mul_left d p).trans h₂)
    refine ⟨k + 1, ?_⟩
    rw [pow_succ']
    exact mul_dvd_mul (dvd_gcd hpa hpb) hk

private theorem fraction_in_common_away [GCDMonoid R]
    {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) (hd : gcd a b ≠ 0)
    {v : FractionRing R} (h₁ : v ∈ (toFrac a ha).range) (h₂ : v ∈ (toFrac b hb).range) :
    v ∈ (toFrac (gcd a b) hd).range := by
  let d : R := IsFractionRing.den R v
  let n := IsFractionRing.num R v
  have hdn : d ≠ 0 := nonZeroDivisors.ne_zero (IsFractionRing.den R v).property
  have hdv : v * algebraMap R (FractionRing R) d = algebraMap R (FractionRing R) n := by
    rw [← IsFractionRing.mk'_num_den R v]
    exact IsLocalization.mk'_spec (FractionRing R) n (IsFractionRing.den R v)
  obtain ⟨x, hx⟩ := h₁
  obtain ⟨y, hy⟩ := h₂
  obtain ⟨i, hi⟩ := hx ▸ fraction_den_dvd a ha x
  obtain ⟨j, hj⟩ := hy ▸ fraction_den_dvd b hb y
  obtain ⟨k, hk⟩ := common_dvd_pow_gcd hdn hi hj
  have hunit : IsUnit (algebraMap R (Localization.Away (gcd a b)) d) := by
    obtain ⟨w, hw⟩ := hk
    have H := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (gcd a b)) (gcd a b)).pow k
    rw [← map_pow, hw, map_mul] at H
    exact isUnit_of_mul_isUnit_left H
  obtain ⟨w, hw⟩ := hunit.exists_right_inv
  refine ⟨algebraMap R (Localization.Away (gcd a b)) n * w, ?_⟩
  apply mul_right_cancel₀ (b := algebraMap R (FractionRing R) d)
    (fun h => hdn ((IsFractionRing.injective R (FractionRing R)) (h.trans (map_zero _).symm)))
  have hw' := congrArg (toFrac (gcd a b) hd) hw
  rw [map_mul, toFrac_algebra, map_one, mul_comm] at hw'
  rw [map_mul, toFrac_algebra, mul_assoc, hw', mul_one, hdv]

private noncomputable def factorIntersection [GCDMonoid R]
    {A : Type*} [CommRing A] {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) (hd : gcd a b ≠ 0)
    (l : A →+* Localization.Away a) (r : A →+* Localization.Away b)
    (e : (toFrac a ha).comp l = (toFrac b hb).comp r) : A →+* Localization.Away (gcd a b) :=
  let q := toFrac (gcd a b) hd
  let eqv := RingEquiv.ofBijective q.rangeRestrict
    ⟨fun _ _ h => toFrac_injective _ _ (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩
  eqv.symm.toRingHom.comp (((toFrac a ha).comp l).codRestrict q.range (fun x =>
    fraction_in_common_away ha hb hd ⟨l x, rfl⟩ ⟨r x, (RingHom.congr_fun e x).symm⟩))

private theorem factorIntersection_comp [GCDMonoid R]
    {A : Type*} [CommRing A] {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) (hd : gcd a b ≠ 0)
    (l : A →+* Localization.Away a) (r : A →+* Localization.Away b)
    (e : (toFrac a ha).comp l = (toFrac b hb).comp r) :
    (toFrac (gcd a b) hd).comp (factorIntersection ha hb hd l r e) = (toFrac a ha).comp l := by
  apply RingHom.ext
  intro x
  let q := toFrac (gcd a b) hd
  let eqv := RingEquiv.ofBijective q.rangeRestrict
    ⟨fun _ _ h => toFrac_injective _ _ (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩
  have hmem : (toFrac a ha).comp l x ∈ q.range :=
    fraction_in_common_away ha hb hd ⟨l x, rfl⟩ ⟨r x, (RingHom.congr_fun e x).symm⟩
  exact congrArg Subtype.val (eqv.apply_symm_apply ⟨_, hmem⟩)

end

private noncomputable def gcdOfFactors (R : Type*) [CommRing R] [UniqueFactorizationMonoid R] :
    NormalizedGCDMonoid R := Classical.choice inferInstance

private noncomputable def yOriginHom : YR.{u} →+* K.{u} := MvPolynomial.eval₂Hom (RingHom.id _) 0
private noncomputable def sPointHom (a : K.{u}) : SR.{u} →+* K.{u} :=
  MvPolynomial.eval₂Hom (RingHom.id _) (fun i => if i = 2 then a else 0)

private noncomputable def yOrigin : plane.{u} := PrimeSpectrum.comap yOriginHom.{u} ⟨⊥, Ideal.isPrime_bot⟩

private noncomputable def sPoint (a : K.{u}) : base.{u} :=
  PrimeSpectrum.comap (sPointHom.{u} a) ⟨⊥, Ideal.isPrime_bot⟩

private theorem missedPoint (a : K.{u}) (ha : a ≠ 0) : sPoint.{u} a ∉ Set.range invMap.{u} := by
  rintro ⟨b, hb⟩
  change PrimeSpectrum.comap invHom.{u} b = sPoint.{u} a at hb
  have h (r : SR.{u}) : invHom.{u} r ∈ b.asIdeal ↔ sPointHom.{u} a r = 0 := by
    change r ∈ (PrimeSpectrum.comap invHom.{u} b).asIdeal ↔ _
    rw [hb]
    rfl
  have hx := (h (MvPolynomial.X 0)).2 (by simp [sPointHom])
  have hz := (h (MvPolynomial.X 1)).2 (by simp [sPointHom])
  have hx' : yvar.{u} 0 ∈ b.asIdeal := by simpa [invHom, invariantVars] using hx
  have hz' : yvar.{u} 1 ∈ b.asIdeal := by simpa [invHom, invariantVars] using hz
  apply ha
  have hd : yvar.{u} 0 * yvar.{u} 3 - yvar.{u} 1 * yvar.{u} 2 ∈ b.asIdeal :=
    b.asIdeal.sub_mem (b.asIdeal.mul_mem_right _ hx') (b.asIdeal.mul_mem_right _ hz')
  have he : invHom.{u} (MvPolynomial.X 2) ∈ b.asIdeal := by
    simpa [invHom, invariantVars] using hd
  simpa [sPointHom] using (h _).1 he

private theorem pointClosed (a : K.{u}) : IsClosed ({sPoint.{u} a} : Set base.{u}) := by
  apply (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr
  change (RingHom.ker (sPointHom.{u} a)).IsMaximal
  apply RingHom.ker_isMaximal_of_surjective
  intro r
  exact ⟨MvPolynomial.C r, by simp [sPointHom]⟩

private theorem pushout_avoids [HasPushout pr.{u} act.{u}] (a : K.{u}) (ha : a ≠ 0) :
    sPoint.{u} a ∉ Set.range (pushout.desc invMap.{u} invMap.{u} invariant_act) := by
  let U : base.{u}.Opens := ⟨{sPoint.{u} a}ᶜ, (pointClosed a).isOpen_compl⟩
  have hU : Set.range ⇑invMap.{u} ⊆ Set.range ⇑U.ι := by
    intro x hx
    have hxu : x ∈ U := fun h => missedPoint a ha ((Set.mem_singleton_iff.mp h) ▸ hx)
    exact ⟨⟨x, hxu⟩, rfl⟩
  let lift : plane.{u} ⟶ U := IsOpenImmersion.lift U.ι invMap.{u} hU
  have hl : lift ≫ U.ι = invMap.{u} := IsOpenImmersion.lift_fac _ _ _
  have H : pr.{u} ≫ lift = act.{u} ≫ lift := by
    apply (cancel_mono U.ι).mp
    simpa only [Category.assoc, hl] using invariant_act
  have he : pushout.desc lift lift H ≫ U.ι = pushout.desc invMap.{u} invMap.{u} invariant_act := by
    apply pushout.hom_ext
    · rw [← Category.assoc, pushout.inl_desc, hl, pushout.inl_desc]
    · rw [← Category.assoc, pushout.inr_desc, hl, pushout.inr_desc]
  rintro ⟨p, hp⟩
  rw [← he, Scheme.Hom.comp_apply] at hp
  exact (pushout.desc lift lift H p).property (Set.mem_singleton_iff.mpr hp)

private theorem polynomial_pushout {R S : CommRingCat} (h : R ⟶ S) :
    IsPushout (CommRingCat.ofHom (Polynomial.C : R →+* Polynomial R)) h
      (CommRingCat.ofHom (Polynomial.mapRingHom h.hom))
      (CommRingCat.ofHom (Polynomial.C : S →+* Polynomial S)) := by
  let f : R ⟶ CommRingCat.of (Polynomial R) := CommRingCat.ofHom Polynomial.C
  let l : CommRingCat.of (Polynomial R) ⟶ CommRingCat.of (Polynomial S) :=
    CommRingCat.ofHom (Polynomial.mapRingHom h.hom)
  let r : S ⟶ CommRingCat.of (Polynomial S) := CommRingCat.ofHom Polynomial.C
  change IsPushout f h l r
  have hh : f ≫ l = h ≫ r := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact Polynomial.map_C h.hom
  let d (s : PushoutCocone f h) : CommRingCat.of (Polynomial S) ⟶ s.pt :=
    CommRingCat.ofHom (Polynomial.eval₂RingHom s.inr.hom (s.inl.hom Polynomial.X))
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk hh d ?_ ?_ ?_)
  · intro s
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro a
      have H := RingHom.congr_fun (congrArg CommRingCat.Hom.hom s.condition) a
      simpa [f, l, d] using H.symm
    · simp [l, d]
  · intro s
    apply CommRingCat.hom_ext
    ext a
    simp [r, d]
  · intro s m hl hr
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro a
      have H := RingHom.congr_fun (congrArg CommRingCat.Hom.hom hr) a
      simpa [r, d] using H
    · have H := RingHom.congr_fun (congrArg CommRingCat.Hom.hom hl) Polynomial.X
      simpa [l, d] using H

private theorem smooth_polynomial (R : Type u) [CommRing R] : Algebra.Smooth R (Polynomial R) := by
  constructor
  · apply Algebra.FormallySmooth.iff_comp_surjective.mpr
    intro B _ _ I _ g
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (g Polynomial.X)
    refine ⟨Polynomial.aeval x, ?_⟩
    apply Polynomial.algHom_ext
    simpa using hx
  · infer_instance

private theorem pr_smooth : Smooth pr.{u} := by
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)).2
    ((RingHom.smooth_algebraMap (R := YR.{u}) (S := XR.{u})).mpr (smooth_polynomial YR.{u}))

private noncomputable def toField : total.{u} ⟶ Spec (CommRingCat.of K.{u}) :=
  Spec.map (CommRingCat.ofHom (Polynomial.C.comp MvPolynomial.C))

private theorem toField_finiteType : LocallyOfFiniteType toField.{u} := by
  exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
    ((RingHom.finiteType_algebraMap (A := K.{u}) (B := XR.{u})).mpr inferInstance)

private theorem toField_quasiCompact : QuasiCompact toField.{u} := by
  unfold toField
  infer_instance

private noncomputable def twist : total.{u} ⟶ total.{u} :=
  specHom (A := XR.{u}) (B := XR.{u}) (shiftEnd.{u} Polynomial.X)

private noncomputable def twistInv : total.{u} ⟶ total.{u} :=
  specHom (A := XR.{u}) (B := XR.{u}) (shiftEnd.{u} (-Polynomial.X))

private theorem twist_inverse (t t' : XR.{u})
    (h : shiftEnd.{u} t t' = t') (ht : t + t' = 0) :
    specHom (A := XR.{u}) (B := XR.{u}) (shiftEnd.{u} t) ≫
      specHom (A := XR.{u}) (B := XR.{u}) (shiftEnd.{u} t') = 𝟙 total.{u} := by
  calc
    _ = specHom (A := XR.{u}) (B := XR.{u}) ((shiftEnd.{u} t).comp (shiftEnd.{u} t')) :=
      specHom_comp (A := XR.{u}) (B := XR.{u}) (D := XR.{u}) (shiftEnd.{u} t') (shiftEnd.{u} t)
    _ = specHom (A := XR.{u}) (B := XR.{u}) (RingHom.id XR.{u}) :=
      congrArg (specHom (A := XR.{u}) (B := XR.{u})) (shiftEnd_comp t t' h ht)
    _ = _ := Spec.map_id (CommRingCat.of XR.{u})

private theorem twist_isIso : IsIso twist.{u} := by
  let t : XR.{u} := Polynomial.X
  have ht (a : XR.{u}) : shiftEnd.{u} a t = t := by simp [shiftEnd, t]
  have hnt : shiftEnd.{u} t (-t) = -t :=
    (map_neg (shiftEnd.{u} t) t).trans (congrArg Neg.neg (ht t))
  exact ⟨⟨twistInv.{u}, twist_inverse t (-t) hnt (add_neg_cancel t),
    twist_inverse (-t) t (ht (-t)) (neg_add_cancel t)⟩⟩

private theorem act_eq : act.{u} = twist.{u} ≫ pr.{u} := by
  let t : XR.{u} := Polynomial.X
  have e : (shiftEnd.{u} t).comp (Polynomial.C : YR.{u} →+* XR.{u}) = action.{u} t :=
    Polynomial.eval₂RingHom_comp_C (action.{u} t) t
  calc
    act.{u} = specHom (A := YR.{u}) (B := XR.{u}) (action.{u} t) := rfl
    _ = specHom (A := YR.{u}) (B := XR.{u}) ((shiftEnd.{u} t).comp Polynomial.C) :=
      congrArg (specHom (A := YR.{u}) (B := XR.{u})) e.symm
    _ = twist.{u} ≫ pr.{u} :=
      (specHom_comp (A := YR.{u}) (B := XR.{u}) (D := XR.{u}) Polynomial.C (shiftEnd.{u} t)).symm

private theorem act_smooth : Smooth act.{u} := by
  haveI := twist_isIso
  haveI := pr_smooth
  rw [act_eq]
  infer_instance

private theorem pr_connected (y : plane.{u}) : ConnectedSpace ↥(pr.{u}.fiber y) := by
  let h := (Scheme.Spec.preimage (plane.{u}.fromSpecResidueField y)).unop
  have hh : Spec.map h = plane.{u}.fromSpecResidueField y := Scheme.Spec.map_preimage _
  have P := (polynomial_pushout h).op.flip.map Scheme.Spec
  change IsPullback _ _ pr.{u} (Spec.map h) at P
  rw [hh] at P
  have e : Spec (CommRingCat.of (Polynomial (plane.{u}.residueField y))) ≅ pr.{u}.fiber y :=
    P.isoPullback
  exact e.hom.homeomorph.surjective.connectedSpace e.hom.homeomorph.continuous

private theorem act_connected (y : plane.{u}) : ConnectedSpace ↥(act.{u}.fiber y) := by
  letI := twist_isIso
  rw [act_eq]
  let t := plane.{u}.fromSpecResidueField y
  have p := IsPullback.of_hasPullback pr.{u} t
  have q : IsPullback (inv twist.{u}) pr.{u} (twist.{u} ≫ pr.{u}) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  have h : IsPullback (pullback.fst pr.{u} t ≫ inv twist.{u}) (pullback.snd pr.{u} t) (twist.{u} ≫ pr.{u}) t := by
    simpa only [Category.comp_id] using p.paste_horiz q
  have e : pr.{u}.fiber y ≅ (twist.{u} ≫ pr.{u}).fiber y := h.isoPullback
  haveI := pr_connected y
  exact e.hom.homeomorph.surjective.connectedSpace e.hom.homeomorph.continuous

private theorem basicOpen_in_chart {P : Scheme.{u}} (r : plane.{u} ⟶ P)
    {A : CommRingCat.{u}} (j : Spec A ⟶ P) [IsOpenImmersion j]
    (hy : r yOrigin.{u} ∈ Set.range j) :
    ∃ a : YR.{u}, yOriginHom.{u} a ≠ 0 ∧
      ((PrimeSpectrum.basicOpen a : TopologicalSpace.Opens (PrimeSpectrum YR.{u})) : Set (PrimeSpectrum YR.{u})) ⊆ r ⁻¹' Set.range j := by
  have ho : IsOpen (r ⁻¹' Set.range j) := (j.isOpenMap.isOpen_range).preimage r.continuous
  obtain ⟨_, ⟨a, rfl⟩, hya, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hy ho
  exact ⟨a, hya, hsub⟩

private noncomputable def factorSpec {P : Scheme.{u}} {A : CommRingCat.{u}} {D : Type u} [CommRing D]
    (j : Spec A ⟶ P) [IsOpenImmersion j]
    (r : plane.{u} ⟶ P) (φ : YR.{u} →+* D) (a : YR.{u})
    (hsub : ((PrimeSpectrum.basicOpen a : TopologicalSpace.Opens (PrimeSpectrum YR.{u})) : Set (PrimeSpectrum YR.{u})) ⊆ r ⁻¹' Set.range j)
    (ha : IsUnit (φ a)) : A →+* D :=
  homOfSpec (A := A) (IsOpenImmersion.lift j (specHom φ ≫ r) (by
    rintro _ ⟨p, rfl⟩
    apply hsub
    change φ a ∉ p.asIdeal
    exact fun h => p.isPrime.ne_top (p.asIdeal.eq_top_of_isUnit_mem h ha)))

private theorem factorSpec_fac {P : Scheme.{u}} {A : CommRingCat.{u}} {D : Type u} [CommRing D]
    (j : Spec A ⟶ P) [IsOpenImmersion j]
    (r : plane.{u} ⟶ P) (φ : YR.{u} →+* D) (a : YR.{u})
    (hsub : ((PrimeSpectrum.basicOpen a : TopologicalSpace.Opens (PrimeSpectrum YR.{u})) : Set (PrimeSpectrum YR.{u})) ⊆ r ⁻¹' Set.range j)
    (ha : IsUnit (φ a)) : specHom (factorSpec j r φ a hsub ha) ≫ j = specHom φ ≫ r := by
  rw [factorSpec, specHom_homOfSpec]
  exact IsOpenImmersion.lift_fac _ _ _

private noncomputable abbrev svar (i : Fin 3) : SR.{u} := MvPolynomial.X i
private noncomputable abbrev sliceAxis (i : Fin 2) : SR.{u} := svar.{u} i.castSucc
private abbrev FF := FractionRing SR.{u}

private noncomputable def sliceCoords {A : Type*} [CommRing A] (C : SR.{u} →+* A)
    (v : A) (i : Fin 2) (j : Fin 4) : A :=
  if j = 0 then C (svar.{u} 0) else if j = 1 then C (svar.{u} 1)
  else if j = 2 then (if i = 0 then 0 else -v) else if i = 0 then v else 0

private noncomputable def sliceEval {A : Type*} [CommRing A] (C : SR.{u} →+* A)
    (v : A) (i : Fin 2) : YR.{u} →+* A :=
  MvPolynomial.eval₂Hom (C.comp MvPolynomial.C) (sliceCoords C v i)

private theorem sliceEval_natural {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (C : SR.{u} →+* A) (v : A) (i : Fin 2) :
    f.comp (sliceEval C v i) = sliceEval (f.comp C) (f v) i := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [sliceEval]
  · intro j
    fin_cases j <;> fin_cases i <;> simp [sliceEval, sliceCoords]

private theorem slice_inv {A : Type*} [CommRing A] (C : SR.{u} →+* A) (v : A) (i : Fin 2)
    (hv : v * C (sliceAxis.{u} i) = C (svar.{u} 2)) : (sliceEval C v i).comp invHom.{u} = C := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [sliceEval, invHom]
  · intro j
    fin_cases j <;> fin_cases i <;>
      simp [sliceEval, sliceCoords, invHom, invariantVars] at hv ⊢
    all_goals simpa [mul_comm, sliceAxis, svar] using hv

private noncomputable def straighten : SR.{u} →+* SR.{u} :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i => if i = 2 then 0 else svar.{u} i)

private theorem straighten_axis (i : Fin 2) : straighten.{u} (sliceAxis.{u} i) = sliceAxis.{u} i := by
  fin_cases i <;> simp [straighten]

private theorem straighten_height : straighten.{u} (svar.{u} 2) = 0 := by simp [straighten]

private theorem straighten_origin : (sPointHom.{u} 0).comp straighten.{u} = sPointHom.{u} 0 := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [straighten, sPointHom]
  · intro j
    fin_cases j <;> simp [straighten, sPointHom]

private theorem slice_zero_origin (i : Fin 2) :
    (sPointHom.{u} 0).comp (sliceEval (RingHom.id _) 0 i) = yOriginHom.{u} := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [sliceEval, yOriginHom, sPointHom]
  · intro j
    fin_cases j <;> fin_cases i <;> simp [sliceEval, sliceCoords, yOriginHom, sPointHom]

private noncomputable def localParam (i : Fin 2) : Localization.Away (sliceAxis.{u} i) :=
  IsLocalization.mk' (M := Submonoid.powers (sliceAxis.{u} i)) _ (svar.{u} 2)
    ⟨sliceAxis.{u} i, ⟨1, pow_one _⟩⟩

private theorem localParam_spec (i : Fin 2) :
    localParam.{u} i * algebraMap _ _ (sliceAxis.{u} i) = algebraMap SR.{u} _ (svar.{u} 2) :=
  IsLocalization.mk'_spec (M := Submonoid.powers (sliceAxis.{u} i)) _ _ _

private noncomputable def localSlice (i : Fin 2) : YR.{u} →+* Localization.Away (sliceAxis.{u} i) :=
  sliceEval (algebraMap _ _) (localParam.{u} i) i

private noncomputable def straightenAway (i : Fin 2) :
    Localization.Away (sliceAxis.{u} i) →+* Localization.Away (sliceAxis.{u} i) :=
  IsLocalization.Away.lift (sliceAxis.{u} i) (g := (algebraMap SR.{u} _).comp straighten.{u}) (by
    change IsUnit (algebraMap SR.{u} (Localization.Away (sliceAxis.{u} i)) (straighten.{u} (sliceAxis.{u} i)))
    rw [straighten_axis]
    exact IsLocalization.Away.algebraMap_isUnit _)

private theorem straightenAway_C (i : Fin 2) :
    (straightenAway.{u} i).comp (algebraMap SR.{u} _) = (algebraMap SR.{u} _).comp straighten.{u} := by
  unfold straightenAway
  exact IsLocalization.Away.lift_comp _ _

private theorem straightenAway_param (i : Fin 2) : straightenAway.{u} i (localParam.{u} i) = 0 := by
  have h := congrArg (straightenAway.{u} i) (localParam_spec i)
  have hc := RingHom.congr_fun (straightenAway_C i)
  change ∀ a, straightenAway.{u} i (algebraMap SR.{u} _ a) = algebraMap SR.{u} _ (straighten.{u} a) at hc
  rw [map_mul, hc, hc, straighten_axis, straighten_height, map_zero] at h
  exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (sliceAxis.{u} i))
    (sliceAxis.{u} i)).mul_right_cancel (by simpa only [zero_mul] using h)

private theorem straightenAway_slice (i : Fin 2) :
    (straightenAway.{u} i).comp (localSlice.{u} i) =
      (algebraMap SR.{u} _).comp (sliceEval (RingHom.id SR.{u}) 0 i) := by
  rw [localSlice, sliceEval_natural, straightenAway_param, straightenAway_C]
  rw [sliceEval_natural]
  simp only [map_zero, RingHom.comp_id]
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [sliceEval, straighten]
  · intro j
    fin_cases j <;> fin_cases i <;> simp [sliceEval, sliceCoords, straighten]

private theorem sliceAxis_ne_zero (i : Fin 2) : sliceAxis.{u} i ≠ 0 := MvPolynomial.X_ne_zero _

private theorem slice_numerator (i : Fin 2) (a : YR.{u}) :
    ∃ (b : SR.{u}) (n : ℕ),
      localSlice.{u} i a * algebraMap SR.{u} _ (sliceAxis.{u} i) ^ n = algebraMap SR.{u} _ b := by
  obtain ⟨n, b, h⟩ := IsLocalization.Away.surj (sliceAxis.{u} i) (localSlice.{u} i a)
  exact ⟨b, n, h⟩

private theorem slice_numerator_flat (i : Fin 2) (a : YR.{u}) (b : SR.{u}) (n : ℕ)
    (h : localSlice.{u} i a * algebraMap SR.{u} _ (sliceAxis.{u} i) ^ n = algebraMap SR.{u} _ b) :
    straighten.{u} b = (sliceAxis.{u} i) ^ n * sliceEval (RingHom.id _) 0 i a := by
  have h' := congrArg (straightenAway.{u} i) h
  have hc : ∀ t, straightenAway.{u} i (algebraMap SR.{u} _ t) = algebraMap SR.{u} _ (straighten.{u} t) :=
    RingHom.congr_fun (straightenAway_C i)
  have hs : straightenAway.{u} i (localSlice.{u} i a) = algebraMap SR.{u} _ (sliceEval (RingHom.id _) 0 i a) :=
    RingHom.congr_fun (straightenAway_slice i) a
  rw [map_mul, map_pow, hs, hc, hc, straighten_axis, ← map_pow, ← map_mul, mul_comm] at h'
  apply IsFractionRing.injective SR.{u} FF.{u}
  have he := congrArg (toFrac (sliceAxis.{u} i) (sliceAxis_ne_zero i)) h'
  simpa only [toFrac_algebra] using he.symm

private noncomputable def liftSlice (i : Fin 2) (b : SR.{u}) :
    YR.{u} →+* Localization.Away (sliceAxis.{u} i * b) :=
  (IsLocalization.Away.awayToAwayRight (sliceAxis.{u} i) b).comp (localSlice.{u} i)

private theorem liftSlice_algebra (i : Fin 2) (b : SR.{u}) (s : SR.{u}) :
    IsLocalization.Away.awayToAwayRight (S := Localization.Away (sliceAxis.{u} i))
      (P := Localization.Away (sliceAxis.{u} i * b)) (sliceAxis.{u} i) b (algebraMap SR.{u} _ s) =
        algebraMap SR.{u} _ s := IsLocalization.Away.lift_eq _ _ _

private theorem liftSlice_unit (i : Fin 2) (a : YR.{u}) (b : SR.{u}) (n : ℕ)
    (h : localSlice.{u} i a * algebraMap SR.{u} _ (sliceAxis.{u} i) ^ n = algebraMap SR.{u} _ b) :
    IsUnit (liftSlice.{u} i b a) := by
  have h' := congrArg (IsLocalization.Away.awayToAwayRight
    (S := Localization.Away (sliceAxis.{u} i)) (P := Localization.Away (sliceAxis.{u} i * b))
      (sliceAxis.{u} i) b) h
  rw [map_mul, map_pow, liftSlice_algebra, liftSlice_algebra] at h'
  have hb : IsUnit (algebraMap SR.{u} (Localization.Away (sliceAxis.{u} i * b)) b) :=
    IsLocalization.Away.isUnit_of_dvd (sliceAxis.{u} i * b) (dvd_mul_left b (sliceAxis.{u} i))
  rw [← h'] at hb
  exact isUnit_of_mul_isUnit_left hb

private theorem liftSlice_inv (i : Fin 2) (b : SR.{u}) :
    (liftSlice.{u} i b).comp invHom.{u} = algebraMap SR.{u} _ := by
  rw [liftSlice, RingHom.comp_assoc, localSlice, slice_inv _ _ _ (localParam_spec i)]
  exact RingHom.ext (liftSlice_algebra i b)

private noncomputable def fracSlice (i : Fin 2) : YR.{u} →+* FF.{u} :=
  sliceEval (algebraMap SR.{u} FF.{u}) (algebraMap SR.{u} FF.{u} (svar.{u} 2) / algebraMap SR.{u} FF.{u} (sliceAxis.{u} i)) i

private theorem axisFrac_ne_zero (i : Fin 2) : algebraMap SR.{u} FF.{u} (sliceAxis.{u} i) ≠ 0 :=
  fun h => sliceAxis_ne_zero i ((IsFractionRing.injective SR.{u} FF.{u}) (h.trans (map_zero _).symm))

private theorem liftSlice_toFrac (i : Fin 2) (b : SR.{u}) (h : sliceAxis.{u} i * b ≠ 0) :
    (toFrac _ h).comp (liftSlice.{u} i b) = fracSlice.{u} i := by
  let k := (toFrac _ h).comp (IsLocalization.Away.awayToAwayRight
    (S := Localization.Away (sliceAxis.{u} i)) (P := Localization.Away (sliceAxis.{u} i * b))
      (sliceAxis.{u} i) b)
  have hk : ∀ s, k (algebraMap SR.{u} _ s) = algebraMap SR.{u} FF.{u} s := by
    intro s
    dsimp [k]
    rw [liftSlice_algebra, toFrac_algebra]
  have he := congrArg k (localParam_spec i)
  rw [map_mul, hk, hk] at he
  have hv := (eq_div_iff (axisFrac_ne_zero i)).2 he
  change k.comp (sliceEval _ (localParam.{u} i) i) = _
  rw [sliceEval_natural, hv]
  have hh : k.comp (algebraMap SR.{u} _) = (algebraMap SR.{u} FF.{u}) := RingHom.ext hk
  rw [hh]
  rfl

private theorem fracSlice_compare {P : Scheme.{u}} (r : plane.{u} ⟶ P) (h : pr.{u} ≫ r = act.{u} ≫ r) :
    specHom (fracSlice.{u} 0) ≫ r = specHom (fracSlice.{u} 1) ≫ r := by
  let x := algebraMap SR.{u} FF.{u} (svar.{u} 0)
  let z := algebraMap SR.{u} FF.{u} (svar.{u} 1)
  let t := algebraMap SR.{u} FF.{u} (svar.{u} 2)
  let α : XR.{u} →+* FF.{u} := Polynomial.eval₂RingHom (fracSlice.{u} 0) (-(t / (x * z)))
  have e₀ : specHom α ≫ pr.{u} = specHom (fracSlice.{u} 0) := by
    rw [pr, specHom_comp]
    congr 1
    exact Polynomial.eval₂RingHom_comp_C _ _
  have e₁ : specHom α ≫ act.{u} = specHom (fracSlice.{u} 1) := by
    rw [act, specHom_comp]
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [α, fracSlice, action, sliceEval]
    · intro i
      have hx : x ≠ 0 := axisFrac_ne_zero 0
      have hz : z ≠ 0 := axisFrac_ne_zero 1
      fin_cases i <;> simp [α, fracSlice, action, sliceEval, sliceCoords, actionVars] <;>
        change _
      all_goals
        simp only [show sliceAxis.{u} 0 = svar.{u} 0 from rfl,
          show sliceAxis.{u} 1 = svar.{u} 1 from rfl]
        dsimp [x, z, t] at hx hz ⊢
        field_simp [hx, hz] <;> ring
  rw [← e₀, ← e₁, Category.assoc, h, ← Category.assoc]

private theorem polynomial_prime_zero {d : SR.{u}} (hd : d ≠ 0) (he : sPointHom.{u} 0 d = 0) :
    ∃ p : SR.{u}, Prime p ∧ p ∣ d ∧ sPointHom.{u} 0 p = 0 := by
  induction d using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hd rfl).elim
  | h₂ d hu => exact ((hu.map (sPointHom.{u} 0)).ne_zero he).elim
  | h₃ d p hd' hp ih =>
    have hprod : sPointHom.{u} 0 p * sPointHom.{u} 0 d = 0 := by simpa only [map_mul] using he
    rcases mul_eq_zero.mp hprod with h | h
    · exact ⟨p, hp, dvd_mul_right _ _, h⟩
    · obtain ⟨q, hq, hqd, hqe⟩ := ih hd' h
      exact ⟨q, hq, hqd.trans (dvd_mul_left _ _), hqe⟩

private theorem axes_no_common_prime {p : SR.{u}} (hp : Prime p)
    (hx : p ∣ sliceAxis.{u} 0) (hz : p ∣ sliceAxis.{u} 1) : False := by
  let e := (MvPolynomial.renameEquiv K.{u} (finSuccEquiv 2)).trans
    (MvPolynomial.optionEquivLeft K.{u} (Fin 2))
  have he : e (sliceAxis.{u} 0) = Polynomial.X := by simp [e]
  have hxi : Irreducible (sliceAxis.{u} 0) := (MulEquiv.irreducible_iff e.toRingEquiv.toMulEquiv).mp
    (he ▸ Polynomial.irreducible_X)
  obtain ⟨b, hb⟩ := hx
  have hu : IsUnit b := (hxi.isUnit_or_isUnit hb).resolve_left hp.not_isUnit
  have hA : Associated p (sliceAxis.{u} 0) := ⟨hu.unit, by simpa only [IsUnit.unit_spec] using hb.symm⟩
  have hD := hA.symm.dvd.trans hz
  let e : SR.{u} →+* K.{u} := MvPolynomial.eval₂Hom (RingHom.id _) (fun i => if i = 1 then 1 else 0)
  have H := map_dvd e hD
  simp [e] at H

private theorem div_zero_of_dvd_zero {a b : SR.{u}} (h : a ∣ b) (ha : sPointHom.{u} 0 a = 0) :
    sPointHom.{u} 0 b = 0 := by
  obtain ⟨c, rfl⟩ := h
  simp [ha]

private theorem chart_gcd_nonzero_at_origin [GCDMonoid SR.{u}] (a : YR.{u}) (ha : yOriginHom.{u} a ≠ 0)
    (b : Fin 2 → SR.{u}) (n : Fin 2 → ℕ)
    (h : ∀ i, localSlice.{u} i a * algebraMap SR.{u} _ (sliceAxis.{u} i) ^ n i = algebraMap SR.{u} _ (b i)) :
    sPointHom.{u} 0 (gcd (sliceAxis.{u} 0 * b 0) (sliceAxis.{u} 1 * b 1)) ≠ 0 := by
  let c (i : Fin 2) := sliceAxis.{u} i * b i
  let d := gcd (c 0) (c 1)
  let U (i : Fin 2) := sliceEval (RingHom.id SR.{u}) 0 i a
  have hu (i : Fin 2) : sPointHom.{u} 0 (U i) ≠ 0 := by
    change ((sPointHom.{u} 0).comp (sliceEval (RingHom.id SR.{u}) 0 i)) a ≠ 0
    rwa [slice_zero_origin]
  have hc (i : Fin 2) : straighten.{u} (c i) = sliceAxis.{u} i ^ (n i + 1) * U i := by
    change straighten.{u} (sliceAxis.{u} i * b i) = _
    rw [map_mul, straighten_axis, slice_numerator_flat i a (b i) (n i) (h i), pow_succ']
    ring
  have hne (i : Fin 2) : straighten.{u} (c i) ≠ 0 := by
    rw [hc]
    exact mul_ne_zero (pow_ne_zero _ (sliceAxis_ne_zero i)) (fun e => hu i (by simp [e]))
  have hdL : d ∣ c 0 := gcd_dvd_left _ _
  have hdR : d ∣ c 1 := gcd_dvd_right _ _
  have hd' : straighten.{u} d ≠ 0 := by
    intro H
    exact hne 0 ((zero_dvd_iff.mp) (H ▸ map_dvd straighten.{u} hdL))
  intro hd
  have hed : sPointHom.{u} 0 (straighten.{u} d) = 0 := by
    change ((sPointHom.{u} 0).comp straighten.{u}) d = _
    rwa [straighten_origin]
  obtain ⟨p, hp, hpd, hp0⟩ := polynomial_prime_zero hd' hed
  have hpc (i : Fin 2) (hi : d ∣ c i) : p ∣ sliceAxis.{u} i := by
    have H := hpd.trans (map_dvd straighten.{u} hi)
    rw [hc] at H
    exact hp.dvd_of_dvd_pow ((hp.dvd_mul.mp H).resolve_right (fun e =>
      hu i (div_zero_of_dvd_zero e hp0)))
  exact axes_no_common_prime hp (hpc 0 hdL) (hpc 1 hdR)

private theorem evaluable_on_line (d : SR.{u}) (hd : sPointHom.{u} 0 d ≠ 0) :
    ∃ a : K.{u}, a ≠ 0 ∧ sPointHom.{u} a d ≠ 0 := by
  let p : Polynomial K.{u} := MvPolynomial.eval₂Hom Polynomial.C
    (fun i => if i = 2 then Polynomial.X else 0) d
  have h (a : K.{u}) : p.eval a = sPointHom.{u} a d := by
    have h' : (Polynomial.evalRingHom a).comp
        (MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin 3 => if i = 2 then Polynomial.X else 0)) =
          sPointHom.{u} a := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [sPointHom]
      · intro j
        fin_cases j <;> simp [sPointHom]
    exact RingHom.congr_fun h' d
  have hn : p ≠ 0 := by
    intro hp
    exact hd ((h 0).symm.trans (by simp [hp]))
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (insert 0 p.roots.toFinset)
  refine ⟨a, fun e => ha (by simp [e]), fun e => ha (Finset.mem_insert_of_mem ?_)⟩
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hn).mpr (by rw [Polynomial.IsRoot, h, e]))

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1000000 in
private theorem chart_hits_line {P : Scheme.{u}} (r : plane.{u} ⟶ P) (h : P ⟶ base.{u})
    (hr : pr.{u} ≫ r = act.{u} ≫ r) (hh : r ≫ h = invMap.{u}) :
    ∃ a : K.{u}, a ≠ 0 ∧ sPoint.{u} a ∈ Set.range h := by
  classical
  letI : NormalizedGCDMonoid SR.{u} := gcdOfFactors SR.{u}
  obtain ⟨idx, pt, hpt⟩ := P.affineCover.exists_eq (r yOrigin.{u})
  let V := P.affineCover.X idx
  haveI : IsAffine V := by dsimp [V]; infer_instance
  let A : CommRingCat.{u} := Γ(V, ⊤)
  let j : Spec A ⟶ P := (V.isoSpec).inv ≫ P.affineCover.f idx
  haveI : IsOpenImmersion j := by dsimp [j]; infer_instance
  have hy : r yOrigin.{u} ∈ Set.range j := by
    refine ⟨V.isoSpec.hom pt, ?_⟩
    change (V.isoSpec.hom ≫ V.isoSpec.inv ≫ P.affineCover.f idx) pt = _
    rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    exact hpt
  obtain ⟨a, ha, hsub⟩ := basicOpen_in_chart r j hy
  have hn (i : Fin 2) := slice_numerator i a
  choose b n hn using hn
  let c (i : Fin 2) := sliceAxis.{u} i * b i
  let d := gcd (c 0) (c 1)
  have hd := chart_gcd_nonzero_at_origin a ha b n hn
  have hdn : d ≠ 0 := fun e => hd (by change sPointHom.{u} 0 d = _; simp [e])
  have hcn (i : Fin 2) : c i ≠ 0 := by
    have hu : sPointHom.{u} 0 (sliceEval (RingHom.id SR.{u}) 0 i a) ≠ 0 := by
      change ((sPointHom.{u} 0).comp (sliceEval (RingHom.id SR.{u}) 0 i)) a ≠ 0
      rwa [slice_zero_origin]
    refine mul_ne_zero (sliceAxis_ne_zero i) (fun e => ?_)
    have he := slice_numerator_flat i a (b i) (n i) (hn i)
    rw [e, map_zero] at he
    exact (mul_ne_zero (pow_ne_zero _ (sliceAxis_ne_zero i))
      (fun e' => hu (by simp [e']))) he.symm
  let ψ (i : Fin 2) := factorSpec j r (liftSlice.{u} i (b i)) a hsub (liftSlice_unit i a _ _ (hn i))
  have hψ (i : Fin 2) : specHom (ψ i) ≫ j = specHom (liftSlice.{u} i (b i)) ≫ r :=
    factorSpec_fac _ _ _ _ _ _
  have hψF (i : Fin 2) : specHom ((toFrac (c i) (hcn i)).comp (ψ i)) ≫ j =
      specHom (fracSlice.{u} i) ≫ r := by
    rw [← specHom_comp, Category.assoc, hψ, ← Category.assoc, specHom_comp, liftSlice_toFrac]
  have E : (toFrac (c 0) (hcn 0)).comp (ψ 0) = (toFrac (c 1) (hcn 1)).comp (ψ 1) := by
    apply specHom_injective
    apply (cancel_mono j).mp
    rw [hψF 0, hψF 1, fracSlice_compare r hr]
  let dmap := factorIntersection (hcn 0) (hcn 1) hdn (ψ 0) (ψ 1) E
  let hA := homOfSpec (A := SR.{u}) (B := A) (j ≫ h)
  have haA : specHom hA = j ≫ h := specHom_homOfSpec _
  have hcA : (ψ 0).comp hA = algebraMap SR.{u} _ := by
    apply specHom_injective
    rw [← specHom_comp, haA, ← Category.assoc, hψ, Category.assoc, hh]
    change specHom (liftSlice.{u} 0 (b 0)) ≫ specHom invHom.{u} = _
    rw [specHom_comp, liftSlice_inv]
  have hbase : dmap.comp hA = algebraMap SR.{u} _ := by
    apply RingHom.ext
    intro s
    apply toFrac_injective d hdn
    have H := RingHom.congr_fun (factorIntersection_comp (hcn 0) (hcn 1) hdn (ψ 0) (ψ 1) E) (hA s)
    change toFrac d hdn (dmap (hA s)) = toFrac d hdn (algebraMap SR.{u} _ s)
    rw [toFrac_algebra]
    rw [← toFrac_algebra (c 0) (hcn 0) s, ← RingHom.congr_fun hcA s]
    exact H
  have hscheme : (specHom dmap ≫ j) ≫ h = specHom (algebraMap SR.{u} (Localization.Away d)) := by
    rw [Category.assoc, ← haA, specHom_comp, hbase]
  obtain ⟨q, hq, hqd⟩ := evaluable_on_line d hd
  let ev : Localization.Away d →+* K.{u} := IsLocalization.Away.lift d (g := sPointHom.{u} q)
    (isUnit_iff_ne_zero.mpr hqd)
  let p : Spec (CommRingCat.of (Localization.Away d)) := PrimeSpectrum.comap ev ⟨⊥, Ideal.isPrime_bot⟩
  refine ⟨q, hq, ⟨(specHom dmap ≫ j) p, ?_⟩⟩
  change ((specHom dmap ≫ j) ≫ h) p = _
  rw [hscheme]
  change PrimeSpectrum.comap (algebraMap SR.{u} _) (PrimeSpectrum.comap ev ⟨⊥, Ideal.isPrime_bot⟩) = _
  refine (congrFun (PrimeSpectrum.comap_comp (algebraMap SR.{u} (Localization.Away d)) ev)
    (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K.{u})).symm.trans ?_
  exact congrArg (fun e : SR.{u} →+* K.{u} => PrimeSpectrum.comap e ⟨⊥, Ideal.isPrime_bot⟩)
    (IsLocalization.Away.lift_comp _ _)

private theorem affine_chart_hits_line [HasPushout pr.{u} act.{u}] :
    ∃ a : K.{u}, a ≠ 0 ∧ sPoint.{u} a ∈ Set.range (pushout.desc invMap.{u} invMap.{u} invariant_act) := by
  apply chart_hits_line (pushout.inl pr.{u} act.{u})
  · simpa only [← pushout_legs_eq] using (pushout.condition (f := pr.{u}) (g := act.{u}))
  · exact pushout.inl_desc _ _ _

private theorem action_no_pushout : ¬ HasPushout pr.{u} act.{u} := by
  intro h
  obtain ⟨a, ha, hp⟩ := @affine_chart_hits_line.{u} h
  exact @pushout_avoids.{u} h a ha hp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_377400.main) := by
  intro h
  exact action_no_pushout (h (ULift ℚ) total toField toField_finiteType toField_quasiCompact plane plane pr act
    pr_smooth pr_surjective pr_connected act_smooth act_surjective act_connected)
