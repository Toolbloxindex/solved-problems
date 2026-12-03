-- sprint: S126
-- model: gpt-6.2-sol
import OMAStatements.S_mo_306413

-- The rational pencil, local tests and first differential draft build on earlier factory attempts.
open OMA.S_mo_306413

namespace OMA

abbrev ConicPoly (n : ℕ) := MvPolynomial (Fin n) ℂ

def conicSkipX (k : ℕ) : Fin (k + 1) → Fin (k + 2) :=
  Fin.cases 0 (fun i => i.succ.succ)

theorem conicSkipX_injective (k : ℕ) : Function.Injective (conicSkipX k) := by
  intro i j h
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp_all [conicSkipX]
  exact (Fin.succ_ne_zero _ h.symm).elim

noncomputable def conicCoord {n : ℕ} (i : Fin n) : RationalFunctionField n :=
  algebraMap (ConicPoly n) (RationalFunctionField n) (MvPolynomial.X i)

theorem conicPolynomial_mem {K L : Type} [Field K] [Field L]
    [Algebra ℂ K] [Algebra ℂ L] [Algebra K L] [IsScalarTower ℂ K L] {σ : Type}
    (E : IntermediateField K L) (g : MvPolynomial σ ℂ →ₐ[ℂ] L)
    (hX : ∀ i, g (MvPolynomial.X i) ∈ E) (q : MvPolynomial σ ℂ) : g q ∈ E := by
  let h : MvPolynomial σ ℂ →ₐ[ℂ] E :=
    MvPolynomial.aeval (fun i => (⟨g (MvPolynomial.X i), hX i⟩ : E))
  have hg : (E.val.restrictScalars ℂ).comp h = g := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [h]
  rw [← hg]
  exact (h q).property

theorem conicSquareRefl {n : ℕ} (f : RationalConicBundle n) : SquareEquivalent f f := by
  refine ⟨AlgEquiv.refl, AlgEquiv.refl, ?_⟩
  ext x
  rfl

theorem conicSquareSymm {n : ℕ} {f g : RationalConicBundle n}
    (h : SquareEquivalent f g) : SquareEquivalent g f := by
  obtain ⟨a, b, h⟩ := h
  have hw (x : RationalFunctionField n) : b (f.val x) = g.val (a x) :=
    DFunLike.congr_fun h x
  refine ⟨a.symm, b.symm, ?_⟩
  apply AlgHom.ext
  intro x
  change b.symm (g.val x) = f.val (a.symm x)
  apply b.injective
  rw [b.apply_symm_apply, hw, a.apply_symm_apply]

theorem conicSquareTrans {n : ℕ} {f g k : RationalConicBundle n}
    (h : SquareEquivalent f g) (j : SquareEquivalent g k) : SquareEquivalent f k := by
  obtain ⟨a, b, h⟩ := h
  obtain ⟨c, d, j⟩ := j
  have hw (x : RationalFunctionField n) : b (f.val x) = g.val (a x) :=
    DFunLike.congr_fun h x
  have jw (x : RationalFunctionField n) : d (g.val x) = k.val (c x) :=
    DFunLike.congr_fun j x
  refine ⟨a.trans c, b.trans d, ?_⟩
  apply AlgHom.ext
  intro x
  change d (b (f.val x)) = k.val (c (a x))
  rw [hw, jw]

theorem conicSquareExact {n : ℕ} {f g : RationalConicBundle n}
    (h : Quot.mk (@SquareEquivalent n) f = Quot.mk (@SquareEquivalent n) g) :
    SquareEquivalent f g := by
  have h' := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel _ _ h => exact h
  | refl x => exact conicSquareRefl x
  | symm _ _ _ ih => exact conicSquareSymm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact conicSquareTrans ih₁ ih₂

theorem conicUncountableOfCountableFibers {n : ℕ} {T : Type} [Uncountable T]
    (f : T → RationalConicBundle n)
    (hf : ∀ t, {s | SquareEquivalent (f s) (f t)}.Countable) :
    Uncountable (SquareClasses n) := by
  rw [uncountable_iff_not_countable]
  intro hc
  let : Countable (SquareClasses n) := hc
  let q : T → SquareClasses n := fun t => Quot.mk (@SquareEquivalent n) (f t)
  let fiber : SquareClasses n → Set T := fun c => {t | q t = c}
  have hcount (c : SquareClasses n) : (fiber c).Countable := by
    by_cases h : c ∈ Set.range q
    · obtain ⟨t, rfl⟩ := h
      exact (hf t).mono (fun s hs => conicSquareExact hs)
    · have he : fiber c = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        (fun t ht => h ⟨t, ht⟩)
      simpa only [he] using Set.countable_empty (α := T)
  have hu : (⋃ c, fiber c) = Set.univ :=
    Set.iUnion_eq_univ_iff.mpr (fun t => ⟨q t, rfl⟩)
  have ht := Set.countable_iUnion hcount
  rw [hu, Set.countable_univ_iff] at ht
  exact (uncountable_iff_not_countable T).mp inferInstance ht

section

open HahnSeries

lemma conicLaurentOrderTop {F : Type} [Field F] {s : LaurentSeries F} (hs : s ≠ 0) :
    s.orderTop = (s.order : WithTop ℤ) := by
  rw [orderTop_of_ne_zero hs]
  simp [order, hs]

lemma conicLaurentCoeffOrder {F : Type} [Field F] {s : LaurentSeries F} (hs : s ≠ 0) :
    s.coeff s.order = s.leadingCoeff := by
  simp [leadingCoeff, conicLaurentOrderTop hs]

lemma conicLaurentOrder_even {F : Type} [Field F] (a x y : LaurentSeries F)
    (ha : a ≠ 0) (haUnit : a.order = 0)
    (haSquare : ∀ s : F, s ^ 2 ≠ a.leadingCoeff)
    (hne : y ^ 2 - a * x ^ 2 ≠ 0) : ∃ d : ℤ, (y ^ 2 - a * x ^ 2).order = 2 * d := by
  have hyOrd (hy : y ≠ 0) : (y ^ 2).order = 2 * y.order := by
    rw [pow_two, order_mul hy hy]
    omega
  have hxOrd (hx : x ≠ 0) : (a * x ^ 2).order = 2 * x.order := by
    rw [order_mul ha (pow_ne_zero _ hx), pow_two, order_mul hx hx, haUnit]
    omega
  by_cases hx : x = 0
  · have hy : y ≠ 0 := by
      intro hy
      simp [hx, hy] at hne
    refine ⟨y.order, ?_⟩
    simp [hx, hyOrd hy]
  by_cases hy : y = 0
  · refine ⟨x.order, ?_⟩
    simpa [hy] using hxOrd hx
  let q := y ^ 2
  let r := a * x ^ 2
  have hq : q ≠ 0 := pow_ne_zero _ hy
  have hr : r ≠ 0 := mul_ne_zero ha (pow_ne_zero _ hx)
  change ∃ d : ℤ, (q - r).order = 2 * d
  have hOrd (s t : LaurentSeries F) (hs : s ≠ 0) (ht : t ≠ 0)
      (hst : s.order < t.order) : (s - t).order = s.order := by
    have hst' : s.orderTop < (-t).orderTop := by
      rw [orderTop_neg, conicLaurentOrderTop hs, conicLaurentOrderTop ht]
      exact_mod_cast hst
    have hsub : s - t ≠ 0 := by
      intro hh
      exact (ne_of_lt hst) (congrArg order (sub_eq_zero.mp hh))
    have he := orderTop_add_eq_left hst'
    rw [← sub_eq_add_neg, conicLaurentOrderTop hsub, conicLaurentOrderTop hs] at he
    exact_mod_cast he
  rcases lt_trichotomy q.order r.order with ho | ho | ho
  · exact ⟨y.order, (hOrd q r hq hr ho).trans (hyOrd hy)⟩
  · have hcoeff : (q - r).coeff q.order ≠ 0 := by
      rw [coeff_sub, conicLaurentCoeffOrder hq, ho, conicLaurentCoeffOrder hr]
      dsimp [q, r]
      simp only [pow_two, leadingCoeff_mul]
      apply sub_ne_zero.mpr
      intro he
      have hyx : x.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hx
      apply haSquare (y.leadingCoeff / x.leadingCoeff)
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hyx)]
      simpa only [pow_two, mul_assoc] using he
    have hle : (q - r).order ≤ q.order := by
      have hh := orderTop_le_of_coeff_ne_zero hcoeff
      rw [conicLaurentOrderTop hne] at hh
      exact_mod_cast hh
    have hge : q.order ≤ (q - r).order := by
      by_contra! hlt
      have hq0 : q.coeff (q - r).order = 0 := coeff_eq_zero_of_lt_order hlt
      have hr0 : r.coeff (q - r).order = 0 := coeff_eq_zero_of_lt_order (ho ▸ hlt)
      have hz := show (q-r).coeff (q-r).order = 0 by rw [coeff_sub, hq0, hr0, sub_zero]
      have hqr : q - r ≠ 0 := hne
      exact leadingCoeff_ne_zero.mpr hqr ((conicLaurentCoeffOrder hqr).symm.trans hz)
    exact ⟨y.order, (le_antisymm hle hge).trans (hyOrd hy)⟩
  · rw [← order_neg, neg_sub, hOrd r q hr hq ho]
    exact ⟨x.order, hxOrd hx⟩

lemma conicLaurent_nopoint {F : Type} [Field F] (a b x y : LaurentSeries F)
    (ha : a ≠ 0) (haUnit : a.order = 0)
    (haSquare : ∀ s : F, s ^ 2 ≠ a.leadingCoeff)
    (hb : b ≠ 0) (hbOdd : ∃ d : ℤ, b.order = 2 * d + 1) :
    y ^ 2 ≠ a * x ^ 2 + b := by
  intro h
  have hd : y ^ 2 - a * x ^ 2 = b := by rw [h]; ring
  obtain ⟨d, hd'⟩ := conicLaurentOrder_even a x y ha haUnit haSquare (hd.symm ▸ hb)
  obtain ⟨e, he⟩ := hbOdd
  rw [hd] at hd'
  omega

end

noncomputable def conicTailPoly (k : ℕ) : ConicPoly k →ₐ[ℂ] RationalFunctionField (k + 1) :=
  (IsScalarTower.toAlgHom ℂ (ConicPoly (k + 1)) _).comp (MvPolynomial.rename Fin.succ)

theorem conicTailPoly_injective (k : ℕ) : Function.Injective (conicTailPoly k) :=
  (IsFractionRing.injective _ _).comp (MvPolynomial.rename_injective _ (Fin.succ_injective k))

noncomputable def conicTail (k : ℕ) : RationalFunctionField k →ₐ[ℂ] RationalFunctionField (k + 1) :=
  IsFractionRing.liftAlgHom (conicTailPoly_injective k)

lemma conicTail_coord {k : ℕ} (i : Fin k) : conicTail k (conicCoord i) = conicCoord i.succ := by
  calc
    conicTail k (conicCoord i) = conicTailPoly k (MvPolynomial.X i) :=
      IsFractionRing.lift_algebraMap (conicTailPoly_injective k) _
    _ = _ := by simp [conicTailPoly, conicCoord]

lemma conicCoord_ne_zero {k : ℕ} (i : Fin k) : conicCoord i ≠ 0 := by
  intro h
  exact MvPolynomial.X_ne_zero i ((IsFractionRing.injective (ConicPoly k)
    (RationalFunctionField k)) (by simpa only [conicCoord, map_zero] using h))

lemma conicHead_transcendental (k : ℕ) :
    letI : Algebra (RationalFunctionField k) (RationalFunctionField (k + 1)) :=
      (conicTail k).toRingHom.toAlgebra
    Transcendental (RationalFunctionField k) (conicCoord (0 : Fin (k + 1))) := by
  let K := RationalFunctionField k
  let L := RationalFunctionField (k + 1)
  let : Algebra K L := (conicTail k).toRingHom.toAlgebra
  change Transcendental K (conicCoord (0 : Fin (k + 1)))
  let s : Set (Fin (k + 1)) := Set.range (Fin.succ : Fin k → Fin (k + 1))
  let E := IntermediateField.adjoin ℂ (conicCoord '' s)
  have hnot : 0 ∉ s := by
    rintro ⟨i, hi⟩
    exact Fin.succ_ne_zero i hi
  have hind : AlgebraicIndependent ℂ (conicCoord (n := k + 1)) :=
    (MvPolynomial.algebraicIndependent_X _ ℂ).map
      (f := IsScalarTower.toAlgHom ℂ (ConicPoly (k + 1)) L)
      ((IsFractionRing.injective _ _).injOn)
  have htr : Transcendental E (conicCoord (0 : Fin (k + 1))) := by
    intro h
    exact (hind.transcendental_adjoin hnot) (IntermediateField.isAlgebraic_adjoin_iff.mp h)
  have hmem (z : K) : conicTail k z ∈ E := by
    obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (ConicPoly k) z
    rw [map_div₀]
    apply E.div_mem <;>
      rw [show ∀ v, conicTail k (algebraMap (ConicPoly k) K v) = conicTailPoly k v
        from IsFractionRing.lift_algebraMap (conicTailPoly_injective k)] <;>
      apply conicPolynomial_mem E (conicTailPoly k) <;>
      intro i <;>
      exact IntermediateField.subset_adjoin ℂ _ ⟨i.succ, ⟨i, rfl⟩, by
        simp [conicCoord, conicTailPoly]⟩
  let g : K →+* E := (conicTail k).toRingHom.codRestrict E.toSubring hmem
  rintro ⟨q, hq, hz⟩
  apply htr
  refine ⟨q.map g, ?_, ?_⟩
  · intro hm
    exact hq ((Polynomial.map_injective g g.injective) (by simpa using hm))
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hz

noncomputable def conicHeadMap (k : ℕ) : RatFunc (RationalFunctionField k) →ₐ[ℂ]
    RationalFunctionField (k + 1) := by
  let K := RationalFunctionField k
  let L := RationalFunctionField (k + 1)
  let : Algebra K L := (conicTail k).toRingHom.toAlgebra
  have : IsScalarTower ℂ K L := IsScalarTower.of_algebraMap_eq fun c => ((conicTail k).commutes c).symm
  exact (IsFractionRing.liftAlgHom (transcendental_iff_injective.mp
    (conicHead_transcendental k))).restrictScalars ℂ

lemma conicHeadMap_X (k : ℕ) : conicHeadMap k RatFunc.X = conicCoord (0 : Fin (k + 1)) := by
  let : Algebra (RationalFunctionField k) (RationalFunctionField (k + 1)) :=
    (conicTail k).toRingHom.toAlgebra
  rw [← RatFunc.algebraMap_X]
  exact (IsFractionRing.lift_algebraMap
    (transcendental_iff_injective.mp (conicHead_transcendental k)) Polynomial.X).trans
      (Polynomial.aeval_X _)

lemma conicHeadMap_C (k : ℕ) (u : RationalFunctionField k) :
    conicHeadMap k (algebraMap (RationalFunctionField k) _ u) = conicTail k u := by
  let K := RationalFunctionField k
  let L := RationalFunctionField (k + 1)
  let : Algebra K L := (conicTail k).toRingHom.toAlgebra
  exact (IsFractionRing.liftAlgHom
    (transcendental_iff_injective.mp (conicHead_transcendental k))).commutes u

noncomputable def conicPencilPoly {k : ℕ} (a b : RationalFunctionField k) :
    Polynomial (RationalFunctionField (k + 1)) :=
  Polynomial.C ((2 * conicCoord (0 : Fin (k + 1)))⁻¹) *
    (Polynomial.X ^ 2 - Polynomial.C
      (conicTail k a * conicCoord (0 : Fin (k + 1)) ^ 2 + conicTail k b))

lemma conicPencilPoly_degree {k : ℕ} (a b : RationalFunctionField k) :
    (conicPencilPoly a b).natDegree = 2 := by
  unfold conicPencilPoly
  rw [Polynomial.natDegree_C_mul (inv_ne_zero (mul_ne_zero (by norm_num) (conicCoord_ne_zero 0))),
    Polynomial.natDegree_sub_eq_left_of_natDegree_lt, Polynomial.natDegree_X_pow]
  rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
  decide

lemma conicPencil_substitution_injective {k : ℕ} (a b : RationalFunctionField k) :
    Function.Injective (Polynomial.aeval (R := RationalFunctionField (k + 1)) (conicPencilPoly a b)) := by
  apply (injective_iff_map_eq_zero _).2
  intro r hr
  change r.comp (conicPencilPoly a b) = 0 at hr
  rcases Polynomial.comp_eq_zero_iff.mp hr with h | ⟨_, h⟩
  · exact h
  · have hdeg := congrArg Polynomial.natDegree h
    rw [conicPencilPoly_degree, Polynomial.natDegree_C] at hdeg
    omega

noncomputable def conicPencilAux {k : ℕ} (a b : RationalFunctionField k) :
    ConicPoly (k + 2) →ₐ[ℂ] Polynomial (RationalFunctionField (k + 1)) :=
  ((Polynomial.aeval (conicPencilPoly a b)).restrictScalars ℂ).comp <|
    (MvPolynomial.aeval (Fin.cases Polynomial.X
      (fun i => Polynomial.C (conicCoord i))))

lemma conicPencilAux_injective {k : ℕ} (a b : RationalFunctionField k) :
    Function.Injective (conicPencilAux a b) := by
  have he (r : ConicPoly (k + 2)) :
      (MvPolynomial.aeval (R := ℂ) (Fin.cases Polynomial.X
        (fun i => Polynomial.C (conicCoord i)))) r =
      ((MvPolynomial.finSuccEquiv ℂ (k + 1)) r).map (algebraMap (ConicPoly (k + 1)) _) := by
    let h : ConicPoly (k + 2) →ₐ[ℂ] Polynomial (RationalFunctionField (k + 1)) :=
      { toRingHom := (Polynomial.mapRingHom (algebraMap (ConicPoly (k + 1)) _)).comp
          (MvPolynomial.finSuccEquiv ℂ (k + 1)).toRingEquiv.toRingHom
        commutes' := by
          intro c
          change Polynomial.map (algebraMap (ConicPoly (k + 1)) _) 
            ((MvPolynomial.finSuccEquiv ℂ (k + 1)) (algebraMap ℂ _ c)) = _
          rw [AlgEquiv.commutes]
          change Polynomial.map (algebraMap (ConicPoly (k + 1)) _)
            (Polynomial.C (algebraMap ℂ (ConicPoly (k + 1)) c)) =
              Polynomial.C (algebraMap ℂ (RationalFunctionField (k + 1)) c)
          rw [Polynomial.map_C, ← IsScalarTower.algebraMap_apply] }
    have heq : MvPolynomial.aeval (Fin.cases Polynomial.X (fun i => Polynomial.C (conicCoord i))) = h := by
      apply MvPolynomial.algHom_ext
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [h, MvPolynomial.finSuccEquiv_X_zero]
      · simp [h, MvPolynomial.finSuccEquiv_X_succ, conicCoord]
    exact DFunLike.congr_fun heq r
  refine (conicPencil_substitution_injective a b).comp (fun r s h => ?_)
  change (MvPolynomial.aeval (R := ℂ) (Fin.cases Polynomial.X
      (fun i => Polynomial.C (conicCoord i)))) r =
    (MvPolynomial.aeval (R := ℂ) (Fin.cases Polynomial.X
      (fun i => Polynomial.C (conicCoord i)))) s at h
  rw [he, he] at h
  exact (MvPolynomial.finSuccEquiv ℂ (k + 1)).injective
    ((Polynomial.map_injective _ (IsFractionRing.injective _ _)) h)

noncomputable def conicPencilChange {k : ℕ} (a b : RationalFunctionField k) :
    ConicPoly (k + 2) →ₐ[ℂ] RationalFunctionField (k + 2) := by
  let K := RationalFunctionField (k + 1)
  let L := RationalFunctionField (k + 2)
  let f := conicTail (k+1)
  letI : Algebra K L := f.toRingHom.toAlgebra
  letI : IsScalarTower ℂ K L := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  exact ((Polynomial.aeval (R := K) (conicCoord (0 : Fin (k+2)) : L)).restrictScalars ℂ).comp
    (conicPencilAux a b)

theorem conicPencilChange_injective {k : ℕ} (a b : RationalFunctionField k) :
    Function.Injective (conicPencilChange a b) := by
  let K := RationalFunctionField (k + 1)
  let L := RationalFunctionField (k + 2)
  letI : Algebra K L := (conicTail (k+1)).toRingHom.toAlgebra
  exact (transcendental_iff_injective.mp (conicHead_transcendental (k+1))).comp
    (conicPencilAux_injective a b)

noncomputable def conicPencilBasePoly {k : ℕ} (a b : RationalFunctionField k) :
    ConicPoly (k + 1) →ₐ[ℂ] RationalFunctionField (k + 2) :=
  (conicPencilChange a b).comp (MvPolynomial.rename (conicSkipX k))

theorem conicPencilBasePoly_injective {k : ℕ} (a b : RationalFunctionField k) :
    Function.Injective (conicPencilBasePoly a b) :=
  (conicPencilChange_injective a b).comp
    (MvPolynomial.rename_injective _ (conicSkipX_injective k))

noncomputable def conicPencil {k : ℕ} (a b : RationalFunctionField k) :
    RationalFunctionField (k + 1) →ₐ[ℂ] RationalFunctionField (k + 2) :=
  IsFractionRing.liftAlgHom (conicPencilBasePoly_injective a b)

theorem conicPencil_coord {k : ℕ} (a b : RationalFunctionField k) (i : Fin (k + 1)) :
    conicPencil a b (conicCoord i) = conicPencilChange a b (MvPolynomial.X (conicSkipX k i)) := by
  calc
    conicPencil a b (conicCoord i) = conicPencilBasePoly a b (MvPolynomial.X i) :=
      IsFractionRing.lift_algebraMap (conicPencilBasePoly_injective a b) _
    _ = _ := by simp [conicPencilBasePoly]

theorem conicPencilChange_X_succ {k : ℕ} (a b : RationalFunctionField k) (i : Fin (k + 1)) :
    conicPencilChange a b (MvPolynomial.X i.succ) = conicCoord i.succ := by
  let K := RationalFunctionField (k + 1)
  let L := RationalFunctionField (k + 2)
  letI : Algebra K L := (conicTail (k+1)).toRingHom.toAlgebra
  have hc (z : RationalFunctionField (k+1)) :
      algebraMap (RationalFunctionField (k+1)) (RationalFunctionField (k+2)) z =
        conicTail (k+1) z := rfl
  simp only [conicPencilChange, conicPencilAux, AlgHom.comp_apply, MvPolynomial.aeval_X,
    Fin.cases_succ, AlgHom.restrictScalars_apply, Polynomial.algebraMap_eq, Polynomial.aeval_C, hc, conicTail_coord]

theorem conicPencilChange_X_zero {k : ℕ} (a b : RationalFunctionField k) :
    conicPencilChange a b (MvPolynomial.X 0) =
      (2 * conicCoord (Fin.succ 0))⁻¹ *
        (conicCoord 0 ^ 2 -
          (conicTail (k + 1) (conicTail k a) * conicCoord (Fin.succ 0) ^ 2 +
            conicTail (k + 1) (conicTail k b))) := by
  let K := RationalFunctionField (k + 1)
  let L := RationalFunctionField (k + 2)
  letI : Algebra K L := (conicTail (k+1)).toRingHom.toAlgebra
  have hc (z : RationalFunctionField (k+1)) :
      algebraMap (RationalFunctionField (k+1)) (RationalFunctionField (k+2)) z =
        conicTail (k+1) z := rfl
  simp only [conicPencilChange, conicPencilAux, AlgHom.comp_apply, MvPolynomial.aeval_X,
    Fin.cases_zero, AlgHom.restrictScalars_apply, Polynomial.aeval_X, conicPencilPoly,
    map_mul, map_sub, map_pow, Polynomial.aeval_C, hc, map_inv₀, map_add, map_ofNat,
    conicTail_coord]

theorem conicPencil_tail {k : ℕ} (a b z : RationalFunctionField k) :
    conicPencil a b (conicTail k z) = conicTail (k + 1) (conicTail k z) := by
  let f := (conicPencil a b).comp (conicTail k)
  let g := (conicTail (k + 1)).comp (conicTail k)
  have heq : f = g := by
    have hp : f.comp (IsScalarTower.toAlgHom ℂ (ConicPoly k) (RationalFunctionField k)) =
        g.comp (IsScalarTower.toAlgHom ℂ (ConicPoly k) (RationalFunctionField k)) := by
      apply MvPolynomial.algHom_ext
      intro i
      change conicPencil a b (conicTail k (conicCoord i)) =
        conicTail (k + 1) (conicTail k (conicCoord i))
      simp only [conicTail_coord, conicPencil_coord, conicSkipX, Fin.cases_succ,
        conicPencilChange_X_succ]
    apply AlgHom.ext
    intro z
    obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (ConicPoly k) z
    simp only [map_div₀]
    congr 1 <;> exact DFunLike.congr_fun hp _
  exact DFunLike.congr_fun heq z

theorem conicPencil_x_transcendental {k : ℕ} (a b : RationalFunctionField k) :
    letI : Algebra (RationalFunctionField (k + 1)) (RationalFunctionField (k + 2)) :=
      (conicPencil a b).toRingHom.toAlgebra
    Transcendental (RationalFunctionField (k + 1)) (conicCoord (n := k + 2) (Fin.succ 0)) := by
  let K := RationalFunctionField (k + 1)
  let L := RationalFunctionField (k + 2)
  let : Algebra K L := (conicPencil a b).toRingHom.toAlgebra
  change Transcendental K (conicCoord (n := k + 2) (Fin.succ 0) : L)
  let c (i : Fin (k + 2)) := conicPencilChange a b (MvPolynomial.X i)
  have hc : AlgebraicIndependent ℂ c :=
    (MvPolynomial.algebraicIndependent_X _ ℂ).map (f := conicPencilChange a b)
      (conicPencilChange_injective a b).injOn
  let s : Set (Fin (k + 2)) := Set.range (conicSkipX k)
  let E := IntermediateField.adjoin ℂ (c '' s)
  have hnot : (Fin.succ (0 : Fin (k + 1))) ∉ s := by
    rintro ⟨i, hi⟩
    induction i using Fin.cases with
    | zero => exact Fin.succ_ne_zero _ hi.symm
    | succ i =>
      change i.succ.succ = Fin.succ 0 at hi
      exact Fin.succ_ne_zero _ (Fin.succ_injective (k + 1) hi)
  have htr : Transcendental E (conicCoord (n := k + 2) (Fin.succ 0)) := by
    rw [← conicPencilChange_X_succ a b]
    intro h
    exact (hc.transcendental_adjoin hnot) (IntermediateField.isAlgebraic_adjoin_iff.mp h)
  have hmem (z : K) : conicPencil a b z ∈ E := by
    obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (ConicPoly (k + 1)) z
    rw [map_div₀]
    apply E.div_mem <;>
      rw [show ∀ v, conicPencil a b (algebraMap (ConicPoly (k + 1)) K v) =
          conicPencilBasePoly a b v from IsFractionRing.lift_algebraMap
            (conicPencilBasePoly_injective a b)] <;>
      apply conicPolynomial_mem E (conicPencilBasePoly a b) <;>
      intro i <;>
      exact IntermediateField.subset_adjoin ℂ _ ⟨conicSkipX k i, ⟨i, rfl⟩, by
        simp [c, conicPencilBasePoly]⟩
  let g : K →+* E := (conicPencil a b).toRingHom.codRestrict E.toSubring hmem
  rintro ⟨q, hq, hz⟩
  apply htr
  refine ⟨q.map g, ?_, ?_⟩
  · intro hm
    exact hq ((Polynomial.map_injective g g.injective) (by simpa using hm))
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hz


theorem conicPencilDelta_ne_zero {k : ℕ} {a b : RationalFunctionField k} (ha : a ≠ 0) :
    conicTail k b - conicCoord (0 : Fin (k + 1)) ^ 2 / conicTail k a ≠ 0 := by
  intro h
  have ht := conicHead_transcendental k
  let : Algebra (RationalFunctionField k) (RationalFunctionField (k + 1)) :=
    (conicTail k).toRingHom.toAlgebra
  apply ht
  refine ⟨Polynomial.X ^ 2 - Polynomial.C (a * b), ?_, ?_⟩
  · intro he
    have hh := congrArg (fun p : Polynomial (RationalFunctionField k) => p.coeff 2) he
    simpa using hh
  · have he := (div_eq_iff ((map_ne_zero (conicTail k)).2 ha)).mp (sub_eq_zero.mp h).symm
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    change conicCoord (0 : Fin (k + 1)) ^ 2 - conicTail k (a * b) = 0
    rw [map_mul]
    exact sub_eq_zero.mpr (he.trans (mul_comm _ _))

theorem conicTranscendental_add_constant {K L : Type} [Field K] [Field L] [Algebra K L]
    {x : L} (hx : Transcendental K x) (t : K) :
    Transcendental K (x + algebraMap K L t) := by
  rintro ⟨q, hq, hz⟩
  apply hx
  refine ⟨q.comp (Polynomial.X + Polynomial.C t), ?_, ?_⟩
  · intro h
    rcases Polynomial.comp_eq_zero_iff.mp h with h | ⟨c, h⟩
    · exact hq h
    · have h' := congrArg (fun p : Polynomial K => p.coeff 1) h
      simpa using h'
  · rw [Polynomial.aeval_comp, map_add, Polynomial.aeval_X, Polynomial.aeval_C]
    exact hz

theorem conicPencil_relation {k : ℕ} {a b : RationalFunctionField k} (ha : a ≠ 0) :
    let f := conicPencil a b
    let A := conicTail k a
    let t := conicCoord (0 : Fin (k + 1))
    (conicCoord (0 : Fin (k + 2))) ^ 2 =
      f A * (conicCoord (Fin.succ 0 : Fin (k + 2)) + f (t / A)) ^ 2 +
        f (conicTail k b - t ^ 2 / A) := by
  dsimp only
  rw [map_div₀, map_sub, map_div₀, map_pow, conicPencil_tail, conicPencil_tail,
    conicPencil_coord, conicSkipX, Fin.cases_zero, conicPencilChange_X_zero]
  have hA := (map_ne_zero (conicTail (k + 1))).2 ((map_ne_zero (conicTail k)).2 ha)
  have hx := conicCoord_ne_zero (Fin.succ 0 : Fin (k + 2))
  field_simp
  ring

set_option maxHeartbeats 850000 in
theorem conicPencil_witness {k : ℕ} {a b : RationalFunctionField k} (ha : a ≠ 0) :
    letI : Algebra (RationalFunctionField (k + 1)) (RationalFunctionField (k + 2)) :=
      (conicPencil a b).toRingHom.toAlgebra
    ∃ x y : RationalFunctionField (k + 2),
      y ^ 2 = conicPencil a b (conicTail k a) * x ^ 2 +
        conicPencil a b (conicTail k b - conicCoord 0 ^ 2 / conicTail k a) ∧
      Transcendental (RationalFunctionField (k + 1)) x ∧
      IntermediateField.adjoin (RationalFunctionField (k + 1)) {x,y} = ⊤ := by
  let K := RationalFunctionField (k + 1)
  let L := RationalFunctionField (k + 2)
  let f := conicPencil a b
  let : Algebra K L := f.toRingHom.toAlgebra
  have : IsScalarTower ℂ K L :=
    IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  let A := conicTail k a
  let delta := conicTail k b - conicCoord (0 : Fin (k + 1)) ^ 2 / A
  let v : K := conicCoord (0 : Fin (k + 1)) / A
  let x : L := conicCoord (Fin.succ 0) + f v
  let y : L := conicCoord 0
  change ∃ x y : L, y ^ 2 = f A * x ^ 2 + f delta ∧ Transcendental K x ∧
    IntermediateField.adjoin K {x,y} = ⊤
  refine ⟨x, y, conicPencil_relation (b := b) ha,
    conicTranscendental_add_constant (conicPencil_x_transcendental a b) v, ?_⟩
  let E := IntermediateField.adjoin K ({x, y} : Set L)
  have hX (i : Fin (k + 2)) : conicCoord i ∈ E := by
    induction i using Fin.cases with
    | zero => exact IntermediateField.subset_adjoin K _ (Set.mem_insert_of_mem _ rfl)
    | succ i =>
      induction i using Fin.cases with
      | zero =>
        rw [show conicCoord (Fin.succ 0 : Fin (k + 2)) = x - f v by dsimp [x]; ring]
        exact E.sub_mem (IntermediateField.subset_adjoin K _ (Set.mem_insert _ _))
          (E.algebraMap_mem v)
      | succ i =>
        have hi : algebraMap K L (conicTail k (conicCoord i)) ∈ E :=
          E.algebraMap_mem (conicTail k (conicCoord i))
        change conicPencil a b (conicTail k (conicCoord i)) ∈ E at hi
        rwa [conicPencil_tail, conicTail_coord, conicTail_coord] at hi
  apply top_unique
  intro z _
  obtain ⟨q, r, -, rfl⟩ := IsFractionRing.div_surjective (ConicPoly (k + 2)) z
  apply E.div_mem <;>
    exact conicPolynomial_mem E (IsScalarTower.toAlgHom ℂ (ConicPoly (k + 2)) L) hX _


theorem conicPencil_hasGenericConic {k : ℕ} {a b : RationalFunctionField k} (ha : a ≠ 0) :
    HasGenericConic (conicPencil a b) := by
  let K := RationalFunctionField (k+1)
  let L := RationalFunctionField (k+2)
  letI : Algebra K L := (conicPencil a b).toRingHom.toAlgebra
  change ∃ a' b' : K, ∃ x y : L, a' ≠ 0 ∧ b' ≠ 0 ∧
    y^2 = conicPencil a b a' * x^2 + conicPencil a b b' ∧
    Transcendental K x ∧ IntermediateField.adjoin K {x,y} = ⊤
  obtain ⟨x,y,h,ht,hg⟩ := conicPencil_witness (b := b) ha
  exact ⟨conicTail k a, conicTail k b - conicCoord 0 ^ 2 / conicTail k a, x, y,
    (map_ne_zero (conicTail k)).2 ha, conicPencilDelta_ne_zero (b := b) ha, h, ht, hg⟩

noncomputable def conicPencilBundle {k : ℕ} {a b : RationalFunctionField k} (ha : a ≠ 0) :
    RationalConicBundle (k + 1) :=
  ⟨conicPencil a b, conicPencil_hasGenericConic ha⟩

end OMA
namespace OMA

open HahnSeries

noncomputable def conicSqrtCoeff {F : Type} [Field F] (p : PowerSeries F) (r : F) (n : ℕ) : F :=
  if hn : n = 0 then r
  else (PowerSeries.coeff n p - ∑ i : Fin (n - 1),
    conicSqrtCoeff p r (i.val + 1) * conicSqrtCoeff p r (n - (i.val + 1))) / (2 * r)
termination_by n
decreasing_by all_goals have hi := i.isLt; omega

theorem conicPowerSeriesSquare {F : Type} [Field F] [CharZero F]
    (p : PowerSeries F) (r : F) (hr : r ≠ 0) (h : r ^ 2 = PowerSeries.coeff 0 p) :
    ∃ q : PowerSeries F, q ^ 2 = p := by
  let a := conicSqrtCoeff p r
  let q := PowerSeries.mk a
  have ha0 : a 0 = r := by rw [show a 0 = _ from conicSqrtCoeff.eq_def p r 0]; rfl
  refine ⟨q, ?_⟩
  ext n
  rw [pow_two, PowerSeries.coeff_mul]
  simp only [q, PowerSeries.coeff_mk]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a i * a j)]
  cases n with
  | zero => simpa [ha0, pow_two] using h
  | succ n =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have ha : a (n + 1) =
        (PowerSeries.coeff (n + 1) p -
          ∑ i : Fin n, a (i.val + 1) * a (n + 1 - (i.val + 1))) / (2 * r) := by
      rw [show a (n + 1) = _ from conicSqrtCoeff.eq_def p r (n + 1)]
      simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
      rfl
    simp only [Nat.sub_self, Nat.sub_zero, ha0]
    rw [← Fin.sum_univ_eq_sum_range]
    have hne : 2 * r ≠ 0 := mul_ne_zero (by norm_num) hr
    have hh := (eq_div_iff hne).mp ha
    linear_combination hh

theorem conicLaurentSquare_unit {F : Type} [Field F] [CharZero F] (p : LaurentSeries F)
    (hp : p ≠ 0) (h0 : p.order = 0) (r : F) (hr : r ^ 2 = p.leadingCoeff) :
    ∃ q : LaurentSeries F, q ^ 2 = p := by
  have hne : r ≠ 0 := by
    intro he
    exact (leadingCoeff_ne_zero.mpr hp) (by simp [← hr, he])
  have he : (↑p.powerSeriesPart : LaurentSeries F) = p := by
    simpa [h0] using LaurentSeries.single_order_mul_powerSeriesPart p
  have hc : PowerSeries.coeff 0 p.powerSeriesPart = p.leadingCoeff := by
    rw [← conicLaurentCoeffOrder hp, h0, ← LaurentSeries.coeff_coe_powerSeries, he]
    rfl
  obtain ⟨q, hq⟩ := conicPowerSeriesSquare p.powerSeriesPart r hne (hr.trans hc.symm)
  exact ⟨(q : LaurentSeries F), by
    change (algebraMap (PowerSeries F) (LaurentSeries F) q) ^ 2 = p
    rw [← map_pow, hq]
    exact he⟩

theorem conicLaurentOrder_single {F : Type} [Field F] (i : ℤ) {r : F} (hr : r ≠ 0) :
    ((HahnSeries.single i r : LaurentSeries F)).order = i := by
  exact order_single hr

theorem conicLaurentLeading_single {F : Type} [Field F] (i : ℤ) {r : F} (hr : r ≠ 0) :
    ((HahnSeries.single i r : LaurentSeries F)).leadingCoeff = r := by
  have hs : single i r ≠ (0 : LaurentSeries F) := by simpa using hr
  rw [← conicLaurentCoeffOrder hs, conicLaurentOrder_single i hr, coeff_single_same]

theorem conicLaurentSquare_even {F : Type} [Field F] [CharZero F] (p : LaurentSeries F)
    (hp : p ≠ 0) (m : ℤ) (hm : p.order = 2 * m) (r : F) (hr : r ^ 2 = p.leadingCoeff) :
    ∃ q : LaurentSeries F, q ^ 2 = p := by
  let s : LaurentSeries F := single (-(2 * m)) 1
  have hs : s ≠ 0 := by simp [s]
  have ho : (s * p).order = 0 := by
    rw [order_mul hs hp, conicLaurentOrder_single _ one_ne_zero, hm]
    omega
  have hlead : r ^ 2 = (s * p).leadingCoeff := by
    rw [leadingCoeff_mul, conicLaurentLeading_single _ one_ne_zero, one_mul, hr]
  obtain ⟨q, hq⟩ := conicLaurentSquare_unit (s * p) (mul_ne_zero hs hp) ho r hlead
  refine ⟨single m 1 * q, ?_⟩
  rw [mul_pow, pow_two (single m (1 : F)), single_mul_single, mul_one, hq, ← mul_assoc]
  dsimp only [s]
  rw [single_mul_single, mul_one]
  rw [show m + m + -(2 * m) = 0 by omega]
  simp

theorem conicLaurentNormLead {F : Type} [Field F] (a b x y : LaurentSeries F)
    (ha : a ≠ 0) (hao : a.order = 0) (hans : ∀ r : F, r ^ 2 ≠ a.leadingCoeff)
    (hb : b ≠ 0) (hxy : y ^ 2 - a * x ^ 2 = b) :
    ∃ u v : F, v ^ 2 - a.leadingCoeff * u ^ 2 = b.leadingCoeff := by
  by_cases hx : x = 0
  · refine ⟨0, y.leadingCoeff, ?_⟩
    simpa [hx, pow_two, leadingCoeff_mul] using congrArg leadingCoeff hxy
  by_cases hy : y = 0
  · refine ⟨x.leadingCoeff, 0, ?_⟩
    simpa [hy, pow_two, leadingCoeff_mul, leadingCoeff_neg] using congrArg leadingCoeff hxy
  let p := y ^ 2
  let q := a * x ^ 2
  have hp : p ≠ 0 := pow_ne_zero _ hy
  have hq : q ≠ 0 := mul_ne_zero ha (pow_ne_zero _ hx)
  change p - q = b at hxy
  have hv : q.leadingCoeff = a.leadingCoeff * x.leadingCoeff ^ 2 := by
    simp [q, pow_two, leadingCoeff_mul]
  have hw : p.leadingCoeff = y.leadingCoeff ^ 2 := by simp [p, pow_two, leadingCoeff_mul]
  have he (z w : LaurentSeries F) (hz : z ≠ 0) (hw : w ≠ 0) (hzw : z.order < w.order) :
      (z - w).leadingCoeff = z.leadingCoeff := by
    have ho : z.orderTop < (-w).orderTop := by
      rw [orderTop_neg, conicLaurentOrderTop hz, conicLaurentOrderTop hw]
      exact_mod_cast hzw
    have hn : z - w ≠ 0 := sub_ne_zero.mpr fun h => (ne_of_lt hzw) (congrArg order h)
    have horder := orderTop_add_eq_left ho
    rw [← sub_eq_add_neg, conicLaurentOrderTop hn, conicLaurentOrderTop hz] at horder
    rw [← conicLaurentCoeffOrder hn, show (z-w).order = z.order by exact_mod_cast horder,
      coeff_sub, coeff_eq_zero_of_lt_order hzw, sub_zero, conicLaurentCoeffOrder hz]
  rcases lt_trichotomy p.order q.order with ho | ho | ho
  · refine ⟨0, y.leadingCoeff, ?_⟩
    rw [← hxy, he p q hp hq ho, hw]
    simp
  · have hn : (p - q).coeff p.order ≠ 0 := by
      rw [coeff_sub, conicLaurentCoeffOrder hp, ho, conicLaurentCoeffOrder hq, hw, hv]
      intro h
      apply hans (y.leadingCoeff / x.leadingCoeff)
      rw [div_pow, div_eq_iff (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hx))]
      exact sub_eq_zero.mp h
    have hl : (p - q).orderTop ≤ (p.order : WithTop ℤ) := orderTop_le_of_coeff_ne_zero hn
    have hg : (p.order : WithTop ℤ) ≤ (p-q).orderTop := by
      apply le_trans _ (show p.orderTop ⊓ q.orderTop ≤ _ from min_orderTop_le_orderTop_sub)
      rw [conicLaurentOrderTop hp, conicLaurentOrderTop hq, ← ho, min_self]
    have hd : (p-q).order = p.order := by
      have hh := le_antisymm hl hg
      rw [hxy, conicLaurentOrderTop hb] at hh
      rw [hxy]
      exact_mod_cast hh
    refine ⟨x.leadingCoeff, y.leadingCoeff, ?_⟩
    have hne : p-q ≠ 0 := by rwa [hxy]
    rw [← hxy, ← conicLaurentCoeffOrder hne, hd, coeff_sub,
      conicLaurentCoeffOrder hp, ho, conicLaurentCoeffOrder hq, hw, hv]
  · refine ⟨x.leadingCoeff, 0, ?_⟩
    have hl := leadingCoeff_neg (x := p-q)
    rw [neg_sub, he q p hq hp ho, hv, hxy] at hl
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_sub]
    linear_combination -hl

end OMA

namespace OMA

open Polynomial HahnSeries

def conicLaurentBound {F : Type} [Field F] (i : ℤ) (s : LaurentSeries F) : Prop :=
  (i : WithTop ℤ) ≤ s.orderTop

theorem conicLaurentBound_iff {F : Type} [Field F] (i : ℤ) (s : LaurentSeries F) :
    conicLaurentBound i s ↔ s = 0 ∨ i ≤ s.order := by
  by_cases hs : s = 0
  · simp [conicLaurentBound, hs]
  · simp [conicLaurentBound, conicLaurentOrderTop hs, hs]

theorem conicLaurentBound_add {F : Type} [Field F] {i : ℤ} {s t : LaurentSeries F}
    (hs : conicLaurentBound i s) (ht : conicLaurentBound i t) :
    conicLaurentBound i (s + t) :=
  (le_min hs ht).trans min_orderTop_le_orderTop_add

theorem conicLaurentBound_sub {F : Type} [Field F] {i : ℤ} {s t : LaurentSeries F}
    (hs : conicLaurentBound i s) (ht : conicLaurentBound i t) :
    conicLaurentBound i (s - t) :=
  (le_min hs ht).trans min_orderTop_le_orderTop_sub

theorem conicLaurentBound_mul {F : Type} [Field F] {i j : ℤ} {s t : LaurentSeries F}
    (hs : conicLaurentBound i s) (ht : conicLaurentBound j t) :
    conicLaurentBound (i + j) (s * t) := by
  change ((i + j : ℤ) : WithTop ℤ) ≤ (s * t).orderTop
  rw [orderTop_mul, WithTop.coe_add]
  exact add_le_add hs ht

theorem conicLaurentBound_pow {F : Type} [Field F] {s : LaurentSeries F} (h : conicLaurentBound 0 s)
    (n : ℕ) : conicLaurentBound 0 (s ^ n) := by
  induction n with
  | zero => simp [conicLaurentBound, orderTop_one]
  | succ n ih =>
    rw [pow_succ]
    simpa only [add_zero] using conicLaurentBound_mul ih h

theorem conicLaurent_C {F : Type} [Field F] (x : F) :
    (algebraMap F (LaurentSeries F) x) = single 0 x := by rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply]

theorem conicLaurentBound_C {F : Type} [Field F] (x : F) :
    conicLaurentBound 0 (algebraMap F (LaurentSeries F) x) := by
  rw [conicLaurent_C, conicLaurentBound_iff]
  by_cases h : x = 0
  · exact Or.inl (by simp [h])
  · exact Or.inr (by rw [order_single h])

theorem conicLaurentEval_regular {F : Type} [Field F] (p : Polynomial F)
    {s : LaurentSeries F} (hs : conicLaurentBound 0 s) :
    conicLaurentBound 0 (aeval s p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [map_add] using conicLaurentBound_add hp hq
  | monomial n r =>
    rw [Polynomial.aeval_monomial]
    simpa only [add_zero] using (conicLaurentBound_mul
      (conicLaurentBound_C r) (conicLaurentBound_pow hs n))

theorem conicLaurent_add_constant {F : Type} [Field F] {r : F} (hr : r ≠ 0)
    {s : LaurentSeries F} (hs : conicLaurentBound 1 s) :
    (algebraMap F (LaurentSeries F) r + s).order = 0 ∧
      (algebraMap F (LaurentSeries F) r + s).leadingCoeff = r := by
  let c : LaurentSeries F := algebraMap F (LaurentSeries F) r
  have hc : c ≠ 0 := (map_ne_zero (algebraMap F (LaurentSeries F))).2 hr
  have hco : c.orderTop = (0 : ℤ) := by dsimp only [c]; rw [conicLaurent_C, orderTop_single hr]
  have ho : (c+s).orderTop = (0 : ℤ) := by
    rw [orderTop_add_eq_left (show c.orderTop < s.orderTop by
      rw [hco]
      exact lt_of_lt_of_le (by norm_num) hs), hco]
  have hn : c+s ≠ 0 := by
    intro he
    rw [he, orderTop_zero] at ho
    exact WithTop.top_ne_coe ho
  have h' : (c+s).order = 0 := by
    rw [conicLaurentOrderTop hn] at ho
    exact_mod_cast ho
  refine ⟨h', ?_⟩
  rw [← conicLaurentCoeffOrder hn, h', HahnSeries.coeff_add, coeff_eq_zero_of_lt_orderTop
    (lt_of_lt_of_le (show ((0 : ℤ) : WithTop ℤ) < (1 : ℤ) by norm_num) hs)]
  simp [c, conicLaurent_C, coeff_single_same]

theorem conicLaurentEval_at {F : Type} [Field F] (p : Polynomial F)
    (r : F) {s : LaurentSeries F} (hs : conicLaurentBound 1 s) :
    let w : LaurentSeries F := algebraMap F _ r + s
    (p.eval r = 0 → conicLaurentBound 1 (aeval w p)) ∧
    (p.eval r ≠ 0 → (aeval w p).order = 0 ∧ (aeval w p).leadingCoeff = p.eval r) := by
  let w : LaurentSeries F := algebraMap F _ r + s
  change (p.eval r = 0 → conicLaurentBound 1 (aeval w p)) ∧
    (p.eval r ≠ 0 → (aeval w p).order = 0 ∧ (aeval w p).leadingCoeff = p.eval r)
  have hw : conicLaurentBound 0 w := conicLaurentBound_add (conicLaurentBound_C r)
    (le_trans (by norm_num : ((0 : ℤ) : WithTop ℤ) ≤ (1 : ℤ)) hs)
  have hd : (X - Polynomial.C r) ∣ p - Polynomial.C (p.eval r) := by
    apply dvd_iff_isRoot.mpr
    simp [IsRoot]
  obtain ⟨q, hq⟩ := hd
  have he : aeval w p = algebraMap F _ (p.eval r) + s * aeval w q := by
    have hh := congrArg (aeval w) hq
    simp only [map_sub, aeval_C, map_mul, aeval_X] at hh
    dsimp [w] at hh
    linear_combination hh
  have hb : conicLaurentBound 1 (s * aeval w q) := by
    simpa only [add_zero] using conicLaurentBound_mul hs (conicLaurentEval_regular q hw)
  constructor
  · intro hn
    simpa [he, hn] using hb
  · intro hn
    rw [he]
    exact conicLaurent_add_constant hn hb

theorem conicLaurentMonomialCoeff {F : Type} [Field F] (i : ℤ) (hi : i ≠ 0)
    (p : Polynomial F) (j : ℕ) :
    (aeval (single i (1 : F)) p : LaurentSeries F).coeff (i * j) = p.coeff j := by
  have hp (n : ℕ) : (single i (1 : F) : LaurentSeries F) ^ n = single (i * n) 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, single_mul_single]
      simp [mul_add]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n r =>
    rw [aeval_monomial, hp, conicLaurent_C, single_mul_single, zero_add, mul_one]
    rw [coeff_monomial, coeff_single]
    simp [hi, eq_comm]

theorem conicLaurentMonomialTranscendental {F : Type} [Field F] (i : ℤ) (hi : i ≠ 0) :
    Transcendental F (single i (1 : F) : LaurentSeries F) := by
  rintro ⟨p, hp, he⟩
  apply hp
  apply Polynomial.ext
  intro j
  rw [← conicLaurentMonomialCoeff i hi p j, he]
  rfl

def conicLaurentDouble : ℤ →+ ℤ where
  toFun x := 2 * x
  map_zero' := by norm_num
  map_add' x y := by ring

theorem conicLaurentDouble_le (a b : ℤ) :
    conicLaurentDouble a ≤ conicLaurentDouble b ↔ a ≤ b := by
  change 2*a ≤ 2*b ↔ a ≤ b
  omega

noncomputable def conicLaurentRamify (F : Type) [Field F] : LaurentSeries F →+* LaurentSeries F :=
  embDomainRingHom conicLaurentDouble
    (OrderEmbedding.ofMapLEIff conicLaurentDouble conicLaurentDouble_le).injective conicLaurentDouble_le

theorem conicLaurentRamify_apply {F : Type} [Field F] (x : LaurentSeries F) :
    conicLaurentRamify F x =
      x.embDomain (OrderEmbedding.ofMapLEIff conicLaurentDouble conicLaurentDouble_le) := rfl

theorem conicLaurentRamify_data {F : Type} [Field F] (x : LaurentSeries F) (hx : x ≠ 0) :
    (conicLaurentRamify F x).order = 2 * x.order ∧
    (conicLaurentRamify F x).leadingCoeff = x.leadingCoeff := by
  have hn := (map_ne_zero (conicLaurentRamify F)).2 hx
  have h : (conicLaurentRamify F x).orderTop = ((2 * x.order : ℤ) : WithTop ℤ) := by
    rw [conicLaurentRamify_apply, orderTop_embDomain, conicLaurentOrderTop hx]
    rfl
  rw [conicLaurentOrderTop hn] at h
  have hh : (conicLaurentRamify F x).order = 2 * x.order := by exact_mod_cast h
  refine ⟨hh, ?_⟩
  rw [← conicLaurentCoeffOrder hn, ← conicLaurentCoeffOrder hx, hh, conicLaurentRamify_apply]
  exact embDomain_coeff

theorem conicLaurent_order_inv {F : Type} [Field F] {s : LaurentSeries F} (hs : s ≠ 0) :
    (s⁻¹).order = -s.order := by
  have h := order_mul hs (inv_ne_zero hs)
  rw [mul_inv_cancel₀ hs, order_one] at h
  omega

theorem conicLaurent_leading_inv {F : Type} [Field F] {s : LaurentSeries F} (hs : s ≠ 0) :
    (s⁻¹).leadingCoeff = s.leadingCoeff⁻¹ := by
  have h : s.leadingCoeff * (s⁻¹).leadingCoeff = 1 := by
    rw [← HahnSeries.leadingCoeff_mul, mul_inv_cancel₀ hs]
    simp
  apply mul_left_cancel₀ (HahnSeries.leadingCoeff_ne_zero.mpr hs)
  rw [h, mul_inv_cancel₀ (HahnSeries.leadingCoeff_ne_zero.mpr hs)]

theorem conicLaurentOrderSub_pos {F : Type} [Field F]
    {p q : LaurentSeries F} (hp : p ≠ 0) (hq : q ≠ 0) (h : p.order < q.order) :
    (p - q).order = p.order ∧ (p-q).leadingCoeff = p.leadingCoeff := by
  have hs : p.orderTop < (-q).orderTop := by
    rw [orderTop_neg, conicLaurentOrderTop hp, conicLaurentOrderTop hq]
    exact_mod_cast h
  have hn : p-q ≠ 0 := sub_ne_zero.mpr fun he => (ne_of_lt h) (congrArg order he)
  have he := orderTop_add_eq_left hs
  rw [← sub_eq_add_neg, conicLaurentOrderTop hn, conicLaurentOrderTop hp] at he
  have hl : (p-q).order = p.order := by exact_mod_cast he
  exact ⟨hl, by rw [← conicLaurentCoeffOrder hn, hl, HahnSeries.coeff_sub,
    coeff_eq_zero_of_lt_order h, sub_zero, conicLaurentCoeffOrder hp]⟩

theorem conicLaurentRamify_point {F : Type} [Field F] [CharZero F] (a b : LaurentSeries F)
    (ha : a ≠ 0) (hao : a.order = 0) (han : ∀ r : F, r ^ 2 ≠ a.leadingCoeff)
    (hb : b ≠ 0)
    (hbase : ∀ x y : LaurentSeries F, y ^ 2 ≠ a * x ^ 2 + b)
    (hpt : ∃ x y : LaurentSeries F,
      y ^ 2 = conicLaurentRamify F a * x ^ 2 + conicLaurentRamify F b) :
    ∃ e : ℤ, b.order = 2 * e + 1 := by
  by_contra! h
  have he : b.order = 2 * (b.order / 2) := by have hh := h (b.order / 2); omega
  obtain ⟨x, y, hxy⟩ := hpt
  have ha' := (map_ne_zero (conicLaurentRamify F)).2 ha
  have hb' := (map_ne_zero (conicLaurentRamify F)).2 hb
  have hda := conicLaurentRamify_data a ha
  have hdb := conicLaurentRamify_data b hb
  have hn := conicLaurentNormLead _ _ x y ha' (by simp [hda.1, hao])
    (by simpa only [hda.2] using han) hb' (by rw [hxy]; ring)
  rw [hda.2, hdb.2] at hn
  obtain ⟨u, v, huv⟩ := hn
  let z : LaurentSeries F := algebraMap F _ v ^ 2 - a * algebraMap F _ u ^ 2
  have hz : z.coeff 0 = b.leadingCoeff := by
    have hcoeff : (a * algebraMap F (LaurentSeries F) u ^ 2).coeff 0 =
        a.leadingCoeff * u ^ 2 := by
      rw [← map_pow, conicLaurent_C, mul_comm, coeff_single_zero_mul,
        ← hao, conicLaurentCoeffOrder ha, mul_comm]
    have hvv : ((algebraMap F (LaurentSeries F) v)^2).coeff 0 = v^2 := by
      rw [← map_pow, conicLaurent_C, coeff_single_same]
    exact (HahnSeries.coeff_sub.trans (by rw [hcoeff, hvv, huv]))
  have hzn : z ≠ 0 := fun h => (HahnSeries.leadingCoeff_ne_zero.mpr hb) (by simpa [h] using hz.symm)
  have hzo : z.order = 0 := by
    apply le_antisymm (order_le_of_coeff_ne_zero (hz ▸ HahnSeries.leadingCoeff_ne_zero.mpr hb)) _
    have ha₀ : conicLaurentBound 0 a := (conicLaurentBound_iff _ _).mpr (Or.inr hao.ge)
    have hu₀ : conicLaurentBound 0 (a * algebraMap F (LaurentSeries F) u ^ 2) := by
      simpa only [add_zero] using (conicLaurentBound_mul ha₀
        (conicLaurentBound_pow (conicLaurentBound_C u) 2))
    have hreg := conicLaurentBound_sub (conicLaurentBound_pow (conicLaurentBound_C v) 2) hu₀
    exact ((conicLaurentBound_iff _ _).mp hreg).resolve_left hzn
  have hzl : z.leadingCoeff = b.leadingCoeff := by
    rw [← conicLaurentCoeffOrder hzn, hzo, hz]
  have horder : (b/z).order = 2 * (b.order / 2) := by
    rw [div_eq_mul_inv, order_mul hb (inv_ne_zero hzn), conicLaurent_order_inv hzn, hzo, neg_zero, add_zero]
    exact he
  have hlead : (1 : F) ^ 2 = (b/z).leadingCoeff := by
    rw [div_eq_mul_inv, HahnSeries.leadingCoeff_mul, conicLaurent_leading_inv hzn, hzl, one_pow]
    exact (mul_inv_cancel₀ (HahnSeries.leadingCoeff_ne_zero.mpr hb)).symm
  obtain ⟨q, hq⟩ := conicLaurentSquare_even (b/z) (div_ne_zero hb hzn) _ horder 1 hlead
  apply hbase (q * algebraMap F _ u) (q * algebraMap F _ v)
  have hh : q ^ 2 * z = b := (eq_div_iff hzn).mp hq
  dsimp only [z] at hh
  linear_combination hh

end OMA

namespace OMA

open HahnSeries

theorem conicLaurent_determinant_residue {F : Type} [Field F] {a b t : LaurentSeries F}
    (ha : a ≠ 0) (hb : b ≠ 0) (ht : t ≠ 0) (hδ : b - t^2/a ≠ 0)
    (hao : a.order = 0) (hbo : b.order = 0)
    (hodd : ∃ m : ℤ, (b - t^2/a).order = 2*m+1) :
    t.order = 0 ∧ b.leadingCoeff = t.leadingCoeff^2/a.leadingCoeff := by
  obtain ⟨m,hm⟩ := hodd
  let q := t^2/a
  let δ := b-q
  have hq : q ≠ 0 := div_ne_zero (pow_ne_zero _ ht) ha
  have hqo : q.order = 2 * t.order := by
    dsimp only [q]
    rw [div_eq_mul_inv, order_mul (pow_ne_zero _ ht) (inv_ne_zero ha), pow_two,
      order_mul ht ht, conicLaurent_order_inv ha, hao]
    omega
  have hto : t.order = 0 := by
    rcases lt_trichotomy t.order 0 with h | h | h
    · have hlt : q.order < b.order := by omega
      have hd := (conicLaurentOrderSub_pos hq hb hlt).1
      have hh : δ.order = q.order := by
        rw [← order_neg, show -δ = q-b by simp [δ], hd]
      change δ.order = _ at hm
      omega
    · exact h
    · have hlt : b.order < q.order := by omega
      have hh : δ.order = b.order := (conicLaurentOrderSub_pos hb hq hlt).1
      change δ.order = _ at hm
      omega
  have hq0 : q.order = 0 := by omega
  have hb₀ : conicLaurentBound 0 b := (conicLaurentBound_iff _ _).mpr (Or.inr hbo.ge)
  have hq₀ : conicLaurentBound 0 q := (conicLaurentBound_iff _ _).mpr (Or.inr hq0.ge)
  have hd₀ := ((conicLaurentBound_iff 0 δ).mp (conicLaurentBound_sub hb₀ hq₀)).resolve_left hδ
  have hdpos : 0 < δ.order := by
    change δ.order = _ at hm
    omega
  have he := coeff_eq_zero_of_lt_order hdpos
  have hbc : b.coeff 0 = b.leadingCoeff := by rw [← hbo, conicLaurentCoeffOrder hb]
  have hqc : q.coeff 0 = q.leadingCoeff := by rw [← hq0, conicLaurentCoeffOrder hq]
  change (b-q).coeff 0 = 0 at he
  rw [coeff_sub,hbc,hqc,sub_eq_zero] at he
  refine ⟨hto,?_⟩
  simpa only [q, div_eq_mul_inv, pow_two, leadingCoeff_mul, conicLaurent_leading_inv ha] using he

end OMA

namespace OMA

open Polynomial

noncomputable def conicRatEval {F E : Type} [Field F] [Field E] [Algebra F E]
    {x : E} (hx : Transcendental F x) : RatFunc F →ₐ[F] E :=
  IsFractionRing.liftAlgHom (transcendental_iff_injective.mp hx)

theorem conicRatEval_X {F E : Type} [Field F] [Field E] [Algebra F E]
    {x : E} (hx : Transcendental F x) : conicRatEval hx RatFunc.X = x := by
  rw [← RatFunc.algebraMap_X]
  exact (IsFractionRing.lift_algebraMap (transcendental_iff_injective.mp hx) X).trans
    (Polynomial.aeval_X _)

theorem conicHeadMap_surjective (k : ℕ) : Function.Surjective (conicHeadMap k) := by
  let K := RationalFunctionField k
  let L := RationalFunctionField (k + 1)
  letI : Field (RatFunc K) := inferInstance
  let g : RatFunc K →ₐ[ℂ] L := conicHeadMap k
  let E := g.fieldRange
  have hx (i : Fin (k + 1)) : conicCoord i ∈ E := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨RatFunc.X, conicHeadMap_X k⟩
    · exact ⟨algebraMap K (RatFunc K) (conicCoord j),
        (conicHeadMap_C k _).trans (conicTail_coord j)⟩
  intro z
  show z ∈ E
  obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (ConicPoly (k + 1)) z
  apply E.div_mem <;>
    exact conicPolynomial_mem E (IsScalarTower.toAlgHom ℂ (ConicPoly (k + 1)) L) hx _

noncomputable def conicHeadEquiv (k : ℕ) : RatFunc (RationalFunctionField k) ≃ₐ[ℂ]
    RationalFunctionField (k + 1) := by
  let K := RationalFunctionField k
  letI : Field (RatFunc K) := inferInstance
  exact AlgEquiv.ofBijective (conicHeadMap k : RatFunc K →ₐ[ℂ] _)
    ⟨(conicHeadMap k : RatFunc K →ₐ[ℂ] _).injective, conicHeadMap_surjective k⟩

theorem conicHeadEquiv_symm_coord (k : ℕ) :
    (conicHeadEquiv k).symm (conicCoord (0 : Fin (k+1))) = RatFunc.X := by
  apply (conicHeadEquiv k).injective
  rw [AlgEquiv.apply_symm_apply]
  exact (conicHeadMap_X k).symm

theorem conicHeadEquiv_symm_tail (k : ℕ) (u : RationalFunctionField k) :
    (conicHeadEquiv k).symm (conicTail k u) = algebraMap (RationalFunctionField k) _ u := by
  apply (conicHeadEquiv k).injective
  rw [AlgEquiv.apply_symm_apply]
  exact (conicHeadMap_C k u).symm

noncomputable def conicBranch {F : Type} [Field F] [Algebra ℂ F] (c : ℂ) : Polynomial F :=
  (X - Polynomial.C 1) * (X - Polynomial.C 4) * (X - Polynomial.C 9) *
    (X - Polynomial.C (algebraMap ℂ F c ^ 2))

noncomputable def conicCoverBranch {F : Type} [Field F] [Algebra ℂ F] (c : ℂ) : Polynomial F :=
  (conicBranch c).comp (X ^ 2)

abbrev ConicParameters := {c : ℂ // c ≠ 0 ∧ c ^ 2 ≠ 1 ∧ c ^ 2 ≠ 4 ∧ c ^ 2 ≠ 9}

theorem conicParameters_uncountable : Uncountable ConicParameters := by
  have hC : Uncountable ℂ := Complex.ofReal_injective.uncountable
  have hfin : ({0, 1, -1, 2, -2, 3, -3} : Set ℂ).Countable := Set.to_countable _
  have hsub : ({0, 1, -1, 2, -2, 3, -3} : Set ℂ)ᶜ ⊆
      {c : ℂ | c ≠ 0 ∧ c ^ 2 ≠ 1 ∧ c ^ 2 ≠ 4 ∧ c ^ 2 ≠ 9} := by
    intro c hc
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc
    rcases hc with ⟨h0,h1,hn1,h2,hn2,h3,hn3⟩
    refine ⟨h0, ?_, ?_, ?_⟩
    · intro h
      have hh : (c - 1) * (c + 1) = 0 := by linear_combination h
      exact (mul_ne_zero (sub_ne_zero.mpr h1)
        (by intro h; apply hn1; linear_combination h)) hh
    · intro h
      have hh : (c - 2) * (c + 2) = 0 := by linear_combination h
      exact (mul_ne_zero (sub_ne_zero.mpr h2)
        (by intro h; apply hn2; linear_combination h)) hh
    · intro h
      have hh : (c - 3) * (c + 3) = 0 := by linear_combination h
      exact (mul_ne_zero (sub_ne_zero.mpr h3)
        (by intro h; apply hn3; linear_combination h)) hh
  apply (uncountable_iff_not_countable _).mpr
  intro h
  have hh : Set.Countable {c : ℂ | c ≠ 0 ∧ c ^ 2 ≠ 1 ∧ c ^ 2 ≠ 4 ∧ c ^ 2 ≠ 9} := h
  have hu : Set.Countable (Set.univ : Set ℂ) := by
    rw [← Set.union_compl_self ({0, 1, -1, 2, -2, 3, -3} : Set ℂ)]
    exact hfin.union (hh.mono hsub)
  exact (uncountable_iff_not_countable _).mp hC (Set.countable_univ_iff.mp hu)

noncomputable def conicFamily (k : ℕ) (c : ConicParameters) : RationalConicBundle (k + 2) :=
  conicPencilBundle (a := conicCoord (0 : Fin (k + 1)))
    (b := (conicBranch (F := RationalFunctionField (k + 1)) c.val).eval (conicCoord (0 : Fin (k + 1))))
    (conicCoord_ne_zero 0)

end OMA

namespace OMA

open Polynomial HahnSeries

theorem conicCharZero {K L : Type} [Field K] [CharZero K] [Field L] (f : K →+* L) :
    CharZero L := by
  constructor
  intro a b h
  apply Nat.cast_injective (R := K)
  apply f.injective
  simpa only [map_natCast] using h

noncomputable def conicQuadLift {F E : Type} [Field F] [Field E] [Algebra F E]
    {a : F} (w : E) (hw : w ^ 2 = algebraMap F E a) : QuadraticAlgebra F a 0 →ₐ[F] E :=
  QuadraticAlgebra.lift ⟨w, by simpa [pow_two, Algebra.smul_def] using hw⟩

theorem conicQuadLift_apply {F E : Type} [Field F] [Field E] [Algebra F E]
    {a : F} (w : E) (hw : w ^ 2 = algebraMap F E a) (z : QuadraticAlgebra F a 0) :
    conicQuadLift w hw z = algebraMap F E z.re + algebraMap F E z.im * w := by
  simp [conicQuadLift, QuadraticAlgebra.lift_apply_apply, Algebra.smul_def]

noncomputable def conicQuadAlong {F R E : Type} [Field F] [Field R] [Field E]
    [Algebra F R] [Algebra F E] {p : R} (f : R →ₐ[F] E)
    (w : E) (hw : w ^ 2 = f p) : QuadraticAlgebra R p 0 →ₐ[F] E where
  toFun z := f z.re + f z.im * w
  map_zero' := by
    change f 0 + f 0 * w = 0
    simp only [map_zero, zero_mul, zero_add]
  map_one' := by
    change f 1 + f 0 * w = 1
    simp only [map_one, map_zero, zero_mul, add_zero]
  map_add' x y := by
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add]
    ring
  map_mul' x y := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, zero_mul, mul_zero,
      add_zero, map_mul, map_add]
    linear_combination -(f x.im * f y.im) * hw
  commutes' t := by
    change f (algebraMap F R t) + f 0 * w = algebraMap F E t
    rw [f.commutes, map_zero, zero_mul, add_zero]

theorem conicQuad_omega_sq {F : Type} [Field F] (a : F) :
    (QuadraticAlgebra.omega : QuadraticAlgebra F a 0) ^ 2 = algebraMap F _ a := by
  rw [pow_two, QuadraticAlgebra.omega_mul_omega_eq_add]
  simp [Algebra.smul_def]

theorem conicQuad_square_cases {F : Type} [Field F] [CharZero F] (a b : F)
    {z : QuadraticAlgebra F a 0} (hz : z ^ 2 = algebraMap F _ b) :
    (z.im = 0 ∧ z.re ^ 2 = b) ∨ (z.re = 0 ∧ a * z.im ^ 2 = b) := by
  have hre := congrArg QuadraticAlgebra.re hz
  have him := congrArg QuadraticAlgebra.im hz
  simp only [pow_two, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
    QuadraticAlgebra.algebraMap_eq, zero_mul, zero_add, add_zero] at hre him
  have hb : (2 : F) * z.re * z.im = 0 := by linear_combination him
  rcases mul_eq_zero.mp hb with h | h
  · have hh := (mul_eq_zero.mp h).resolve_left (by norm_num)
    exact Or.inr ⟨hh, by simpa [hh, pow_two, mul_assoc] using hre⟩
  · exact Or.inl ⟨h, by simpa [h, pow_two] using hre⟩

theorem conicLaurentSquareOrder {F : Type} [Field F] {v w : LaurentSeries F}
    (hw : w ≠ 0) (h : v ^ 2 = w) : ∃ n : ℤ, w.order = 2 * n := by
  have hv : v ≠ 0 := by
    intro he
    exact hw (by simpa [he] using h.symm)
  exact ⟨v.order, by rw [← h, pow_two, order_mul hv hv]; omega⟩

instance conicLaurent_tower (K F : Type) [Field K] [Field F] [Algebra K F] :
    @IsScalarTower K F (LaurentSeries F) (inferInstance : Algebra K F).toSMul
      (inferInstance : Algebra F (LaurentSeries F)).toSMul
      (inferInstance : Algebra K (LaurentSeries F)).toSMul :=
  IsScalarTower.of_algebraMap_eq fun x => by
    rw [HahnSeries.algebraMap_apply' ℤ, PowerSeries.algebraMap_apply,
      HahnSeries.ofPowerSeries_C, LaurentSeries.algebraMap_apply]

instance conicLaurent_charZero {F : Type} [Field F] [CharZero F] :
    CharZero (LaurentSeries F) :=
  conicCharZero (algebraMap F (LaurentSeries F))

theorem conicLaurentTranscendental_down {K F : Type} [Field K] [Field F] [Algebra K F]
    {x : LaurentSeries F} (hx : Transcendental F x) : Transcendental K x :=
  Transcendental.of_tower_top K hx

theorem conicLaurent_eval_shift_transc {F : Type} [Field F] (i : ℤ) (hi : i ≠ 0) (r : F) :
    Transcendental F (algebraMap F (LaurentSeries F) r + single i 1) := by
  rw [add_comm]
  exact conicTranscendental_add_constant (conicLaurentMonomialTranscendental i hi) r

theorem conicRat_ne_square_quad {K : Type} [Field K] [CharZero K]
    (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) (z : RatFunc K) :
    z ^ 2 ≠ algebraMap K _ a * RatFunc.X ^ 2 + algebraMap K _ b := by
  intro he
  let F := AlgebraicClosure K
  let a' : F := algebraMap K F a
  let b' : F := algebraMap K F b
  have ha' : a' ≠ 0 := (map_ne_zero (algebraMap K F)).2 ha
  have hb' : b' ≠ 0 := (map_ne_zero (algebraMap K F)).2 hb
  obtain ⟨r, hr'⟩ := IsAlgClosed.exists_pow_nat_eq (-b'/a') (by decide : 0 < 2)
  have hrn : r ≠ 0 := by
    intro hh
    exact (div_ne_zero (neg_ne_zero.mpr hb') ha') (by simpa [hh] using hr'.symm)
  let ε : LaurentSeries F := single 1 1
  let s := algebraMap F (LaurentSeries F) r + ε
  let f : RatFunc K →ₐ[K] LaurentSeries F :=
    conicRatEval (conicLaurentTranscendental_down (conicLaurent_eval_shift_transc 1 (by norm_num) r))
  have hh := congrArg f he
  simp only [map_pow, map_add, map_mul, AlgHom.commutes] at hh
  rw [show f RatFunc.X = s from conicRatEval_X _] at hh
  have hpoly :
      algebraMap K (LaurentSeries F) a * s ^ 2 + algebraMap K _ b =
        ε * (algebraMap F _ (2*a'*r) + algebraMap F _ a' * ε) := by
    have hrm : a' * r ^ 2 = -b' := by
      rw [hr', mul_comm, div_mul_cancel₀ _ ha']
    rw [IsScalarTower.algebraMap_apply K F (LaurentSeries F) a,
      IsScalarTower.algebraMap_apply K F (LaurentSeries F) b]
    change algebraMap F _ a' * s ^ 2 + algebraMap F _ b' = _
    dsimp only [s]
    push_cast
    have hhm := congrArg (algebraMap F (LaurentSeries F)) hrm
    push_cast at hhm
    simp only [map_ofNat]
    linear_combination hhm
  rw [hpoly] at hh
  have hε : ε ≠ 0 := by simp [ε]
  have hεo : ε.order = 1 := order_single one_ne_zero
  have hes : conicLaurentBound 1 (algebraMap F (LaurentSeries F) a' * ε) := by
    simpa only [zero_add] using conicLaurentBound_mul (conicLaurentBound_C a')
      ((conicLaurentBound_iff _ _).mpr (Or.inr hεo.ge))
  let t : LaurentSeries F := algebraMap F _ (2*a'*r) + algebraMap F _ a' * ε
  have htl := conicLaurent_add_constant (mul_ne_zero (mul_ne_zero two_ne_zero ha') hrn) hes
  have htn : t ≠ 0 := by
    intro ht
    have ht' : t.leadingCoeff = _ := htl.2
    exact (mul_ne_zero (mul_ne_zero two_ne_zero ha') hrn)
      (by simpa [ht] using ht'.symm)
  obtain ⟨m, hm⟩ := conicLaurentSquareOrder (mul_ne_zero hε htn) hh
  rw [order_mul hε htn, hεo, htl.1] at hm
  omega

end OMA

namespace OMA

open Polynomial

def conicPoint {F : Type} [Field F] (a b : F) : Prop :=
  ∃ x y : F, y ^ 2 = a * x ^ 2 + b

-- The parametrization is from the checked S66 work on the same statement.
theorem conicParametrize {E : Type} [Field E] [CharZero E] {a b x y : E}
    (ha : a ≠ 0) (hb : b ≠ 0) (h : y ^ 2 = a * x ^ 2 + b) :
    ∃ u v : RatFunc E, Transcendental E u ∧
      v ^ 2 = algebraMap E _ a * u ^ 2 + algebraMap E _ b := by
  let F := RatFunc E
  let ι := algebraMap E F
  let A := ι a
  let B := ι b
  let X := ι x
  let Y := ι y
  let t : F := RatFunc.X
  have ht : Transcendental E t := RatFunc.transcendental_X
  have hA : A ≠ 0 := (map_ne_zero ι).2 ha
  have H : Y ^ 2 = A * X ^ 2 + B := by
    simpa only [Y, A, X, B, map_pow, map_add, map_mul] using congrArg ι h
  have hden : t ^ 2 - A ≠ 0 := by
    intro he
    exact ht (.of_pow (by decide : 0 < 2) (sub_eq_zero.mp he ▸ isAlgebraic_algebraMap a))
  have hnum : 2 * A * X - 2 * Y * t ≠ 0 := by
    intro he
    have he' : A * X = Y * t := by linear_combination he / 2
    by_cases hY : Y = 0
    · have hX : X = 0 := by rw [hY, zero_mul] at he'; exact (mul_eq_zero.mp he').resolve_left hA
      simp only [hY, hX, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add] at H
      exact (map_ne_zero ι).2 hb H.symm
    · have hEq : t = A * X / Y := (eq_div_iff hY).2 (by rw [mul_comm, ← he'])
      apply ht
      rw [hEq]
      rw [div_eq_mul_inv]
      exact ((isAlgebraic_algebraMap a).mul (isAlgebraic_algebraMap x)).mul
        (isAlgebraic_algebraMap y).inv
  let w := (2 * A * X - 2 * Y * t) / (t ^ 2 - A)
  have hw : w ≠ 0 := div_ne_zero hnum hden
  let u := X + w
  let v := Y + t * w
  have he : v ^ 2 = A * u ^ 2 + B := by
    have hw' : (t ^ 2 - A) * w = 2 * A * X - 2 * Y * t := by
      exact (mul_comm _ _).trans (div_mul_cancel₀ _ hden)
    dsimp [v, u]
    linear_combination H + w * hw'
  refine ⟨u, v, ?_, he⟩
  intro hu
  have hv : IsAlgebraic E v := .of_pow (by decide : 0 < 2)
    (he ▸ ((isAlgebraic_algebraMap a).mul (hu.pow 2)).add (isAlgebraic_algebraMap b))
  have hw' : IsAlgebraic E w := by
    have h := hu.sub (isAlgebraic_algebraMap x)
    change IsAlgebraic E (X + w - X) at h
    simpa only [add_sub_cancel_left] using h
  have ht' : t = (v - Y) / w := (eq_div_iff hw).2 (by dsimp [v]; ring)
  apply ht
  rw [ht']
  rw [div_eq_mul_inv]
  exact (hv.sub (isAlgebraic_algebraMap y)).mul hw'.inv

theorem conicPoint_parametrize {F : Type} [Field F] [CharZero F]
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (hp : conicPoint a b) :
    ∃ x y : RatFunc F, Transcendental F x ∧
      y ^ 2 = algebraMap F _ a * x ^ 2 + algebraMap F _ b := by
  obtain ⟨x, y, h⟩ := hp
  exact conicParametrize ha hb h

theorem conic_clear_denominators {R K : Type} [CommRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] (a b px qx py qy : R)
    (hx : qx ≠ 0) (hy : qy ≠ 0)
    (h : ((algebraMap R K) py / (algebraMap R K) qy) ^ 2 =
      (algebraMap R K) a * ((algebraMap R K) px / (algebraMap R K) qx) ^ 2 +
        (algebraMap R K) b) :
    (py * qx) ^ 2 = a * (px * qy) ^ 2 + b * (qx * qy) ^ 2 := by
  let ρ := algebraMap R K
  have hxρ : ρ qx ≠ 0 := by
    simpa only [ρ, map_zero] using (IsFractionRing.injective R K).ne hx
  have hyρ : ρ qy ≠ 0 := by
    simpa only [ρ, map_zero] using (IsFractionRing.injective R K).ne hy
  apply IsFractionRing.injective R K
  change ρ _ = ρ _
  simp only [map_add, map_mul, map_pow]
  calc
    (ρ py * ρ qx) ^ 2 = (ρ py / ρ qy) ^ 2 * (ρ qx * ρ qy) ^ 2 := by
      rw [← mul_pow, ← mul_left_comm (ρ qx), div_mul_cancel₀ _ hyρ, mul_comm (ρ qx) (ρ py)]
    _ = (ρ a * (ρ px / ρ qx) ^ 2 + ρ b) * (ρ qx * ρ qy) ^ 2 := by rw [h]
    _ = ρ a * ((ρ px / ρ qx) * (ρ qx * ρ qy)) ^ 2 + ρ b * (ρ qx * ρ qy) ^ 2 := by
      simp only [add_mul, mul_assoc, mul_pow]
    _ = _ := by rw [← mul_assoc (ρ px / ρ qx), div_mul_cancel₀ _ hxρ]

theorem conicPoint_of_ratFunc {E : Type} [Field E] [Infinite E] (a b : E) (x y : RatFunc E)
    (h : y ^ 2 = (algebraMap E _) a * x ^ 2 + (algebraMap E _) b) :
    ∃ x' y' : E, y' ^ 2 = a * x' ^ 2 + b := by
  have hRat :
      ((algebraMap (Polynomial E) (RatFunc E)) y.num /
        (algebraMap (Polynomial E) (RatFunc E)) y.denom) ^ 2 =
      (algebraMap (Polynomial E) (RatFunc E)) (Polynomial.C a) *
        ((algebraMap (Polynomial E) (RatFunc E)) x.num /
          (algebraMap (Polynomial E) (RatFunc E)) x.denom) ^ 2 +
      (algebraMap (Polynomial E) (RatFunc E)) (Polynomial.C b) := by
    simpa only [RatFunc.num_div_denom, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C] using h
  have hp := conic_clear_denominators (K := RatFunc E) _ _ _ _ _ _
    x.denom_ne_zero y.denom_ne_zero hRat
  classical
  obtain ⟨z, hz⟩ :=
    Infinite.exists_notMem_finset (x.denom * y.denom).roots.toFinset
  have hn : (x.denom * y.denom).eval z ≠ 0 := by
    intro hn
    exact hz (Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (mul_ne_zero x.denom_ne_zero y.denom_ne_zero)).mpr hn))
  have hz' : x.denom.eval z * y.denom.eval z ≠ 0 := by
    simpa only [Polynomial.eval_mul] using hn
  have hx : x.denom.eval z ≠ 0 := (mul_ne_zero_iff.mp hz').1
  have hy : y.denom.eval z ≠ 0 := (mul_ne_zero_iff.mp hz').2
  have he := congrArg (Polynomial.evalRingHom z) hp
  change ((y.num * x.denom) ^ 2).eval z =
    (Polynomial.C a * (x.num * y.denom) ^ 2 +
      Polynomial.C b * (x.denom * y.denom) ^ 2).eval z at he
  simp only [Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C] at he
  refine ⟨x.num.eval z / x.denom.eval z, y.num.eval z / y.denom.eval z, ?_⟩
  apply (mul_left_inj' (pow_ne_zero 2 hz')).mp
  calc
    (y.num.eval z / y.denom.eval z) ^ 2 * (x.denom.eval z * y.denom.eval z) ^ 2 =
        (y.num.eval z * x.denom.eval z) ^ 2 := by
      rw [← mul_pow, ← mul_left_comm (x.denom.eval z), div_mul_cancel₀ _ hy, mul_comm (x.denom.eval z)]
    _ = a * (x.num.eval z * y.denom.eval z) ^ 2 + b * (x.denom.eval z * y.denom.eval z) ^ 2 := he
    _ = (a * (x.num.eval z / x.denom.eval z) ^ 2 + b) * (x.denom.eval z * y.denom.eval z) ^ 2 := by
      rw [add_mul, mul_assoc, ← mul_pow, ← mul_assoc, div_mul_cancel₀ _ hx]

theorem conicPoint_specialize {F : Type} [Field F] [Infinite F] {a b : F}
    (h : conicPoint (algebraMap F (RatFunc F) a) (algebraMap F _ b)) : conicPoint a b := by
  obtain ⟨x, y, hxy⟩ := h
  exact conicPoint_of_ratFunc a b x y hxy

theorem conicGeneric_embed {K L M : Type} [Field K] [CharZero K] [Field L]
    [Algebra K L] [Field M] [Algebra K M]
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) {x y : L}
    (hx : Transcendental K x) (hxy : y ^ 2 = algebraMap K L a * x ^ 2 + algebraMap K L b)
    (hgen : IntermediateField.adjoin K ({x,y} : Set L) = ⊤)
    {x' y' : M} (hx' : Transcendental K x')
    (hxy' : y' ^ 2 = algebraMap K M a * x' ^ 2 + algebraMap K M b) :
    Nonempty (L →ₐ[K] M) := by
  let R := RatFunc K
  let p : R := algebraMap K R a * RatFunc.X ^ 2 + algebraMap K R b
  let Q := QuadraticAlgebra R p 0
  letI : Fact (∀ u : R, u ^ 2 ≠ p + 0 * u) :=
    ⟨fun u => by
      rw [zero_mul, add_zero]
      exact conicRat_ne_square_quad a b ha hb u⟩
  letI : Field Q := QuadraticAlgebra.instField
  let g : R →ₐ[K] L := conicRatEval hx
  let g' : R →ₐ[K] M := conicRatEval hx'
  letI : Algebra R L := g.toRingHom.toAlgebra
  letI : Algebra R M := g'.toRingHom.toAlgebra
  letI : IsScalarTower K R L := IsScalarTower.of_algebraMap_eq fun t => (g.commutes t).symm
  letI : IsScalarTower K R M := IsScalarTower.of_algebraMap_eq fun t => (g'.commutes t).symm
  have hgp : y ^ 2 = algebraMap R L p := by
    change y ^ 2 = g p
    have hxg : g RatFunc.X = x := conicRatEval_X hx
    rw [show p = algebraMap K R a * RatFunc.X ^ 2 + algebraMap K R b from rfl,
      map_add, map_mul, map_pow, g.commutes, g.commutes, hxg]
    exact hxy
  have hg'p : y' ^ 2 = algebraMap R M p := by
    change y' ^ 2 = g' p
    have hxg : g' RatFunc.X = x' := conicRatEval_X hx'
    rw [show p = algebraMap K R a * RatFunc.X ^ 2 + algebraMap K R b from rfl,
      map_add, map_mul, map_pow, g'.commutes, g'.commutes, hxg]
    exact hxy'
  let f : Q →ₐ[K] L := (conicQuadLift y hgp).restrictScalars K
  let f' : Q →ₐ[K] M := (conicQuadLift y' hg'p).restrictScalars K
  have hf : Function.Surjective f := by
    have hs : IntermediateField.adjoin K ({x,y} : Set L) ≤ f.fieldRange := by
      apply IntermediateField.adjoin_le_iff.mpr
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · refine ⟨algebraMap R Q RatFunc.X, ?_⟩
        exact ((conicQuadLift y hgp).commutes RatFunc.X).trans (conicRatEval_X hx)
      · refine ⟨QuadraticAlgebra.omega, ?_⟩
        change conicQuadLift z hgp QuadraticAlgebra.omega = z
        rw [conicQuadLift_apply]
        simp [QuadraticAlgebra.omega]
    intro z
    apply hs
    rw [hgen]
    trivial
  exact ⟨f'.comp (AlgEquiv.ofBijective f ⟨f.injective, hf⟩).symm.toAlgHom⟩

end OMA

namespace OMA

open Polynomial HahnSeries

noncomputable def conicLaurentMap {F E : Type} [Field F] [Field E] (f : F →+* E) :
    LaurentSeries F →+* LaurentSeries E where
  toFun x := x.map f
  map_zero' := by ext i; simp [HahnSeries.map]
  map_one' := by ext i; simp [HahnSeries.map, HahnSeries.coeff_one]
  map_add' x y := by
    ext i
    change f (x.coeff i + y.coeff i) = f (x.coeff i) + f (y.coeff i)
    exact map_add f _ _
  map_mul' x y := HahnSeries.map_mul f.toNonUnitalRingHom

theorem conicLaurentMap_data {F E : Type} [Field F] [Field E] (f : F →+* E)
    {x : LaurentSeries F} (hx : x ≠ 0) :
    (conicLaurentMap f x).order = x.order ∧
    (conicLaurentMap f x).leadingCoeff = f x.leadingCoeff := by
  let y := conicLaurentMap f x
  have hn : y ≠ 0 := (map_ne_zero (conicLaurentMap f)).2 hx
  have hc (i : ℤ) : y.coeff i = f (x.coeff i) := rfl
  have ho : y.order = x.order := by
    apply le_antisymm
    · apply order_le_of_coeff_ne_zero
      rw [hc, conicLaurentCoeffOrder hx]
      exact (map_ne_zero f).2 (HahnSeries.leadingCoeff_ne_zero.mpr hx)
    · by_contra! h
      apply HahnSeries.leadingCoeff_ne_zero.mpr hn
      rw [← conicLaurentCoeffOrder hn, hc, coeff_eq_zero_of_lt_order h, map_zero]
  exact ⟨ho, by rw [← conicLaurentCoeffOrder hn, ho, hc, conicLaurentCoeffOrder hx]⟩

theorem conicLaurent_of_square_a {F : Type} [Field F] [CharZero F]
    (a b : LaurentSeries F) (ha : a ≠ 0) (h : ∃ r : LaurentSeries F, r ^ 2 = a) :
    conicPoint a b := by
  obtain ⟨r, hr⟩ := h
  have hn : r ≠ 0 := by intro he; simp [he] at hr; exact ha hr.symm
  refine ⟨(b-1)/(2*r), (b+1)/2, ?_⟩
  rw [← hr]
  have h₂ : (2 : LaurentSeries F) ≠ 0 := by norm_num
  field_simp [h₂, hn]
  ring

theorem conicLaurent_of_square_B {F : Type} [Field F] (a B t : LaurentSeries F)
    (ha : a ≠ 0) (h : ∃ r : LaurentSeries F, r ^ 2 = B) :
    conicPoint a (B-t^2/a) := by
  obtain ⟨r, hr⟩ := h
  refine ⟨t/a, r, ?_⟩
  rw [hr]
  field_simp
  ring

theorem conicBranch_eval {F : Type} [Field F] [Algebra ℂ F] (c : ℂ) (u : F) :
    (conicBranch c).eval u =
      (u-1)*(u-4)*(u-9)*(u-algebraMap ℂ F c^2) := by
  simp [conicBranch]

theorem conicBranch_aeval {F E : Type} [Field F] [Field E] [Algebra ℂ F] [Algebra ℂ E]
    [Algebra F E] [IsScalarTower ℂ F E] (c : ℂ) (u : E) :
    aeval u (conicBranch (F := F) c) = (conicBranch (F := E) c).eval u := by
  simp only [conicBranch, map_sub, map_mul, map_one, map_ofNat, map_pow,
    aeval_X, aeval_C, ← IsScalarTower.algebraMap_apply, eval_sub, eval_mul, eval_C,
    eval_X, eval_one, eval_ofNat, eval_pow]

theorem conicBranch_value_nonzero {F : Type} [Field F] [Algebra ℂ F]
    (c : ConicParameters) {u : F} (hu : u ∉ Set.range (algebraMap ℂ F)) :
    (conicBranch c.val).eval u ≠ 0 := by
  rw [conicBranch_eval]
  have h (z : ℂ) : u - algebraMap ℂ F z ≠ 0 :=
    sub_ne_zero.mpr fun he => hu ⟨z, he.symm⟩
  rw [← map_pow (algebraMap ℂ F)]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by simpa using h 1) (by simpa only [map_ofNat] using h 4))
    (by simpa only [map_ofNat] using h 9)) (h (c.val ^ 2))

theorem conicLaurent_factor_pole {F : Type} [Field F] {u : LaurentSeries F}
    (hu : u.order < 0) (r : F) :
    (u - algebraMap F (LaurentSeries F) r).order = u.order ∧
    (u - algebraMap F (LaurentSeries F) r).leadingCoeff = u.leadingCoeff := by
  by_cases hr : r = 0
  · simp [hr]
  have hne : u ≠ 0 := by intro h; simp [h] at hu
  have hr' := (map_ne_zero (algebraMap F (LaurentSeries F))).2 hr
  apply conicLaurentOrderSub_pos hne hr'
  rwa [conicLaurent_C, order_single hr]

theorem conicLaurent_gap {F : Type} [Field F] {u : LaurentSeries F}
    (hu : conicLaurentBound 0 u) :
    conicLaurentBound 1 (u - algebraMap F (LaurentSeries F) (u.coeff 0)) := by
  change ((1 : ℤ) : WithTop ℤ) ≤ _
  rw [le_orderTop_iff_forall]
  intro i hi
  rw [HahnSeries.coeff_sub, conicLaurent_C, coeff_single]
  by_cases h : i = 0
  · subst i
    simp
  · have hi' : i < 1 := by exact_mod_cast hi
    have hz : (i : WithTop ℤ) < (0 : ℤ) := by
      exact_mod_cast (show i < 0 by omega)
    simp [h, Ne.symm h, coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le hz hu)]

theorem conicLaurent_extract {F E H : Type} [Field F] [IsAlgClosed F] [Algebra ℂ F]
    [Field E] [CharZero E] [Algebra F E] [Algebra ℂ E] [IsScalarTower ℂ F E]
    [Field H] [Algebra E H] [Algebra F H] [IsScalarTower F E H]
    (c : ConicParameters) {u t : LaurentSeries E} (hu : u ≠ 0) (ht : t ≠ 0)
    (hδ : (conicBranch c.val).eval u - t ^ 2 / u ≠ 0)
    (hn : ¬ conicPoint u ((conicBranch c.val).eval u - t ^ 2 / u))
    (hr : conicPoint (conicLaurentRamify E u)
      (conicLaurentRamify E ((conicBranch c.val).eval u - t ^ 2 / u)))
    (hs : conicPoint (conicLaurentMap (algebraMap E H) u)
      (conicLaurentMap (algebraMap E H) ((conicBranch c.val).eval u - t ^ 2 / u))) :
    ∃ x y : H, x ∉ Set.range (algebraMap F H) ∧
      y ^ 2 = aeval x (conicCoverBranch (F := F) c.val) := by
  let B := (conicBranch (F := LaurentSeries E) c.val).eval u
  let δ := B - t ^ 2 / u
  have hnA : ¬ ∃ r : LaurentSeries E, r ^ 2 = u :=
    fun h => hn (conicLaurent_of_square_a _ _ hu h)
  have hnB : ¬ ∃ r : LaurentSeries E, r ^ 2 = B :=
    fun h => hn (conicLaurent_of_square_B _ _ _ hu h)
  have hB (x : LaurentSeries E) :
      (conicBranch (F := LaurentSeries E) c.val).eval x =
        aeval x (conicBranch (F := E) c.val) :=
    (conicBranch_aeval c.val x).symm
  have hBzero : (conicBranch (F := E) c.val).eval 0 =
      algebraMap F E ((conicBranch (F := F) c.val).eval 0) := by
    simp only [conicBranch_eval, map_sub, map_pow, map_mul, map_zero, map_one, map_ofNat,
      ← IsScalarTower.algebraMap_apply]
  letI : CharZero F := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  have hrad : ((conicBranch (F := F) c.val).eval 0) ≠ 0 := by
    rw [conicBranch_eval]
    have hc : algebraMap ℂ F c.val ≠ 0 := (_root_.map_ne_zero _).2 c.property.1
    simp [hc]
  have hunit : u.order = 0 := by
    by_contra he
    rcases lt_or_gt_of_ne he with hlt | hgt
    · let q : E := algebraMap ℂ E c.val ^ 2
      have hbForm : B = (u - algebraMap E _ 1) * (u - algebraMap E _ 4) *
          (u - algebraMap E _ 9) * (u - algebraMap E _ q) := by
        dsimp only [B, q]
        rw [conicBranch_eval]
        simp only [map_one, map_ofNat, map_pow, ← IsScalarTower.algebraMap_apply]
      have hdata (r : E) := conicLaurent_factor_pole hlt r
      have hp (r : E) : u - algebraMap E _ r ≠ 0 := by
        intro he
        have h := (hdata r).1
        rw [he, order_zero] at h
        omega
      have hb : B ≠ 0 := by
        rw [hbForm]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hp 1) (hp 4)) (hp 9)) (hp q)
      have hbo : B.order = 2 * (2 * u.order) := by
        rw [hbForm, order_mul (mul_ne_zero (mul_ne_zero (hp 1) (hp 4)) (hp 9)) (hp q),
          order_mul (mul_ne_zero (hp 1) (hp 4)) (hp 9), order_mul (hp 1) (hp 4)]
        simp only [(hdata _).1]
        omega
      have hbl : (u.leadingCoeff ^ 2) ^ 2 = B.leadingCoeff := by
        simp only [hbForm, HahnSeries.leadingCoeff_mul, (hdata _).2]
        ring
      exact hnB (conicLaurentSquare_even B hb _ hbo _ hbl)
    · have hu₁ : conicLaurentBound 1 u := (conicLaurentBound_iff _ _).mpr (Or.inr (by omega))
      have h₀ : (conicBranch (F := E) c.val).eval 0 ≠ 0 := by
        rw [hBzero]
        exact (_root_.map_ne_zero _).2 hrad
      have h := (conicLaurentEval_at (conicBranch (F := E) c.val) 0 hu₁).2 h₀
      rw [map_zero, zero_add, ← hB, hBzero] at h
      change B.order = 0 ∧ B.leadingCoeff = _ at h
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq
        ((conicBranch (F := F) c.val).eval 0) (by decide : 0 < 2)
      have hn' : B ≠ 0 := by
        intro hh
        have hl := h.2
        rw [hh, HahnSeries.leadingCoeff_zero] at hl
        exact (_root_.map_ne_zero _).2 hrad hl.symm
      exact hnB (conicLaurentSquare_unit B hn' h.1 (algebraMap F E r)
        (by rw [← map_pow, hr, h.2]))
  have hns (r : E) : r ^ 2 ≠ u.leadingCoeff :=
    fun h => hnA (conicLaurentSquare_unit u hu hunit r h)
  obtain ⟨m, hm⟩ := conicLaurentRamify_point u δ hu hunit hns hδ
    (fun x y h => hn ⟨x,y,h⟩) hr
  let u₀ := u.leadingCoeff
  have hu₀ : u₀ ∉ Set.range (algebraMap F E) := by
    rintro ⟨a,ha⟩
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 2)
    exact hns (algebraMap F E r) (by rw [← map_pow, hr, ha])
  have huv0 : (conicBranch (F := E) c.val).eval u₀ ≠ 0 := by
    apply conicBranch_value_nonzero c
    rintro ⟨z, hz⟩
    exact hu₀ ⟨algebraMap ℂ F z, by rwa [← IsScalarTower.algebraMap_apply]⟩
  have hgap := conicLaurent_gap ((conicLaurentBound_iff _ _).mpr (Or.inr hunit.ge) :
    conicLaurentBound 0 u)
  have huc : u.coeff 0 = u₀ := by rw [← hunit, conicLaurentCoeffOrder hu]
  rw [huc] at hgap
  have heu : algebraMap E (LaurentSeries E) u₀ + (u - algebraMap E _ u₀) = u := by ring
  have hBunit := (conicLaurentEval_at (conicBranch (F := E) c.val) u₀ hgap).2 huv0
  rw [heu, ← hB] at hBunit
  change B.order = 0 ∧ B.leadingCoeff = _ at hBunit
  have hBn : B ≠ 0 := by
    intro h
    exact huv0 (by simpa [h] using hBunit.2.symm)
  have hBl := conicLaurent_determinant_residue hu hBn ht hδ hunit hBunit.1 ⟨m,hm⟩
  have hBlead : (conicBranch (F := E) c.val).eval u₀ =
      t.leadingCoeff ^ 2 / u₀ := hBunit.2.symm.trans hBl.2
  let j := conicLaurentMap (algebraMap E H)
  have hdu := conicLaurentMap_data (algebraMap E H) hu
  have hdd := conicLaurentMap_data (algebraMap E H) hδ
  have hsq : ∃ r : H, r ^ 2 = algebraMap E H u₀ := by
    by_contra! h
    obtain ⟨x, y, hxy⟩ := hs
    apply conicLaurent_nopoint (j u) (j δ) x y
      ((map_ne_zero j).2 hu) (by rw [hdu.1, hunit])
      (fun r => by rw [hdu.2]; exact h r)
      ((map_ne_zero j).2 hδ) ⟨m, by rw [hdd.1, hm]⟩ hxy
  obtain ⟨x,hx⟩ := hsq
  have hxn : x ≠ 0 := by
    intro h
    apply (_root_.map_ne_zero (algebraMap E H)).2 (HahnSeries.leadingCoeff_ne_zero.mpr hu)
    rw [← hx, h, zero_pow (by decide : 2 ≠ 0)]
  refine ⟨x, algebraMap E H t.leadingCoeff / x, ?_, ?_⟩
  · rintro ⟨v,hv⟩
    apply hu₀
    refine ⟨v^2, (algebraMap E H).injective ?_⟩
    rw [← IsScalarTower.algebraMap_apply, map_pow, hv]
    exact hx
  · letI : Algebra ℂ H := ((algebraMap E H).comp (algebraMap ℂ E)).toAlgebra
    letI : IsScalarTower ℂ E H := IsScalarTower.of_algebraMap_eq fun _ => rfl
    letI : IsScalarTower ℂ F H := IsScalarTower.of_algebraMap_eq fun a => by
      change algebraMap E H (algebraMap ℂ E a) = algebraMap F H (algebraMap ℂ F a)
      rw [IsScalarTower.algebraMap_apply ℂ F E, ← IsScalarTower.algebraMap_apply F E H]
    have he := congrArg (algebraMap E H) hBlead
    simp only [map_div₀, map_pow, conicBranch_eval, map_mul, map_sub, map_one, map_ofNat,
      ← IsScalarTower.algebraMap_apply] at he
    rw [div_pow, hx, ← he, conicCoverBranch, Polynomial.aeval_comp, map_pow, aeval_X, hx,
      conicBranch_aeval, conicBranch_eval]

end OMA

namespace OMA

open Polynomial HahnSeries

noncomputable def conicRatAt {F : Type} [Field F] (r : F) (e : ℤ) (he : e ≠ 0) :
    RatFunc F →ₐ[F] LaurentSeries F :=
  conicRatEval (conicLaurent_eval_shift_transc e he r)

noncomputable def conicRatAtInfty {F : Type} [Field F] :
    RatFunc F →ₐ[F] LaurentSeries F :=
  conicRatEval (conicLaurentMonomialTranscendental (-1) (by norm_num))

theorem conicRatEval_polynomial {F E : Type} [Field F] [Field E] [Algebra F E]
    {x : E} (hx : Transcendental F x) (q : Polynomial F) :
    conicRatEval hx (algebraMap (Polynomial F) (RatFunc F) q) = aeval x q :=
  IsFractionRing.lift_algebraMap (transcendental_iff_injective.mp hx) q

theorem conicRatPoly_ne_zero {F : Type} [Field F] {p : Polynomial F} (hp : p ≠ 0) :
    algebraMap (Polynomial F) (RatFunc F) p ≠ 0 := by
  intro h
  apply hp
  apply IsFractionRing.injective (Polynomial F) (RatFunc F)
  rw [h, map_zero]

theorem conicRatAt_factor {F : Type} [Field F] (r : F) {e : ℤ} (he : e ≠ 0)
    (q : Polynomial F) :
    conicRatAt r e he (algebraMap (Polynomial F) (RatFunc F) ((X - Polynomial.C r) * q)) =
      single e (1 : F) * conicRatAt r e he (algebraMap (Polynomial F) (RatFunc F) q) := by
  unfold conicRatAt
  rw [conicRatEval_polynomial, conicRatEval_polynomial, map_mul, map_sub, aeval_X, aeval_C,
    add_sub_cancel_left]

theorem conicRatAt_order_ge {F : Type} [Field F] (r : F) {e : ℤ} (he : 0 < e)
    (p : Polynomial F) (hp : p.eval r = 0) :
    conicLaurentBound e (conicRatAt r e (ne_of_gt he) (algebraMap (Polynomial F) _ p)) := by
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr hp
  rw [hq, conicRatAt_factor]

  have h₁ : conicLaurentBound e (single e (1 : F)) :=
    (conicLaurentBound_iff _ _).mpr (Or.inr (by rw [order_single one_ne_zero]))
  have h₂ : conicLaurentBound 0 (algebraMap F (LaurentSeries F) r + single e 1) :=
    conicLaurentBound_add (conicLaurentBound_C r)
      ((conicLaurentBound_iff _ _).mpr (Or.inr (by rw [order_single one_ne_zero]; omega)))
  rw [conicRatAt, conicRatEval_polynomial]
  simpa only [add_zero] using conicLaurentBound_mul h₁ (conicLaurentEval_regular q h₂)

theorem conicRatAt_order_zero {F : Type} [Field F] (r : F) {e : ℤ} (he : 0 < e)
    (p : Polynomial F) (hp : p.eval r ≠ 0) :
    let x := conicRatAt r e (ne_of_gt he) (algebraMap (Polynomial F) _ p)
    x.order = 0 ∧ x.leadingCoeff = p.eval r := by
  dsimp only [conicRatAt]
  rw [conicRatEval_polynomial]
  exact (conicLaurentEval_at p r ((conicLaurentBound_iff _ _).mpr
    (Or.inr (by rw [order_single one_ne_zero]; omega)))).2 hp

theorem conicRatAt_order_root {F : Type} [Field F] (r : F) {e : ℤ} (he : 0 < e)
    (q : Polynomial F) (hq : q.eval r ≠ 0) :
    let x := conicRatAt r e (ne_of_gt he) (algebraMap (Polynomial F) _ ((X - Polynomial.C r) * q))
    x.order = e ∧ x.leadingCoeff = q.eval r := by
  dsimp only
  rw [conicRatAt_factor]
  have hk := conicRatAt_order_zero r he q hq
  have hn : conicRatAt r e (ne_of_gt he) (algebraMap (Polynomial F) _ q) ≠ 0 := by
    intro hz
    have h := hk.2
    rw [hz, HahnSeries.leadingCoeff_zero] at h
    exact hq h.symm
  exact ⟨by rw [order_mul (by simp) hn, order_single one_ne_zero, hk.1, add_zero],
    by rw [HahnSeries.leadingCoeff_mul, conicLaurentLeading_single _ one_ne_zero, hk.2, one_mul]⟩

theorem conicRatAtInfty_data {F : Type} [Field F] (p : Polynomial F) (hp : p ≠ 0) :
    let u := conicRatAtInfty (algebraMap (Polynomial F) (RatFunc F) p)
    u.order = -(p.natDegree : ℤ) ∧ u.leadingCoeff = p.leadingCoeff := by
  let u := conicRatAtInfty (algebraMap (Polynomial F) (RatFunc F) p)
  have he (n : ℕ) : u.coeff (-(n : ℤ)) = p.coeff n := by
    dsimp only [u,conicRatAtInfty]
    rw [conicRatEval_polynomial]
    simpa using conicLaurentMonomialCoeff (-1) (by norm_num) p n
  have hno : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hu : u ≠ 0 := by
    intro h
    apply hno
    rw [← coeff_natDegree, ← he, h]
    rfl
  have h₁ : (-(p.natDegree : ℤ)) ∈ u.support := by
    change u.coeff (-(p.natDegree : ℤ)) ≠ 0
    rwa [he, coeff_natDegree]
  have h₂ (j : ℤ) (hj : j ∈ u.support) : -(p.natDegree : ℤ) ≤ j := by
    by_contra! h
    let n := (-j).toNat
    have hn : j = -(n : ℤ) := by
      dsimp [n]
      omega
    have hh : p.natDegree < n := by omega
    change u.coeff j ≠ 0 at hj
    rw [hn, he, coeff_eq_zero_of_natDegree_lt hh] at hj
    exact hj rfl
  have ht := orderTop_eq_of_le h₁ h₂
  rw [conicLaurentOrderTop hu] at ht
  have ho : u.order = -(p.natDegree : ℤ) := by exact_mod_cast ht
  exact ⟨ho, by rw [← conicLaurentCoeffOrder hu, ho, he, coeff_natDegree]⟩

theorem conicRat_poly_of_regular {F : Type} [Field F] [IsAlgClosed F] (z : RatFunc F)
    (hz : ∀ r : F, ∃ (e : ℤ) (he : 0 < e),
      conicLaurentBound (1-e) (conicRatAt r e (ne_of_gt he) z)) :
    ∃ p : Polynomial F, algebraMap (Polynomial F) _ p = z := by
  let A := algebraMap (Polynomial F) (RatFunc F)
  have hq : z.denom.natDegree = 0 := by
    by_contra! hh
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_aeval_eq_zero F (p := z.denom)
      (by rw [degree_eq_natDegree (RatFunc.denom_ne_zero _)]; exact_mod_cast hh)
    have hqr : z.denom.eval r = 0 := by simpa [Polynomial.aeval_def] using hr
    have hpr : z.num.eval r ≠ 0 := by
      intro hp
      obtain ⟨a,b,hab⟩ := RatFunc.isCoprime_num_denom z
      have h := congrArg (Polynomial.eval r) hab
      simp [hp, hqr] at h
    obtain ⟨e,he,hre⟩ := hz r
    let f := conicRatAt r e (ne_of_gt he)
    let p : LaurentSeries F := f (A z.num)
    let q : LaurentSeries F := f (A z.denom)
    have hp := conicRatAt_order_zero r he z.num hpr
    have hpn : p ≠ 0 := by
      intro h
      have hh := hp.2
      change p.leadingCoeff = _ at hh
      rw [h, HahnSeries.leadingCoeff_zero] at hh
      exact hpr hh.symm
    have hqn : q ≠ 0 := by
      intro hz
      have ha : A z.denom = 0 := (map_eq_zero f).mp hz
      exact RatFunc.denom_ne_zero z
        ((IsFractionRing.injective (Polynomial F) (RatFunc F)) (ha.trans A.map_zero.symm))

    have hqo := ((conicLaurentBound_iff e q).mp (conicRatAt_order_ge r he _ hqr)).resolve_left hqn
    have hfz : f z = p / q := by
      conv_lhs => rw [← RatFunc.num_div_denom z]
      rw [map_div₀]
    change conicLaurentBound (1-e) (f z) at hre
    rw [hfz] at hre
    have h := ((conicLaurentBound_iff _ _).mp hre).resolve_left (div_ne_zero hpn hqn)
    rw [div_eq_mul_inv, order_mul hpn (inv_ne_zero hqn), conicLaurent_order_inv hqn] at h
    have hpo : p.order = 0 := hp.1
    omega
  have hd := Polynomial.eq_C_of_natDegree_eq_zero hq
  let r := z.denom.coeff 0
  refine ⟨z.num * Polynomial.C r⁻¹, ?_⟩
  conv_rhs => rw [← RatFunc.num_div_denom z]
  rw [hd, map_mul, div_eq_mul_inv]
  change A z.num * algebraMap F (RatFunc F) r⁻¹ = A z.num * (algebraMap F (RatFunc F) r)⁻¹
  rw [map_inv₀]

end OMA

namespace OMA

open Polynomial HahnSeries

theorem conicAlgClosed_sqrt {F : Type} [Field F] [IsAlgClosed F] (a : F) :
    ∃ r : F, r ^ 2 = a :=
  IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 2)

theorem conicRat_nonsquare_at_root {F : Type} [Field F] (r : F)
    (q : Polynomial F) (hq : q.eval r ≠ 0) (z : RatFunc F) :
    z ^ 2 ≠ algebraMap (Polynomial F) (RatFunc F) ((X - Polynomial.C r) * q) := by
  intro h
  let f := conicRatAt r 1 (by norm_num)
  have he := congrArg f h
  simp only [map_pow] at he
  have hb := conicRatAt_order_root r (e := 1) (by norm_num) q hq
  have hn : f (algebraMap (Polynomial F) (RatFunc F) ((X - Polynomial.C r) * q)) ≠ 0 := by
    intro he
    apply hq
    have hh := hb.2
    change (f _).leadingCoeff = _ at hh
    rw [he, HahnSeries.leadingCoeff_zero] at hh
    exact hh.symm
  obtain ⟨d,hd⟩ := conicLaurentSquareOrder hn he
  have hh : (f (algebraMap (Polynomial F) (RatFunc F) ((X - Polynomial.C r) * q))).order = 1 :=
    hb.1
  omega

theorem conicBranch_at_zero_ne {F : Type} [Field F] [Algebra ℂ F]
    (c : ConicParameters) :
    (conicBranch (F := F) c.val).eval 0 ≠ 0 := by
  rw [conicBranch_eval]
  letI : CharZero F := conicCharZero (algebraMap ℂ F)
  have hc : algebraMap ℂ F c.val ≠ 0 := (_root_.map_ne_zero _).2 c.property.1
  simp [hc]

theorem conicBranch_at_one_factor {F : Type} [Field F] [Algebra ℂ F]
    (c : ConicParameters) :
    ∃ q : Polynomial F, conicBranch c.val = (X - Polynomial.C 1) * q ∧ q.eval 1 ≠ 0 := by
  refine ⟨(X - Polynomial.C 4) * (X - Polynomial.C 9) *
    (X - Polynomial.C (algebraMap ℂ F c.val ^ 2)), ?_, ?_⟩
  · simp [conicBranch, mul_assoc]
  · have h1 : (algebraMap ℂ F c.val)^2 ≠ 1 := by
      rw [← map_pow, ← map_one (algebraMap ℂ F)]
      exact (algebraMap ℂ F).injective.ne c.property.2.1
    have h4 : (1 : F) ≠ 4 := by
      simpa only [map_one,map_ofNat] using
        (algebraMap ℂ F).injective.ne (by norm_num : (1 : ℂ) ≠ 4)
    have h9 : (1 : F) ≠ 9 := by
      simpa only [map_one, map_ofNat] using
        (algebraMap ℂ F).injective.ne (by norm_num : (1 : ℂ) ≠ 9)
    simp only [eval_mul, eval_sub, eval_X, eval_C]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h4) (sub_ne_zero.mpr h9))
      (sub_ne_zero.mpr h1.symm)

theorem conicCoverBranch_one_factor {F : Type} [Field F] [Algebra ℂ F]
    (c : ConicParameters) :
    ∃ q : Polynomial F, conicCoverBranch c.val = (X - Polynomial.C 1) * q ∧ q.eval 1 ≠ 0 := by
  obtain ⟨q,hq,hqr⟩ := conicBranch_at_one_factor (F := F) c
  refine ⟨(X + 1) * q.comp (X^2), ?_, ?_⟩
  · simp only [conicCoverBranch, hq, mul_comp, sub_comp, X_comp, C_comp, map_one, one_comp]
    ring
  · have ht : (1 : F) + 1 ≠ 0 := by
      simpa only [map_add, map_one, map_zero] using (algebraMap ℂ F).injective.ne (by norm_num : (1:ℂ)+1 ≠ 0)
    simp [ht, hqr, eval_comp]

noncomputable def conicResidueRadicand (F : Type) [Field F] [Algebra ℂ F]
    (c : ConicParameters) : RatFunc F :=
  algebraMap (Polynomial F) _ (X * conicBranch c.val)

noncomputable def conicCoverRadicand (F : Type) [Field F] [Algebra ℂ F]
    (c : ConicParameters) : RatFunc F :=
  algebraMap (Polynomial F) _ (conicCoverBranch c.val)

theorem conicResidue_nonsquare {F : Type} [Field F] [Algebra ℂ F] (c : ConicParameters)
    (z : RatFunc F) : z ^ 2 ≠ conicResidueRadicand F c := by
  simpa [conicResidueRadicand] using conicRat_nonsquare_at_root (0 : F)
    (conicBranch c.val) (conicBranch_at_zero_ne c) z

theorem conicCover_nonsquare {F : Type} [Field F] [Algebra ℂ F] (c : ConicParameters)
    (z : RatFunc F) : z ^ 2 ≠ conicCoverRadicand F c := by
  obtain ⟨q,hq,hqr⟩ := conicCoverBranch_one_factor (F := F) c
  rw [conicCoverRadicand, hq]
  exact conicRat_nonsquare_at_root 1 q hqr z

abbrev ConicResidueField (F : Type) [Field F] [Algebra ℂ F] (c : ConicParameters) :=
  QuadraticAlgebra (RatFunc F) (conicResidueRadicand F c) 0

abbrev ConicCoverField (F : Type) [Field F] [Algebra ℂ F] (c : ConicParameters) :=
  QuadraticAlgebra (RatFunc F) (conicCoverRadicand F c) 0

noncomputable instance conicResidueField_field (F : Type) [Field F] [Algebra ℂ F]
    (c : ConicParameters) : Field (ConicResidueField F c) := by
  letI : Fact (∀ u : RatFunc F, u ^ 2 ≠ conicResidueRadicand F c + 0 * u) :=
    ⟨fun z => by simpa using conicResidue_nonsquare c z⟩
  exact QuadraticAlgebra.instField

noncomputable instance conicCoverField_field (F : Type) [Field F] [Algebra ℂ F]
    (c : ConicParameters) : Field (ConicCoverField F c) := by
  letI : Fact (∀ u : RatFunc F, u ^ 2 ≠ conicCoverRadicand F c + 0 * u) :=
    ⟨fun z => by simpa using conicCover_nonsquare c z⟩
  exact QuadraticAlgebra.instField

theorem conicResidue_u_nonsquare {F : Type} [Field F] [CharZero F] [Algebra ℂ F]
    (c : ConicParameters) (z : ConicResidueField F c) :
    z ^ 2 ≠ algebraMap (RatFunc F) (ConicResidueField F c) RatFunc.X := by
  intro h
  have hX (z : RatFunc F) : z ^ 2 ≠ RatFunc.X := by
    simpa [RatFunc.algebraMap_X] using conicRat_nonsquare_at_root (0 : F) 1 (by simp) z
  rcases conicQuad_square_cases _ _ h with hz | hz
  · exact hX z.re hz.2
  · let p : RatFunc F := algebraMap (Polynomial F) _ (conicBranch c.val)
    have he : RatFunc.X * (p * z.im ^ 2) = RatFunc.X := by
      simpa only [conicResidueRadicand, map_mul, RatFunc.algebraMap_X, mul_assoc, p] using hz.2
    have hxn : (RatFunc.X : RatFunc F) ≠ 0 := by
      rw [← RatFunc.algebraMap_X]
      intro h
      exact X_ne_zero ((IsFractionRing.injective (Polynomial F) (RatFunc F))
        (h.trans (map_zero (algebraMap (Polynomial F) (RatFunc F))).symm))
    have hp : p * z.im ^ 2 = 1 := mul_left_cancel₀ hxn (he.trans (mul_one _).symm)
    have hs : (p*z.im)^2 = p := by linear_combination p * hp
    obtain ⟨q,hq,hqr⟩ := conicBranch_at_one_factor (F := F) c
    apply conicRat_nonsquare_at_root 1 q hqr (p*z.im)
    simpa [p,hq] using hs

end OMA

namespace OMA

open Polynomial

set_option maxHeartbeats 600000 in
theorem conicSquarePoint_forward {n : ℕ} (f g : RationalConicBundle n)
    {α : RationalFunctionField n ≃ₐ[ℂ] RationalFunctionField n}
    {β : RationalFunctionField (n+1) ≃ₐ[ℂ] RationalFunctionField (n+1)}
    (h : β.toAlgHom.comp f.val = g.val.comp α.toAlgHom)
    {a b a' b' : RationalFunctionField n}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hf : letI : Algebra (RationalFunctionField n) (RationalFunctionField (n+1)) :=
            f.val.toRingHom.toAlgebra
          ∃ x y, y ^ 2 = f.val a * x ^ 2 + f.val b ∧
            Transcendental (RationalFunctionField n) x ∧
            IntermediateField.adjoin (RationalFunctionField n) {x,y} = ⊤)
    (hg : ∃ x y, y ^ 2 = g.val a' * x ^ 2 + g.val b')
    {M : Type} [Field M] [CharZero M] (j : RationalFunctionField n →+* M)
    (hp : conicPoint (j a) (j b)) :
    conicPoint (j (α.symm a')) (j (α.symm b')) := by
  let K := RationalFunctionField n
  let L := RationalFunctionField (n+1)
  letI : Algebra K L := f.val.toRingHom.toAlgebra
  letI : Algebra K M := j.toAlgebra
  obtain ⟨x,y,he,ht,hgen⟩ := hf
  obtain ⟨x',y',he'⟩ := hg
  obtain ⟨u,v,hu,huv⟩ := conicPoint_parametrize ((map_ne_zero j).2 ha)
    ((map_ne_zero j).2 hb) hp
  have huv' : v ^ 2 = algebraMap K (RatFunc M) a * u ^ 2 + algebraMap K _ b := by
    rw [IsScalarTower.algebraMap_apply K M (RatFunc M), IsScalarTower.algebraMap_apply K M (RatFunc M)]
    exact huv
  obtain ⟨φ⟩ := conicGeneric_embed ha hb ht he hgen (Transcendental.of_tower_top K hu) huv'
  have hβ (z : K) : β.symm (g.val z) = f.val (α.symm z) := by
    apply β.injective
    rw [β.apply_symm_apply]
    have hz := DFunLike.congr_fun h (α.symm z)
    change β (f.val (α.symm z)) = g.val (α (α.symm z)) at hz
    rw [α.apply_symm_apply] at hz
    exact hz.symm
  have hh := congrArg β.symm he'
  simp only [map_mul, map_add, map_pow, hβ] at hh
  have hq := congrArg φ hh
  have hφ (z : K) : φ (f.val z) = algebraMap M (RatFunc M) (j z) :=
    (φ.commutes z).trans (IsScalarTower.algebraMap_apply K M (RatFunc M) z)
  simp only [map_mul, map_add, map_pow, hφ] at hq
  exact conicPoint_specialize ⟨φ (β.symm x'),φ (β.symm y'),hq⟩

noncomputable def conicFamilyU (k : ℕ) : RationalFunctionField (k+2) :=
  conicCoord (Fin.succ 0)

noncomputable def conicFamilyT (k : ℕ) : RationalFunctionField (k+2) :=
  conicCoord 0

noncomputable def conicFamilyDelta (k : ℕ) (c : ConicParameters) : RationalFunctionField (k+2) :=
  (conicBranch c.val).eval (conicFamilyU k) - (conicFamilyT k)^2 / conicFamilyU k

theorem conicTail_branch_eval (k : ℕ) (c : ℂ) (u : RationalFunctionField k) :
    conicTail k ((conicBranch c).eval u) = (conicBranch c).eval (conicTail k u) := by
  simp only [conicBranch_eval, map_mul, map_sub, map_one, map_ofNat, map_pow, AlgHom.commutes]

theorem conicFamilyDelta_ne_zero (k : ℕ) (c : ConicParameters) : conicFamilyDelta k c ≠ 0 := by
  have h := conicPencilDelta_ne_zero
    (b := (conicBranch c.val).eval (conicCoord (0 : Fin (k+1))))
    (conicCoord_ne_zero (0 : Fin (k+1)))
  simpa only [conicTail_branch_eval, conicTail_coord, conicFamilyDelta, conicFamilyT, conicFamilyU] using h

theorem conicFamily_witness (k : ℕ) (c : ConicParameters) :
    let f := (conicFamily k c).val
    letI : Algebra (RationalFunctionField (k+2)) (RationalFunctionField (k+3)) :=
      f.toRingHom.toAlgebra
    ∃ x y, y ^ 2 = f (conicFamilyU k) * x ^ 2 + f (conicFamilyDelta k c) ∧
      Transcendental (RationalFunctionField (k+2)) x ∧
      IntermediateField.adjoin (RationalFunctionField (k+2)) {x,y} = ⊤ := by
  have h := conicPencil_witness
    (b := (conicBranch c.val).eval (conicCoord (0 : Fin (k+1))))
    (conicCoord_ne_zero (0 : Fin (k+1)))
  obtain ⟨x, y, hxy, hx, hgen⟩ := h
  refine ⟨x, y, ?_, hx, hgen⟩
  simpa only [conicTail_branch_eval, conicTail_coord, conicFamily, conicPencilBundle,
    conicFamilyDelta, conicFamilyT, conicFamilyU] using hxy

end OMA

namespace OMA

open Polynomial HahnSeries

theorem conicTranscendental_map {K L M : Type} [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M] (f : L →ₐ[K] M) {x : L} (h : Transcendental K x) :
    Transcendental K (f x) := by
  apply transcendental_iff_injective.mpr
  have he : aeval (f x) = f.comp (aeval x) := by
    apply Polynomial.algHom_ext
    simp
  rw [he]
  exact f.injective.comp (transcendental_iff_injective.mp h)

theorem conicLaurent_transcendental_of_square {F : Type} [Field F] {t : LaurentSeries F}
    (a : F) (ht : t^2 = algebraMap F _ a + single 1 1) :
    Transcendental F t := by
  intro h
  have hp := (h.pow 2).sub (isAlgebraic_algebraMap a)
  rw [ht, add_sub_cancel_left] at hp
  exact conicLaurentMonomialTranscendental 1 (by norm_num) hp

noncomputable def conicResidue_u {F : Type} [Field F] [Algebra ℂ F] (c : ConicParameters) :
    ConicResidueField F c :=
  algebraMap (RatFunc F) _ RatFunc.X

noncomputable def conicResidue_w {F : Type} [Field F] [Algebra ℂ F] (c : ConicParameters) :
    ConicResidueField F c :=
  QuadraticAlgebra.omega

theorem conicResidue_w_sq {F : Type} [Field F] [Algebra ℂ F] (c : ConicParameters) :
    (conicResidue_w (F := F) c)^2 =
      conicResidue_u c * (conicBranch c.val).eval (conicResidue_u c) := by
  rw [conicResidue_w, conicQuad_omega_sq]
  change algebraMap (RatFunc F) (ConicResidueField F c)
    (algebraMap (Polynomial F) (RatFunc F) (X * conicBranch c.val)) = _
  simp only [map_mul, RatFunc.algebraMap_X, conicResidue_u]
  congr 1
  have h : (IsScalarTower.toAlgHom F (RatFunc F) (ConicResidueField F c)).comp
      (IsScalarTower.toAlgHom F (Polynomial F) (RatFunc F)) =
        aeval (conicResidue_u (F := F) c) := by
    apply Polynomial.algHom_ext
    simp [conicResidue_u, RatFunc.algebraMap_X]
  have hh := DFunLike.congr_fun h (conicBranch (F := F) c.val)
  exact hh.trans (conicBranch_aeval c.val _)

set_option synthInstance.maxHeartbeats 140000 in
theorem conicCover_map {F : Type} [Field F] [Algebra ℂ F] (c : ConicParameters) :
    ∃ (j : ConicResidueField F c →ₐ[F] ConicCoverField F c) (s : ConicCoverField F c),
      j (conicResidue_u c) = s^2 := by
  let E := ConicCoverField F c
  let R := RatFunc F
  let s : E := algebraMap R E RatFunc.X
  let w : E := QuadraticAlgebra.omega
  have hs : Transcendental F s := conicTranscendental_map
    (IsScalarTower.toAlgHom F R E) RatFunc.transcendental_X
  have hs2 : Transcendental F (s^2) := fun h => hs (IsAlgebraic.of_pow (by decide) h)
  let f : R →ₐ[F] E := conicRatEval hs2
  have h₀ : w^2 = aeval (s^2) (conicBranch (F := F) c.val) := by
    rw [show w^2 = algebraMap R E (conicCoverRadicand F c) from conicQuad_omega_sq _]
    change algebraMap R E (algebraMap (Polynomial F) R (conicCoverBranch c.val)) = _
    have h : (IsScalarTower.toAlgHom F R E).comp
        (IsScalarTower.toAlgHom F (Polynomial F) R) = aeval s := by
      apply Polynomial.algHom_ext
      change algebraMap R E (algebraMap (Polynomial F) R X) = aeval s X
      rw [aeval_X]
      change algebraMap R E (algebraMap (Polynomial F) (RatFunc F) X) =
        algebraMap R E RatFunc.X
      rw [RatFunc.algebraMap_X]
    have he := DFunLike.congr_fun h (conicCoverBranch (F := F) c.val)
    exact he.trans (by simp [conicCoverBranch, Polynomial.aeval_comp])
  have hw : (s*w)^2 = f (conicResidueRadicand F c) := by
    change (s*w)^2 = f (algebraMap (Polynomial F) R (X * conicBranch c.val))
    rw [mul_pow, h₀]
    have he := conicRatEval_polynomial hs2 (X * conicBranch c.val)
    change f _ = _ at he
    rw [he, map_mul, aeval_X]
  let g := conicQuadAlong f (s*w) hw
  refine ⟨g,s,?_⟩
  change f RatFunc.X + f 0 * (s*w) = s^2
  rw [map_zero, zero_mul, add_zero]
  exact conicRatEval_X hs2

abbrev ConicConst (k : ℕ) := AlgebraicClosure (RationalFunctionField k)

set_option synthInstance.maxHeartbeats 120000 in
theorem conicSource_map (k : ℕ) (c : ConicParameters) :
    ∃ j : RationalFunctionField (k+2) →ₐ[ℂ] LaurentSeries (ConicResidueField (ConicConst k) c),
      j (conicFamilyU k) = algebraMap _ _ (conicResidue_u (F := ConicConst k) c) ∧
      j (conicFamilyT k)^2 =
        algebraMap _ _ ((conicResidue_w (F := ConicConst k) c)^2) + single 1 1 := by
  let F := ConicConst k
  let E := ConicResidueField F c
  let S := LaurentSeries E
  letI : CharZero E := conicCharZero (algebraMap ℂ E)
  let u : E := conicResidue_u c
  let w : E := conicResidue_w c
  have hu : Transcendental (RationalFunctionField k) u :=
    Transcendental.of_tower_top (RationalFunctionField k)
      (conicTranscendental_map (IsScalarTower.toAlgHom F (RatFunc F) E) RatFunc.transcendental_X)
  have hwn : w ≠ 0 := by
    intro h
    have hh := congrArg QuadraticAlgebra.im h
    change (1 : RatFunc F) = 0 at hh
    exact one_ne_zero hh
  have h₁ := conicLaurent_add_constant (pow_ne_zero 2 hwn)
    (s := (single 1 1 : S)) ((conicLaurentBound_iff _ _).mpr
      (Or.inr (by rw [order_single one_ne_zero])))
  have h₂ : (algebraMap E S (w^2) + single 1 1) ≠ 0 := by
    intro h
    have hh := h₁.2
    rw [h, HahnSeries.leadingCoeff_zero] at hh
    exact pow_ne_zero 2 hwn hh.symm
  obtain ⟨t,ht⟩ := conicLaurentSquare_unit _ h₂ h₁.1 w h₁.2.symm
  have htr := conicLaurent_transcendental_of_square _ ht
  let K := RationalFunctionField (k+1)
  let p : K →ₐ[ℂ] E := ((conicRatEval hu).restrictScalars ℂ).comp (conicHeadEquiv k).symm.toAlgHom
  letI : Algebra K E := p.toRingHom.toAlgebra
  letI : IsScalarTower ℂ K E := IsScalarTower.of_algebraMap_eq fun z => (p.commutes z).symm
  letI : Algebra K S := inferInstanceAs (Algebra K (LaurentSeries E))
  letI : @IsScalarTower K E S (inferInstance : Algebra K E).toSMul
      (inferInstance : Algebra E S).toSMul (inferInstance : Algebra K S).toSMul :=
    conicLaurent_tower K E
  letI : @IsScalarTower ℂ K S (inferInstance : Algebra ℂ K).toSMul
      (inferInstance : Algebra K S).toSMul (inferInstance : Algebra ℂ S).toSMul :=
    IsScalarTower.of_algebraMap_eq fun z => by
      rw [IsScalarTower.algebraMap_apply ℂ E S, IsScalarTower.algebraMap_apply K E S]
      change algebraMap E S (algebraMap ℂ E z) = algebraMap E S (p (algebraMap ℂ K z))
      rw [p.commutes]
  have htr' : Transcendental K t := Transcendental.of_tower_top K htr
  let q := conicRatEval htr'
  let j := (q.restrictScalars ℂ).comp (conicHeadEquiv (k+1)).symm.toAlgHom
  refine ⟨j, ?_, ?_⟩
  · have hh : conicFamilyU k = conicTail (k+1) (conicCoord 0) := (conicTail_coord _).symm
    change q ((conicHeadEquiv (k+1)).symm (conicFamilyU k)) = _
    rw [hh, conicHeadEquiv_symm_tail, q.commutes]
    rw [IsScalarTower.algebraMap_apply K E (LaurentSeries E)]
    change algebraMap E S (p (conicCoord 0)) = _
    change algebraMap E S (conicRatEval hu ((conicHeadEquiv k).symm (conicCoord 0))) =
      algebraMap E S u
    rw [conicHeadEquiv_symm_coord, conicRatEval_X hu]
  · have hj : j (conicFamilyT k) = t := by
      change q ((conicHeadEquiv (k+1)).symm (conicFamilyT k)) = _
      rw [conicFamilyT, conicHeadEquiv_symm_coord]
      exact conicRatEval_X htr'
    rw [hj,ht]

end OMA

namespace OMA

open Polynomial HahnSeries

theorem conicFamily_point_equiv {k : ℕ} (c d : ConicParameters)
    {α : RationalFunctionField (k+2) ≃ₐ[ℂ] RationalFunctionField (k+2)}
    {β : RationalFunctionField (k+3) ≃ₐ[ℂ] RationalFunctionField (k+3)}
    (h : β.toAlgHom.comp (conicFamily k c).val = (conicFamily k d).val.comp α.toAlgHom)
    {M : Type} [Field M] [CharZero M] (j : RationalFunctionField (k+2) →+* M) :
    conicPoint (j (α (conicFamilyU k))) (j (α (conicFamilyDelta k c))) ↔
      conicPoint (j (conicFamilyU k)) (j (conicFamilyDelta k d)) := by
  let f := conicFamily k c
  let g := conicFamily k d
  have ha : conicFamilyU k ≠ 0 := conicCoord_ne_zero _
  have hf := conicFamily_witness k c
  have hg := conicFamily_witness k d
  have hf' : ∃ x y, y^2 = f.val (conicFamilyU k) * x^2 + f.val (conicFamilyDelta k c) := by
    obtain ⟨x,y,hxy,-,-⟩ := hf
    exact ⟨x,y,hxy⟩
  have hg' : ∃ x y, y^2 = g.val (conicFamilyU k) * x^2 + g.val (conicFamilyDelta k d) := by
    obtain ⟨x,y,hxy,-,-⟩ := hg
    exact ⟨x,y,hxy⟩
  have hs : β.symm.toAlgHom.comp g.val = f.val.comp α.symm.toAlgHom := by
    apply AlgHom.ext
    intro x
    change β.symm (g.val x) = f.val (α.symm x)
    apply β.injective
    have hh := DFunLike.congr_fun h (α.symm x)
    change β (f.val (α.symm x)) = g.val (α (α.symm x)) at hh
    simpa only [α.apply_symm_apply, β.apply_symm_apply] using hh.symm
  constructor
  · intro hp
    have he := conicSquarePoint_forward f g h ha (conicFamilyDelta_ne_zero k c) hf hg'
      (j.comp α.toRingEquiv.toRingHom) hp
    change conicPoint (j (α (α.symm (conicFamilyU k))))
      (j (α (α.symm (conicFamilyDelta k d)))) at he
    simpa only [α.apply_symm_apply] using he
  · intro hp
    exact conicSquarePoint_forward g f hs ha (conicFamilyDelta_ne_zero k d) hg hf' j hp

theorem conicBranch_map_eval {K L : Type} [Field K] [Field L] [Algebra ℂ K] [Algebra ℂ L]
    (j : K →ₐ[ℂ] L) (c : ℂ) (u : K) :
    j ((conicBranch c).eval u) = (conicBranch c).eval (j u) := by
  simp only [conicBranch_eval, map_mul, map_sub, map_one, map_ofNat, map_pow, j.commutes]

theorem conicLaurentRamify_uniformizer {F : Type} [Field F] :
    conicLaurentRamify F (single 1 1) = ((single 1 1 : LaurentSeries F))^2 := by
  rw [conicLaurentRamify_apply, embDomain_single, pow_two, single_mul_single, mul_one]
  congr 1

theorem conicLaurentMap_C {F E : Type} [Field F] [Field E] (f : F →+* E) (x : F) :
    conicLaurentMap f (algebraMap F (LaurentSeries F) x) = algebraMap E (LaurentSeries E) (f x) := by
  rw [conicLaurent_C, conicLaurent_C]
  ext i
  change f ((single 0 x : LaurentSeries F).coeff i) = (single 0 (f x) : LaurentSeries E).coeff i
  by_cases h : i = 0
  · subst i
    rw [coeff_single_same, coeff_single_same]
  · rw [coeff_single_of_ne h, coeff_single_of_ne h, map_zero]

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 900000 in
theorem conicSquare_to_cover (k : ℕ) {c d : ConicParameters}
    (h : SquareEquivalent (conicFamily k c) (conicFamily k d)) :
    ∃ x y : ConicCoverField (ConicConst k) d,
      x ∉ Set.range (algebraMap (ConicConst k) _) ∧
        y^2 = aeval x (conicCoverBranch (F := ConicConst k) c.val) := by
  obtain ⟨α,β,hcomm⟩ := h
  let F := ConicConst k
  let E := ConicResidueField F d
  let H := ConicCoverField F d
  letI : CharZero E := conicCharZero (algebraMap ℂ E)
  letI : CharZero H := conicCharZero (algebraMap ℂ H)
  let ε : LaurentSeries E := single 1 1
  let u := conicResidue_u (F := F) d
  let a := algebraMap E (LaurentSeries E) u
  obtain ⟨j,hju,hjt⟩ := conicSource_map k d
  obtain ⟨l,s,hs⟩ := conicCover_map (F := F) d
  letI : Algebra E H := l.toRingHom.toAlgebra
  letI : IsScalarTower F E H := IsScalarTower.of_algebraMap_eq fun t => (l.commutes t).symm
  have hun : u ≠ 0 := by
    intro h
    apply conicResidue_u_nonsquare (F := F) d 0
    change (0 : E)^2 = u
    rw [h]
    norm_num
  have ha : a ≠ 0 := (_root_.map_ne_zero (algebraMap E (LaurentSeries E))).2 hun
  have hD : j (conicFamilyDelta k d) = -ε/a := by
    rw [conicFamilyDelta,map_sub, map_div₀, conicBranch_map_eval, map_pow, hju, hjt]
    change (conicBranch d.val).eval a - (algebraMap E _ ((conicResidue_w (F := F) d)^2)+ε)/a = _
    rw [conicResidue_w_sq, map_mul]
    have hb : algebraMap E (LaurentSeries E) ((conicBranch d.val).eval u) =
        (conicBranch d.val).eval a :=
      conicBranch_map_eval (IsScalarTower.toAlgHom ℂ E (LaurentSeries E)) d.val u
    rw [hb]
    field_simp
    ring
  have hn : ¬ conicPoint (j (conicFamilyU k)) (j (conicFamilyDelta k d)) := by
    rw [hju,hD]
    change ¬ conicPoint a (-ε/a)
    have hao : a.order = 0 := by rw [show a = single 0 u from conicLaurent_C u, order_single hun]
    have hal : a.leadingCoeff = u := by
      rw [show a = single 0 u from conicLaurent_C u, conicLaurentLeading_single _ hun]
    have hε : ε ≠ 0 := by simp [ε]
    have hεo : ε.order = 1 := order_single one_ne_zero
    rintro ⟨x,y,hxy⟩
    apply conicLaurent_nopoint a (-ε/a) x y ha hao
      (by rw [hal]; exact conicResidue_u_nonsquare d)
      (div_ne_zero (neg_ne_zero.mpr hε) ha) ⟨0, ?_⟩ hxy
    rw [div_eq_mul_inv, order_mul (neg_ne_zero.mpr hε) (inv_ne_zero ha),
      order_neg, hεo, conicLaurent_order_inv ha, hao]
    norm_num
  let jR := (conicLaurentRamify E).comp j.toRingHom
  have hr : conicPoint (jR (conicFamilyU k)) (jR (conicFamilyDelta k d)) := by
    let a' := conicLaurentRamify E a
    have ha' : a' ≠ 0 := (map_ne_zero (conicLaurentRamify E)).2 ha
    refine ⟨ε/a',0,?_⟩
    change (0 : LaurentSeries E)^2 =
      conicLaurentRamify E (j (conicFamilyU k)) * (ε/a')^2 +
        conicLaurentRamify E (j (conicFamilyDelta k d))
    rw [hju,hD,map_div₀,map_neg,conicLaurentRamify_uniformizer]
    change (0 : LaurentSeries E)^2 = a'*(ε/a')^2 + -ε^2/a'
    field_simp
    ring
  let jH := (conicLaurentMap l.toRingHom).comp j.toRingHom
  have hh : conicPoint (jH (conicFamilyU k)) (jH (conicFamilyDelta k d)) := by
    apply conicLaurent_of_square_a _ _ ((map_ne_zero jH).2 (conicCoord_ne_zero (Fin.succ (0 : Fin (k+1)))))
    refine ⟨algebraMap H (LaurentSeries H) s, ?_⟩
    change _ = conicLaurentMap l.toRingHom (j (conicFamilyU k))
    rw [hju,conicLaurentMap_C,← map_pow,← hs]
    rfl
  let f := j.comp α.toAlgHom
  let u' := f (conicFamilyU k)
  let t' := f (conicFamilyT k)
  have hd : f (conicFamilyDelta k c) =
      (conicBranch c.val).eval u' - (t')^2/u' := by
    simp only [conicFamilyDelta, map_sub, map_div₀, map_pow, conicBranch_map_eval, u', t']
  have hu' : u' ≠ 0 := (map_ne_zero f).2 (conicCoord_ne_zero (Fin.succ (0 : Fin (k+1))))
  have ht' : t' ≠ 0 := (map_ne_zero f).2 (conicCoord_ne_zero (0 : Fin (k+2)))
  apply conicLaurent_extract (F := F) (E := E) (H := H) c (u := u') (t := t') hu' ht'
  · rw [← hd]
    exact (map_ne_zero (j.comp α.toAlgHom)).2 (conicFamilyDelta_ne_zero k c)
  · rw [← hd]
    exact fun hp => hn ((conicFamily_point_equiv c d hcomm j.toRingHom).mp hp)
  · rw [← hd]
    exact (conicFamily_point_equiv c d hcomm jR).mpr hr
  · rw [← hd]
    exact (conicFamily_point_equiv c d hcomm jH).mpr hh

end OMA

namespace OMA

open Polynomial HahnSeries

theorem conicLaurentDerivative_coeff {F : Type} [Field F] (p : LaurentSeries F) (i : ℤ) :
    (LaurentSeries.derivative F p).coeff i = ((i+1 : ℤ) : F) * p.coeff (i+1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  simp [Ring.choose_one_right, zsmul_eq_mul]

theorem conicLaurentDerivative_shift {F : Type} [Field F] (p : LaurentSeries F) (m : ℤ) :
    LaurentSeries.derivative F (single m 1 * p) =
      single (m-1) (m : F) * p + single m 1 * LaurentSeries.derivative F p := by
  ext i
  simp only [conicLaurentDerivative_coeff, coeff_single_mul, HahnSeries.coeff_add, one_mul]
  have h : i + 1 - m = i - (m-1) := by omega
  rw [← h, show i-m+1 = i+1-m by omega]
  push_cast
  ring

theorem conicLaurentDerivative_power {F : Type} [Field F] (p : PowerSeries F) :
    LaurentSeries.derivative F (HahnSeries.ofPowerSeries ℤ F p) =
      HahnSeries.ofPowerSeries ℤ F (PowerSeries.derivative F p) := by
  ext i
  rw [conicLaurentDerivative_coeff]
  by_cases hi : 0 ≤ i
  · lift i to ℕ using hi with n
    rw [← Int.natCast_succ, LaurentSeries.coeff_coe_powerSeries,
      LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_derivative]
    push_cast
    ring
  · by_cases hi' : i + 1 = 0
    · simp [hi', PowerSeries.coeff_coe, lt_of_not_ge hi]
    · have hlt : i+1 < 0 := by omega
      simp [PowerSeries.coeff_coe, lt_of_not_ge hi, hlt]

theorem conicLaurentDerivative_single {F : Type} [Field F] (i : ℤ) (r : F) :
    LaurentSeries.derivative F (single i r) = single (i-1) ((i : F)*r) := by
  ext n
  rw [conicLaurentDerivative_coeff, coeff_single, coeff_single]
  by_cases h : i = n+1
  · subst i
    simp
  · have h' : i-1 ≠ n := by omega
    simp [h, h', Ne.symm h, Ne.symm h']

theorem conicLaurentDerivative_mul {F : Type} [Field F] (p q : LaurentSeries F) :
    LaurentSeries.derivative F (p*q) =
      p * LaurentSeries.derivative F q + q * LaurentSeries.derivative F p := by
  let m := p.order
  let n := q.order
  let P := p.powerSeriesPart
  let Q := q.powerSeriesPart
  let I := HahnSeries.ofPowerSeries ℤ F
  have hp : p = single m 1 * I P := (LaurentSeries.single_order_mul_powerSeriesPart p).symm
  have hq : q = single n 1 * I Q := (LaurentSeries.single_order_mul_powerSeriesPart q).symm
  have hprod : p*q = single (m+n) 1 * I (P*Q) := by
    rw [hp,hq]
    change (single m 1 * I P) * (single n 1 * I Q) = _
    rw [show (single m (1 : F) * I P) * (single n 1 * I Q) =
      (single m 1 * single n 1) * (I P * I Q) by ring, single_mul_single, mul_one, map_mul]
  rw [hprod,hp,hq,conicLaurentDerivative_shift,conicLaurentDerivative_shift,
    conicLaurentDerivative_shift]
  change single (m+n-1) (((m+n : ℤ) : F)) * I (P*Q) +
      single (m+n) 1 * LaurentSeries.derivative F (I (P*Q)) = _
  rw [conicLaurentDerivative_power, conicLaurentDerivative_power, conicLaurentDerivative_power,
    Derivation.leibniz]
  simp only [smul_eq_mul, map_add, map_mul]
  rw [show (single (m+n-1) (((m+n : ℤ) : F)) : LaurentSeries F) =
      single (m-1) (m:F) * single n 1 + single m 1 * single (n-1) (n:F) by
        rw [single_mul_single, single_mul_single, mul_one, one_mul,
          show m-1+n = m+n-1 by omega, show m+(n-1)=m+n-1 by omega]
        ext k
        simp only [HahnSeries.coeff_add,coeff_single]
        split <;> simp_all [Int.cast_add],
    show (single (m+n) (1:F) : LaurentSeries F) = single m 1 * single n 1 by
      rw [single_mul_single, mul_one]]
  ring

noncomputable def conicLaurentD (F : Type) [Field F] :
    Derivation F (LaurentSeries F) (LaurentSeries F) where
  toLinearMap := by
    refine @LinearMap.mk F F _ _ (RingHom.id F) (LaurentSeries F) (LaurentSeries F)
      _ _ (inferInstance : Algebra F (LaurentSeries F)).toModule
      (inferInstance : Module F (LaurentSeries F))
      ⟨(LaurentSeries.derivative F (V := F)).toFun,
        fun p q => (LaurentSeries.derivative F (V := F)).map_add p q⟩ ?_
    intro r p
    rw [RingHom.id_apply, Algebra.smul_def r p,
      LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.single_zero_mul_eq_smul]
    exact (LaurentSeries.derivative F (V := F)).map_smul r p
  map_one_eq_zero' := by
    change LaurentSeries.derivative F (1 : LaurentSeries F) = 0
    rw [show (1 : LaurentSeries F) = single (0:ℤ) (1:F) by simp, conicLaurentDerivative_single]
    simp
  leibniz' p q := by
    change LaurentSeries.derivative F (p*q) = p * LaurentSeries.derivative F q +
      q * LaurentSeries.derivative F p
    rw [conicLaurentDerivative_mul, mul_comm q, add_comm]

theorem conicLaurentD_bound {F : Type} [Field F] {s : LaurentSeries F} {m : ℤ}
    (hs : conicLaurentBound m s) : conicLaurentBound (m-1) (conicLaurentD F s) := by
  change ((m-1 : ℤ) : WithTop ℤ) ≤ _
  rw [le_orderTop_iff_forall]
  intro i hi
  change (LaurentSeries.derivative F s).coeff i = 0
  rw [conicLaurentDerivative_coeff,
    coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by exact_mod_cast (show i+1 < m by
      have hh : i < m-1 := by exact_mod_cast hi
      omega)) hs), mul_zero]

theorem conicLaurentD_regular {F : Type} [Field F] {s : LaurentSeries F}
    (hs : conicLaurentBound 0 s) : conicLaurentBound 0 (conicLaurentD F s) := by
  let u := s - algebraMap F (LaurentSeries F) (s.coeff 0)
  have he : conicLaurentD F s = conicLaurentD F u := by simp [u, Derivation.map_sub]
  rw [he]
  simpa only [sub_self] using conicLaurentD_bound (s := u) (m := 1) (conicLaurent_gap hs)

theorem conicLaurentD_eq_zero {F : Type} [Field F] [CharZero F] {s : LaurentSeries F}
    (h : conicLaurentD F s = 0) : s = algebraMap F (LaurentSeries F) (s.coeff 0) := by
  ext i
  by_cases hi : i = 0
  · simp [hi, conicLaurent_C]
  · have hh := congrArg (fun p : LaurentSeries F => p.coeff (i-1)) h
    change (LaurentSeries.derivative F s).coeff (i-1) = _ at hh
    rw [conicLaurentDerivative_coeff, sub_add_cancel] at hh
    have hc : (i : F) ≠ 0 := by exact_mod_cast hi
    have hz : s.coeff i = 0 := (mul_eq_zero.mp hh).resolve_left hc
    simp [hz, conicLaurent_C, coeff_single, hi, Ne.symm hi]

end OMA

namespace OMA

open Polynomial HahnSeries

def conicCoverRoots {F : Type} [Field F] [Algebra ℂ F] (c : ConicParameters) : Multiset F :=
  ([1,-1,2,-2,3,-3,algebraMap ℂ F c.val,-algebraMap ℂ F c.val] : List F)

theorem conicCoverParameter_ne {F : Type} [Field F] [Algebra ℂ F]
    (c : ConicParameters) :
    let a := algebraMap ℂ F c.val
    a ≠ 0 ∧ a ≠ 1 ∧ a ≠ -1 ∧ a ≠ 2 ∧ a ≠ -2 ∧ a ≠ 3 ∧ a ≠ -3 ∧ a ≠ -a := by
  let f := algebraMap ℂ F
  have h (z : ℂ) (hz : z^2 = 1 ∨ z^2 = 4 ∨ z^2 = 9) : f c.val ≠ f z := by
    intro he
    have hh := f.injective he
    rcases hz with hz | hz | hz
    · exact c.property.2.1 (hh ▸ hz)
    · exact c.property.2.2.1 (hh ▸ hz)
    · exact c.property.2.2.2 (hh ▸ hz)
  have he : c.val ≠ -c.val := by
    intro hh
    apply c.property.1
    linear_combination hh / 2
  exact ⟨(map_ne_zero f).2 c.property.1,
    by simpa [f] using h 1 (by norm_num),
    by simpa [f] using h (-1) (by norm_num),
    by simpa only [f, map_ofNat] using h 2 (by norm_num),
    by simpa only [f, map_neg, map_ofNat] using h (-2) (by norm_num),
    by simpa only [f, map_ofNat] using h 3 (by norm_num),
    by simpa only [f, map_neg, map_ofNat] using h (-3) (by norm_num),
    by simpa [f] using f.injective.ne he⟩

theorem conicCoverRoots_nodup {F : Type} [Field F] [CharZero F] [Algebra ℂ F]
    (c : ConicParameters) : (conicCoverRoots (F := F) c).Nodup := by
  classical
  obtain ⟨h0,h1,h1',h2,h2',h3,h3',hneg⟩ := conicCoverParameter_ne (F := F) c
  simp only [conicCoverRoots, Multiset.coe_nodup, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, not_or, and_true]
  have j1 : (1 : F) ≠ -(algebraMap ℂ F c.val) := fun h => h1' (by linear_combination h)
  have j2 : (2 : F) ≠ -(algebraMap ℂ F c.val) := fun h => h2' (by linear_combination h)
  have j3 : (3 : F) ≠ -(algebraMap ℂ F c.val) := fun h => h3' (by linear_combination h)
  norm_num [h1, h1', h2, h2', h3, h3', Ne.symm h1, Ne.symm h1', Ne.symm h2,
    Ne.symm h2', Ne.symm h3, Ne.symm h3', hneg, j1, j2, j3, neg_eq_iff_eq_neg]

theorem conicCoverBranch_prod {F : Type} [Field F] [Algebra ℂ F]
    (c : ConicParameters) :
    conicCoverBranch (F := F) c.val =
      ((conicCoverRoots c).map (fun r : F => X - Polynomial.C r)).prod := by
  simp only [conicCoverBranch, conicBranch, conicCoverRoots, mul_comp, sub_comp,
    X_comp, C_comp, one_comp, Multiset.map_coe, List.map_cons, List.map_nil,
    Multiset.prod_coe, List.prod_cons, List.prod_nil, map_neg, map_one]
  have h4 : Polynomial.C (4 : F) = (Polynomial.C (2 : F)) ^ 2 := by
    rw [← map_pow, show (2 : F)^2 = 4 by ring]
  have h9 : Polynomial.C (9 : F) = (Polynomial.C (3 : F)) ^ 2 := by
    rw [← map_pow, show (3 : F)^2 = 9 by ring]
  simp only [h4, h9, map_pow]
  ring

theorem conicCoverBranch_factor {F : Type} [Field F] [CharZero F] [Algebra ℂ F]
    (c : ConicParameters) (r : F) :
    ((conicCoverBranch (F := F) c.val).eval r ≠ 0) ∨
      ∃ q : Polynomial F, conicCoverBranch c.val = (X - Polynomial.C r)*q ∧
        q.eval r ≠ 0 := by
  classical
  let R := conicCoverRoots (F := F) c
  have he (S : Multiset F) (hr : r ∉ S) :
      (((S.map (fun v => X-Polynomial.C v)).prod : Polynomial F)).eval r ≠ 0 := by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons a S ih =>
      simp only [Multiset.mem_cons, not_or] at hr
      simpa only [Multiset.map_cons, Multiset.prod_cons, eval_mul, eval_sub, eval_X, eval_C]
        using mul_ne_zero (sub_ne_zero.mpr hr.1) (ih hr.2)
  by_cases hr : r ∈ R
  · right
    refine ⟨((R.erase r).map (fun v => X-Polynomial.C v)).prod, ?_,
      he _ (by
        have hn := conicCoverRoots_nodup (F := F) c
        have hn' : (r ::ₘ R.erase r).Nodup := by
          rw [Multiset.cons_erase hr]
          exact hn
        exact (Multiset.nodup_cons.mp hn').1)⟩
    rw [conicCoverBranch_prod, show conicCoverRoots (F := F) c = r ::ₘ R.erase r from
      (Multiset.cons_erase hr).symm]
    simp
  · left
    rw [conicCoverBranch_prod]
    exact he R hr

theorem conicCoverBranch_eval_pole {F : Type} [Field F] [Algebra ℂ F]
    (c : ConicParameters) {x : LaurentSeries F} (hx : x.order < 0) :
    let a := aeval x (conicCoverBranch (F := F) c.val)
    a ≠ 0 ∧ a.order = 8 * x.order := by
  have h (S : Multiset F) :
      let a := aeval x ((S.map (fun r => X - Polynomial.C r)).prod)
      a ≠ 0 ∧ a.order = (S.card : ℤ) * x.order := by
    induction S using Multiset.induction_on with
    | empty => simp [order_one]
    | cons r R ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub, aeval_X, aeval_C]
      have h := (conicLaurent_factor_pole hx r).1
      have hn : x - algebraMap F (LaurentSeries F) r ≠ 0 := by
        intro he
        rw [he,order_zero] at h
        omega
      refine ⟨mul_ne_zero hn ih.1, ?_⟩
      rw [order_mul hn ih.1, h, ih.2]
      simp [add_mul, add_comm]
  rw [conicCoverBranch_prod]
  simpa [conicCoverRoots] using h (conicCoverRoots (F := F) c)

theorem conicCoverBranch_degree {F : Type} [Field F] [Algebra ℂ F]
    (c : ConicParameters) :
    (conicCoverBranch (F := F) c.val).natDegree = 8 ∧
    (conicCoverBranch (F := F) c.val).Monic := by
  have h (S : Multiset F) :
      let p := (S.map (fun r => X - Polynomial.C r)).prod
      p.natDegree = S.card ∧ p.Monic := by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons r R ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
      have h := monic_X_sub_C r
      exact ⟨by rw [h.natDegree_mul ih.2, natDegree_X_sub_C, ih.1, Nat.add_comm],
        h.mul ih.2⟩
  rw [conicCoverBranch_prod]
  simpa [conicCoverRoots] using h (conicCoverRoots (F := F) c)

theorem conicCoverDifferential_regular {F : Type} [Field F] [CharZero F] [Algebra ℂ F]
    (c : ConicParameters) {x y : LaurentSeries F} (hy : y ≠ 0)
    (hxy : y^2 = aeval x (conicCoverBranch (F := F) c.val))
    (j : ℕ) (hj : j ≤ 2) :
    conicLaurentBound 0 (x^j * conicLaurentD F x / y) := by
  by_cases h : x.order < 0
  · have hxn : x ≠ 0 := by rintro rfl; simp at h
    have hyo : y.order = 4*x.order := by
      have h' := (conicCoverBranch_eval_pole c h).2
      rw [← hxy,pow_two,order_mul hy hy] at h'
      omega
    by_cases hz : conicLaurentD F x = 0
    · simp [conicLaurentBound,hz]
    have hδ := ((conicLaurentBound_iff _ _).mp
      (conicLaurentD_bound ((conicLaurentBound_iff _ _).mpr (Or.inr (le_refl x.order))))).resolve_left hz
    refine (conicLaurentBound_iff _ _).mpr (Or.inr ?_)
    rw [div_eq_mul_inv, order_mul (mul_ne_zero (pow_ne_zero _ hxn) hz) (inv_ne_zero hy),
      order_mul (pow_ne_zero _ hxn) hz, conicLaurent_order_inv hy, hyo]
    have hpo (n : ℕ) : (x^n).order = n * x.order := by
      induction n with
      | zero => simp [order_one]
      | succ n ih =>
        rw [pow_succ,order_mul (pow_ne_zero _ hxn) hxn,ih]
        push_cast
        ring
    rw [hpo]
    interval_cases j <;> push_cast <;> omega
  · have hx : conicLaurentBound 0 x := (conicLaurentBound_iff _ _).mpr (Or.inr (by omega))
    let r := x.coeff 0
    let s := x - algebraMap F (LaurentSeries F) r
    have hs : conicLaurentBound 1 s := conicLaurent_gap hx
    have he : algebraMap F (LaurentSeries F) r + s = x := by dsimp [s]; ring
    have hb (m : ℤ) (hd : conicLaurentBound m (conicLaurentD F x)) (hyo : y.order ≤ m) :
        conicLaurentBound 0 (x^j * conicLaurentD F x / y) := by
      rw [div_eq_mul_inv]
      have hh := conicLaurentBound_mul
        (conicLaurentBound_mul (conicLaurentBound_pow hx j) hd)
        ((conicLaurentBound_iff (-m) (y⁻¹)).mpr
          (Or.inr (by rw [conicLaurent_order_inv hy]; omega)))
      simpa only [zero_add, add_neg_cancel] using hh
    rcases conicCoverBranch_factor c r with hr | ⟨q,hq,hn⟩
    · have hyo : y.order = 0 := by
        have hh := ((conicLaurentEval_at (conicCoverBranch (F := F) c.val) r hs).2 hr).1
        rw [he,← hxy,pow_two,order_mul hy hy] at hh
        omega
      exact hb 0 (conicLaurentD_regular hx) hyo.le
    · have hh := ((conicLaurentEval_at q r hs).2 hn)
      rw [he] at hh
      have hqn : aeval x q ≠ 0 := fun h => hn (by simpa [h] using hh.2.symm)
      have hp : y^2 = s * aeval x q := by
        rw [hxy,hq,map_mul,map_sub,aeval_X,aeval_C]
      have hs' : s ≠ 0 := fun h => (pow_ne_zero 2 hy) (by simpa [h] using hp)
      have hso := ((conicLaurentBound_iff _ _).mp hs).resolve_left hs'
      have hyo := congrArg HahnSeries.order hp
      rw [pow_two,order_mul hy hy,order_mul hs' hqn,hh.1] at hyo
      have hd : conicLaurentD F x = conicLaurentD F s := by simp [s,Derivation.map_sub]
      apply hb (s.order-1)
      · rw [hd]
        exact conicLaurentD_bound ((conicLaurentBound_iff _ _).mpr (Or.inr le_rfl))
      · omega

end OMA

namespace OMA

open Polynomial HahnSeries

noncomputable def conicRatDeriv {F : Type} [Field F] (z : RatFunc F) : RatFunc F :=
  let P := algebraMap (Polynomial F) (RatFunc F)
  (P z.num.derivative * P z.denom - P z.num * P z.denom.derivative) / (P z.denom)^2

theorem conicRatDeriv_eval {F : Type} [Field F] {v : LaurentSeries F}
    (hv : Transcendental F v) (z : RatFunc F) :
    conicLaurentD F (conicRatEval hv z) =
      conicRatEval hv (conicRatDeriv z) * conicLaurentD F v := by
  let f := conicRatEval hv
  have he : f z = aeval v z.num / aeval v z.denom := by
    conv_lhs => rw [← RatFunc.num_div_denom z]
    rw [map_div₀, conicRatEval_polynomial, conicRatEval_polynomial]
  rw [he, conicRatDeriv]
  simp only [map_div₀,map_sub,map_mul,map_pow,conicRatEval_polynomial]
  rw [Derivation.leibniz_div, Derivation.map_aeval, Derivation.map_aeval]
  simp only [smul_eq_mul]
  ring

noncomputable def conicCover_scaledDeriv {F : Type} [Field F] [Algebra ℂ F]
    (d : ConicParameters) (z : ConicCoverField F d) : ConicCoverField F d :=
  let p := conicCoverRadicand F d
  let p' := algebraMap (Polynomial F) (RatFunc F) (conicCoverBranch d.val).derivative
  ⟨2*p*conicRatDeriv z.im + z.im*p', 2*conicRatDeriv z.re⟩

noncomputable def conicCover_eval {F : Type} [Field F] [Algebra ℂ F]
    (d : ConicParameters) {v : LaurentSeries F} (hv : Transcendental F v)
    (w : LaurentSeries F) (hw : w^2 = aeval v (conicCoverBranch (F := F) d.val)) :
    ConicCoverField F d →ₐ[F] LaurentSeries F :=
  conicQuadAlong (conicRatEval hv) w (hw.trans (conicRatEval_polynomial hv _).symm)

theorem conicCover_eval_apply {F : Type} [Field F] [Algebra ℂ F]
    (d : ConicParameters) {v : LaurentSeries F} (hv : Transcendental F v)
    (w : LaurentSeries F) (hw : w^2 = aeval v (conicCoverBranch (F := F) d.val))
    (z : ConicCoverField F d) :
    conicCover_eval d hv w hw z =
      conicRatEval hv z.re + conicRatEval hv z.im * w := rfl

theorem conicCover_eval_scaledDeriv {F : Type} [Field F] [Algebra ℂ F]
    (d : ConicParameters) {v : LaurentSeries F} (hv : Transcendental F v)
    (w : LaurentSeries F) (hw : w^2 = aeval v (conicCoverBranch (F := F) d.val))
    (z : ConicCoverField F d) :
    conicCover_eval d hv w hw (conicCover_scaledDeriv d z) * conicLaurentD F v =
      2*w*conicLaurentD F (conicCover_eval d hv w hw z) := by
  let D := conicLaurentD F
  have he := congrArg D hw
  rw [pow_two, Derivation.leibniz, Derivation.map_aeval] at he
  simp only [smul_eq_mul] at he
  rw [conicCover_eval_apply d hv w hw (conicCover_scaledDeriv d z),
    conicCover_eval_apply d hv w hw z]
  dsimp only [conicCover_scaledDeriv, conicCoverRadicand]
  simp only [map_add, map_mul, map_ofNat, Derivation.map_add, Derivation.leibniz,
    smul_eq_mul, conicRatDeriv_eval, conicRatEval_polynomial]
  rw [← hw]
  linear_combination -(conicRatEval hv z.im) * he

theorem conicCover_bound_parts {F : Type} [Field F] [CharZero F] [Algebra ℂ F]
    (d : ConicParameters) {v : LaurentSeries F} (hv : Transcendental F v)
    (w : LaurentSeries F) (hw : w^2 = aeval v (conicCoverBranch (F := F) d.val)) (hn : w ≠ 0)
    (z : ConicCoverField F d) (m : ℤ)
    (hp : conicLaurentBound m (conicCover_eval d hv w hw z))
    (hq : conicLaurentBound m (conicCover_eval d hv (-w) (by rwa [neg_sq]) z)) :
    conicLaurentBound m (conicRatEval hv z.re) ∧
      conicLaurentBound (m-w.order) (conicRatEval hv z.im) := by
  rw [conicCover_eval_apply] at hp hq
  let x := conicRatEval hv z.re
  let y := conicRatEval hv z.im
  have havg (z : LaurentSeries F) (hz : conicLaurentBound m (2*z)) : conicLaurentBound m z := by
    have hc : conicLaurentBound 0 (algebraMap F (LaurentSeries F) (2⁻¹ : F)) :=
      conicLaurentBound_C _
    have hh := conicLaurentBound_mul hc hz
    rw [zero_add, map_inv₀, map_ofNat, ← mul_assoc, inv_mul_cancel₀ (by norm_num), one_mul] at hh
    exact hh
  have ha : conicLaurentBound m (2*x) := by
    rw [show 2*x = (x+y*w) + (x+y*(-w)) by ring]
    exact conicLaurentBound_add hp hq
  have hb : conicLaurentBound m (2*(y*w)) := by
    rw [show 2*(y*w) = (x+y*w) - (x+y*(-w)) by ring]
    exact conicLaurentBound_sub hp hq
  refine ⟨havg _ ha, ?_⟩
  have hi : conicLaurentBound (-w.order) (w⁻¹) :=
    (conicLaurentBound_iff _ _).mpr (Or.inr (by rw [conicLaurent_order_inv hn]))
  have h := conicLaurentBound_mul (havg _ hb) hi
  rwa [mul_assoc, mul_inv_cancel₀ hn, mul_one, ← sub_eq_add_neg] at h

theorem conicCover_differential_bounds {F : Type} [Field F] [CharZero F] [Algebra ℂ F]
    (c d : ConicParameters) (x y : ConicCoverField F d) (hy : y ≠ 0)
    (hxy : y^2 = aeval x (conicCoverBranch (F := F) c.val))
    (j : ℕ) (hj : j ≤ 2) {v : LaurentSeries F} (hv : Transcendental F v)
    (w : LaurentSeries F) (hw : w^2 = aeval v (conicCoverBranch (F := F) d.val))
    (hwn : w ≠ 0) (hDv : conicLaurentD F v ≠ 0) (m : ℤ)
    (hm : w.order - (conicLaurentD F v).order = m) :
    let z := x^j * conicCover_scaledDeriv d x / y
    conicLaurentBound m (conicRatEval hv z.re) ∧
      conicLaurentBound (m-w.order) (conicRatEval hv z.im) := by
  let z := x^j * conicCover_scaledDeriv d x / y
  have h (w' : LaurentSeries F) (hw' : w'^2 = aeval v (conicCoverBranch (F := F) d.val))
      (hwn' : w' ≠ 0) (hwo : w'.order = w.order) :
      conicLaurentBound m (conicCover_eval d hv w' hw' z) := by
    let f := conicCover_eval d hv w' hw'
    have hxy' : (f y)^2 = aeval (f x) (conicCoverBranch (F := F) c.val) := by
      rw [← map_pow,hxy,Polynomial.aeval_algHom_apply]
    have hω := conicCoverDifferential_regular c ((map_ne_zero f).2 hy) hxy' j hj
    have hG := conicCover_eval_scaledDeriv d hv w' hw' x
    have hfz : f z = (2*w' / conicLaurentD F v) *
        (f x ^ j * conicLaurentD F (f x) / f y) := by
      dsimp only [z]
      simp only [map_div₀,map_mul,map_pow]
      have hfy : f y ≠ 0 := (map_ne_zero f).2 hy
      field_simp
      linear_combination f x ^ j * hG
    have hκ : conicLaurentBound m (2*w' / conicLaurentD F v) := by
      refine (conicLaurentBound_iff _ _).mpr (Or.inr ?_)
      rw [div_eq_mul_inv,order_mul (mul_ne_zero (by norm_num) hwn') (inv_ne_zero hDv),
        order_mul (by norm_num : (2 : LaurentSeries F) ≠ 0) hwn',conicLaurent_order_inv hDv,
        ← map_ofNat (algebraMap F (LaurentSeries F)),conicLaurent_C,
        order_single (by norm_num : (2 : F) ≠ 0),zero_add,hwo,← sub_eq_add_neg,hm]
    rw [hfz]
    simpa only [add_zero] using conicLaurentBound_mul hκ hω
  exact conicCover_bound_parts d hv w hw hwn z m
    (h w hw hwn rfl) (h (-w) (by rwa [neg_sq]) (neg_ne_zero.mpr hwn) order_neg)

end OMA

namespace OMA

open Polynomial HahnSeries

theorem conicCover_finite_place {F : Type} [Field F] [CharZero F] [IsAlgClosed F] [Algebra ℂ F]
    (d : ConicParameters) (r : F) :
    ∃ (e : ℤ) (he : 0 < e) (w : LaurentSeries F),
      let v := algebraMap F (LaurentSeries F) r + single e 1
      w ^ 2 = aeval v (conicCoverBranch (F := F) d.val) ∧ w ≠ 0 ∧
        w.order = e-1 ∧ (e = 1 ∨ e=2) ∧ (r ∉ conicCoverRoots d → e=1) := by
  let P := conicCoverBranch (F := F) d.val
  rcases conicCoverBranch_factor d r with h | ⟨q,hq,hqr⟩
  · let e : ℤ := 1
    let v := algebraMap F (LaurentSeries F) r + single e 1
    have hz : conicLaurentBound 1 (single e (1 : F)) :=
      (conicLaurentBound_iff _ _).mpr (Or.inr (by rw [order_single one_ne_zero]))
    have hh := (conicLaurentEval_at P r hz).2 h
    have hn : aeval v P ≠ 0 := fun h' => h (by simpa [v,h'] using hh.2.symm)
    obtain ⟨s,hs⟩ := conicAlgClosed_sqrt (P.eval r)
    obtain ⟨w,hw⟩ := conicLaurentSquare_unit _ hn hh.1 s (hs.trans hh.2.symm)
    have hne : w ≠ 0 := fun h => hn (by simpa [h] using hw.symm)
    have ho := congrArg HahnSeries.order hw
    rw [pow_two,order_mul hne hne,hh.1] at ho
    exact ⟨e,by decide,w,hw,hne,by dsimp [e]; omega,Or.inl rfl,fun _ => rfl⟩
  · have hq' := conicRatAt_order_root r (e := 2) (by norm_num) q hqr
    let v := algebraMap F (LaurentSeries F) r + single 2 1
    have hdata : (aeval v P).order = 2 ∧ (aeval v P).leadingCoeff = q.eval r := by
      simpa only [conicRatAt,conicRatEval_polynomial,← hq] using hq'
    have hn : aeval v P ≠ 0 := fun h' => hqr (by simpa [h'] using hdata.2.symm)
    obtain ⟨s,hs⟩ := conicAlgClosed_sqrt (q.eval r)
    obtain ⟨w,hw⟩ := conicLaurentSquare_even _ hn 1 (by simpa using hdata.1) s
      (hs.trans hdata.2.symm)
    have hne : w ≠ 0 := fun h => hn (by simpa [h] using hw.symm)
    have ho := congrArg HahnSeries.order hw
    rw [pow_two,order_mul hne hne,hdata.1] at ho
    have hmem : r ∈ conicCoverRoots d := by
      by_contra h
      have hp : P.eval r ≠ 0 := by
        rw [show P = _ from conicCoverBranch_prod d]
        change (Polynomial.evalRingHom r) _ ≠ 0
        rw [map_multiset_prod, Multiset.map_map]
        apply Multiset.prod_ne_zero
        intro hzero
        obtain ⟨b, hb, hbr⟩ := Multiset.mem_map.mp hzero
        change ((X - Polynomial.C b : Polynomial F).eval r) = 0 at hbr
        rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hbr
        exact h (hbr.symm ▸ hb)
      exact hp (by simp [P,hq])
    exact ⟨2,by norm_num,w,hw,hne,by omega,Or.inr rfl,fun h => (h hmem).elim⟩

theorem conicCover_infinite_place {F : Type} [Field F] [CharZero F] [IsAlgClosed F] [Algebra ℂ F]
    (d : ConicParameters) :
    ∃ w : LaurentSeries F, w^2 = aeval (single (-1 : ℤ) (1 : F))
        (conicCoverBranch (F := F) d.val) ∧ w ≠ 0 ∧ w.order = -4 := by
  let P := conicCoverBranch (F := F) d.val
  have hp := conicCoverBranch_degree (F := F) d
  have hdata := conicRatAtInfty_data P hp.2.ne_zero
  have hd : (aeval (single (-1 : ℤ) (1 : F)) P : LaurentSeries F).order = -8 ∧
      (aeval (single (-1 : ℤ) (1 : F)) P : LaurentSeries F).leadingCoeff = 1 := by
    simpa [conicRatAtInfty,conicRatEval_polynomial,P,hp.1,hp.2.leadingCoeff] using hdata
  have hn : (aeval (single (-1 : ℤ) (1 : F)) P : LaurentSeries F) ≠ 0 := by
    intro h
    have he := hd.2
    rw [h,HahnSeries.leadingCoeff_zero] at he
    exact zero_ne_one he
  obtain ⟨w,hw⟩ := conicLaurentSquare_even _ hn (-4) (by norm_num [hd.1]) 1 (by simp [hd.2])
  have hw' : w ≠ 0 := fun h => hn (by simpa [h] using hw.symm)
  have he := congrArg HahnSeries.order hw
  rw [pow_two,order_mul hw' hw',hd.1] at he
  exact ⟨w,hw,hw',by omega⟩

theorem conicCoverD_finite {F : Type} [Field F] [CharZero F] (r : F) {e : ℤ}
    (he : e ≠ 0) :
    let v := algebraMap F (LaurentSeries F) r + single e 1
    conicLaurentD F v ≠ 0 ∧ (conicLaurentD F v).order = e-1 := by
  have hD : conicLaurentD F (algebraMap F (LaurentSeries F) r + single e 1) =
      single (e-1) (e : F) := by
    rw [map_add,Derivation.map_algebraMap,zero_add]
    change LaurentSeries.derivative F (single e (1 : F)) = _
    rw [conicLaurentDerivative_single,mul_one]
  dsimp only
  rw [hD]
  have h : (e : F) ≠ 0 := by exact_mod_cast he
  exact ⟨by simpa using h, order_single h⟩

theorem conicCoverD_infty {F : Type} [Field F] [CharZero F] :
    conicLaurentD F (single (-1 : ℤ) (1 : F)) ≠ 0 ∧
      (conicLaurentD F (single (-1 : ℤ) (1 : F))).order = -2 := by
  have he : conicLaurentD F (single (-1 : ℤ) (1 : F)) = single (-2 : ℤ) (-1 : F) := by
    change LaurentSeries.derivative F (single (-1 : ℤ) (1 : F)) = _
    rw [conicLaurentDerivative_single]
    norm_num
  rw [he]
  exact ⟨by simp, order_single (neg_ne_zero.mpr one_ne_zero)⟩

theorem conicCover_scaledDeriv_ne_zero {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    [Algebra ℂ F] (d : ConicParameters) (x : ConicCoverField F d)
    (hx : x ∉ Set.range (algebraMap F (ConicCoverField F d))) :
    conicCover_scaledDeriv d x ≠ 0 := by
  intro hz
  obtain ⟨w,hw,hwn,hwo⟩ := conicCover_infinite_place (F := F) d
  let hv := conicLaurentMonomialTranscendental (-1) (by norm_num : (-1:ℤ) ≠ 0) (F := F)
  let f := conicCover_eval d hv w hw
  have he := conicCover_eval_scaledDeriv d hv w hw x
  rw [hz,map_zero,zero_mul] at he
  have h : conicLaurentD F (f x) = 0 :=
    (mul_eq_zero.mp he.symm).resolve_left (mul_ne_zero (by norm_num) hwn)
  apply hx
  refine ⟨(f x).coeff 0,f.injective ?_⟩
  change f (algebraMap F (ConicCoverField F d) ((f x).coeff 0)) = f x
  rw [f.commutes]
  exact (conicLaurentD_eq_zero h).symm

theorem conicCover_differential_polynomial {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    [Algebra ℂ F] (c d : ConicParameters) (x y : ConicCoverField F d)
    (hy : y ≠ 0) (hxy : y^2 = aeval x (conicCoverBranch (F := F) c.val))
    (j : ℕ) (hj : j ≤ 2) :
    ∃ p : Polynomial F, p.natDegree ≤ 2 ∧
      x^j * conicCover_scaledDeriv d x / y = algebraMap (Polynomial F) (ConicCoverField F d) p := by
  let z := x^j * conicCover_scaledDeriv d x / y
  let R := RatFunc F
  let A := algebraMap (Polynomial F) R
  have hb (r : F) : ∃ (e : ℤ) (he : 0 < e),
      conicLaurentBound (1-e) (conicRatAt r e (ne_of_gt he) z.re) ∧
      conicLaurentBound (1-e) (conicRatAt r e (ne_of_gt he) z.im) := by
    obtain ⟨e,he,w,hw,hwn,hwo,-,-⟩ := conicCover_finite_place d r
    let hv := conicLaurent_eval_shift_transc e (ne_of_gt he) r
    have hD := conicCoverD_finite r (ne_of_gt he)
    have h := conicCover_differential_bounds c d x y hy hxy j hj hv w hw hwn hD.1 0
      (by rw [hwo,hD.2,sub_self])
    refine ⟨e,he, ?_, ?_⟩
    · exact le_trans (by exact_mod_cast (show 1-e ≤ (0:ℤ) by omega)) h.1
    · change conicLaurentBound (1-e) (conicRatEval hv z.im)
      have hh := h.2
      rw [hwo, zero_sub, neg_sub] at hh
      exact hh
  obtain ⟨p,hp⟩ := conicRat_poly_of_regular z.re (fun r => by
    obtain ⟨e,he,h,_⟩ := hb r
    exact ⟨e,he,h⟩)
  obtain ⟨q,hq⟩ := conicRat_poly_of_regular z.im (fun r => by
    obtain ⟨e,he,_,h⟩ := hb r
    exact ⟨e,he,h⟩)
  obtain ⟨w,hw,hwn,hwo⟩ := conicCover_infinite_place (F := F) d
  let hv := conicLaurentMonomialTranscendental (-1) (by norm_num : (-1:ℤ) ≠ 0) (F := F)
  have hD := conicCoverD_infty (F := F)
  have h := conicCover_differential_bounds c d x y hy hxy j hj hv w hw hwn hD.1 (-2)
    (by rw [hwo,hD.2]; norm_num)
  have hq0 : q = 0 := by
    by_contra hne
    have he := conicRatAtInfty_data q hne
    have hq' := h.2
    rw [← hq,hwo] at hq'
    have hn : conicRatAtInfty (A q) ≠ 0 := (_root_.map_ne_zero (conicRatAtInfty (F := F))).2 (conicRatPoly_ne_zero hne)
    have hh : conicLaurentBound 2 (conicRatAtInfty (A q)) := by
      change conicLaurentBound ((-2 : ℤ) - (-4)) (conicRatEval hv (A q))
      exact hq'
    have ho := ((conicLaurentBound_iff _ _).mp hh).resolve_left hn
    rw [he.1] at ho
    omega
  have hdeg : p.natDegree ≤ 2 := by
    by_cases hne : p = 0
    · simp [hne]
    have he := conicRatAtInfty_data p hne
    have h' := h.1
    rw [← hp] at h'
    have hp' : conicLaurentBound (-2) (conicRatAtInfty (A p)) := h'
    have hn : conicRatAtInfty (A p) ≠ 0 := (_root_.map_ne_zero (conicRatAtInfty (F := F))).2 (conicRatPoly_ne_zero hne)
    have ho := ((conicLaurentBound_iff _ _).mp hp').resolve_left hn
    rw [he.1] at ho
    omega
  refine ⟨p,hdeg,?_⟩
  change z = algebraMap (Polynomial F) (ConicCoverField F d) p
  rw [IsScalarTower.algebraMap_apply (Polynomial F) (RatFunc F) (ConicCoverField F d)]
  apply QuadraticAlgebra.ext
  · change z.re = A p
    exact hp.symm
  · change z.im = 0
    rw [← hq, hq0, map_zero]

end OMA

namespace OMA

open Polynomial HahnSeries

theorem conicCover_rational_degree {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    [Algebra ℂ F] (c d : ConicParameters) (x y : ConicCoverField F d)
    (hx : x ∉ Set.range (algebraMap F (ConicCoverField F d)))
    (hxy : y^2 = aeval x (conicCoverBranch (F := F) c.val)) :
    ∃ z : RatFunc F, algebraMap (RatFunc F) (ConicCoverField F d) z = x ∧
      z.num.natDegree ≤ 1 ∧ z.denom.natDegree ≤ 1 := by
  let E := ConicCoverField F d
  let A := algebraMap (Polynomial F) (RatFunc F)
  let B := algebraMap (RatFunc F) E
  let g := conicCover_scaledDeriv d x
  have hn : g ≠ 0 := conicCover_scaledDeriv_ne_zero d x hx
  have hxn : x ≠ 0 := by intro h; exact hx ⟨0, by simp [h]⟩
  have hy : y ≠ 0 := by
    intro hy
    have hh : aeval x (conicCoverBranch (F := F) c.val) ≠ 0 := by
      rw [conicCoverBranch_prod,map_multiset_prod, Multiset.map_map]
      apply Multiset.prod_ne_zero
      intro hzero
      obtain ⟨r, hr, h⟩ := Multiset.mem_map.mp hzero
      change aeval x (X - Polynomial.C r) = 0 at h
      rw [map_sub,aeval_X,aeval_C,sub_eq_zero] at h
      exact hx ⟨r,h.symm⟩
    exact hh (by simpa [hy] using hxy.symm)
  obtain ⟨p,hp,hp'⟩ := conicCover_differential_polynomial c d x y hy hxy 0 (by decide)
  obtain ⟨q,hq,hq'⟩ := conicCover_differential_polynomial c d x y hy hxy 1 (by decide)
  obtain ⟨r,hr,hr'⟩ := conicCover_differential_polynomial c d x y hy hxy 2 (by decide)
  have he₀ : g / y = B (A p) := by
    rw [IsScalarTower.algebraMap_apply (Polynomial F) (RatFunc F) (ConicCoverField F d)] at hp'
    simpa only [pow_zero,one_mul] using hp'
  have he₁ : x * g / y = B (A q) := by
    rw [IsScalarTower.algebraMap_apply (Polynomial F) (RatFunc F) (ConicCoverField F d)] at hq'
    simpa only [pow_one] using hq'
  have he₂ : x^2 * g / y = B (A r) := by
    rw [IsScalarTower.algebraMap_apply (Polynomial F) (RatFunc F) (ConicCoverField F d)] at hr'
    exact hr'
  have hpn : A p ≠ 0 := by
    intro h
    exact div_ne_zero hn hy (by simpa [h] using he₀)
  let z := A q / A p
  have hz : B z = x := by
    dsimp [z]
    rw [map_div₀,← he₀,← he₁,mul_div_assoc,mul_div_cancel_right₀ _ (div_ne_zero hn hy)]
  have hzr : z^2 * A p = A r := by
    apply B.injective
    rw [map_mul,map_pow,hz,← he₀,← he₂,mul_div_assoc]
  have hzn : z ≠ 0 := fun h => hxn (by simpa [h] using hz.symm)
  have hnum : z.num ≠ 0 := fun h => hzn (by rw [← RatFunc.num_div_denom z,h,map_zero,zero_div])
  have hden := RatFunc.denom_ne_zero z
  have h₁ : z.num^2 * p = z.denom^2 * r := by
    apply IsFractionRing.injective (Polynomial F) (RatFunc F)
    have hz' : z = A z.num / A z.denom := (RatFunc.num_div_denom z).symm
    rw [hz'] at hzr
    change (A z.num / A z.denom)^2 * A p = A r at hzr
    change A (z.num^2 * p) = A (z.denom^2 * r)
    simp only [map_mul, map_pow]
    have hh : A z.denom ≠ 0 := conicRatPoly_ne_zero hden
    rw [div_pow, div_mul_eq_mul_div] at hzr
    exact ((div_eq_iff (pow_ne_zero 2 hh)).mp hzr).trans (mul_comm _ _)
  obtain ⟨u,v,huv⟩ := RatFunc.isCoprime_num_denom z
  let l := u^3*z.num+3*u^2*v*z.denom
  let m := v^3*z.denom+3*u*v^2*z.num
  have hb : l*z.num^2 + m*z.denom^2 = 1 := by
    dsimp only [l,m]
    linear_combination ((u*z.num+v*z.denom)^2+(u*z.num+v*z.denom)+1) * huv
  have hdp : z.denom^2 ∣ p := by
    refine ⟨l*r+m*p,?_⟩
    linear_combination -p * hb + l * h₁
  have hnr : z.num^2 ∣ r := by
    refine ⟨l*r+m*p,?_⟩
    linear_combination -r * hb - m * h₁
  have hp0 : p ≠ 0 := by intro h; apply hpn; simp [h]
  have hr0 : r ≠ 0 := by
    intro h
    apply mul_ne_zero (pow_ne_zero 2 hzn) hpn
    rw [hzr, h, map_zero]
  have hddeg := Polynomial.natDegree_le_of_dvd hdp hp0
  have hndeg := Polynomial.natDegree_le_of_dvd hnr hr0
  rw [Polynomial.natDegree_pow] at hddeg hndeg
  exact ⟨z,hz,by omega,by omega⟩

theorem conicCover_no_simple_preimage {F : Type} [Field F] [CharZero F] [Algebra ℂ F]
    (c : ConicParameters) {a : F} (ha : (conicCoverBranch (F := F) c.val).eval a = 0)
    {x y : LaurentSeries F} (hxy : y^2 = aeval x (conicCoverBranch (F := F) c.val))
    (ho : (x - algebraMap F (LaurentSeries F) a).order = 1) : False := by
  let z := x - algebraMap F (LaurentSeries F) a
  have hzn : z ≠ 0 := by intro h; change z.order = _ at ho; simp [h] at ho
  have hzr : conicLaurentBound 1 z := (conicLaurentBound_iff _ _).mpr (Or.inr ho.ge)
  rcases conicCoverBranch_factor c a with h | ⟨q,hq,hqr⟩
  · exact h ha
  have hunit := (conicLaurentEval_at q a hzr).2 hqr
  have he : algebraMap F (LaurentSeries F) a + z = x := by dsimp [z]; ring
  rw [he] at hunit
  have hqn : aeval x q ≠ 0 := fun h => hqr (by simpa [h] using hunit.2.symm)
  rw [hq,map_mul,map_sub,aeval_X,aeval_C] at hxy
  obtain ⟨m,hm⟩ := conicLaurentSquareOrder (mul_ne_zero hzn hqn) hxy
  rw [order_mul hzn hqn,ho,hunit.1,add_zero] at hm
  omega

theorem conicCover_root_preimage {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    [Algebra ℂ F] (c d : ConicParameters) (x y : ConicCoverField F d)
    (hx : x ∉ Set.range (algebraMap F (ConicCoverField F d)))
    (hxy : y^2 = aeval x (conicCoverBranch (F := F) c.val))
    (z : RatFunc F) (hz : algebraMap (RatFunc F) (ConicCoverField F d) z = x)
    (hp : z.num.natDegree ≤ 1) (hq : z.denom.natDegree ≤ 1)
    (a : F) (ha : (conicCoverBranch (F := F) c.val).eval a = 0) :
    ∃ r ∈ conicCoverRoots d, z.denom.eval r ≠ 0 ∧ z.num.eval r / z.denom.eval r = a := by
  let E := ConicCoverField F d
  let B := algebraMap (RatFunc F) E
  let A := algebraMap (Polynomial F) (RatFunc F)
  let W := z.num - Polynomial.C a*z.denom
  have hD : z.denom ≠ 0 := RatFunc.denom_ne_zero z
  have hDn : A z.denom ≠ 0 := conicRatPoly_ne_zero hD
  have hWa : x - algebraMap F E a = B (A W / A z.denom) := by
    conv_lhs => rw [← hz, ← RatFunc.num_div_denom z]
    change B (A z.num / A z.denom) - B (algebraMap F _ a) = _
    dsimp only [W]
    rw [← map_sub]
    apply congrArg B
    change A z.num / A z.denom - algebraMap F (RatFunc F) a =
      A (z.num - Polynomial.C a*z.denom)/A z.denom
    rw [map_sub, map_mul]
    change A z.num / A z.denom - algebraMap F (RatFunc F) a =
      (A z.num - algebraMap F (RatFunc F) a * A z.denom)/A z.denom
    field_simp
  have hW : W ≠ 0 := by
    intro h
    apply hx
    refine ⟨a, (sub_eq_zero.mp ?_).symm⟩
    rw [hWa, h, map_zero, zero_div, map_zero]
  have hm : (Polynomial.C a*z.denom).natDegree ≤ 1 :=
    (natDegree_mul_le).trans (by simpa using hq)
  have hWd : W.natDegree ≤ 1 := by
    simpa only [max_self] using natDegree_sub_le_of_le hp hm
  have noPlace {v : LaurentSeries F} (hv : Transcendental F v) (w : LaurentSeries F)
      (hw : w ^ 2 = aeval v (conicCoverBranch (F := F) d.val))
      (ho : (conicRatEval hv (A W / A z.denom)).order = 1) : False := by
    let f := conicCover_eval d hv w hw
    have hcomp : f.comp (aeval x) = aeval (f x) := by
      apply Polynomial.algHom_ext
      simp only [AlgHom.comp_apply, aeval_X]
    have hh : (f y)^2 = aeval (f x) (conicCoverBranch (F := F) c.val) := by
      rw [← map_pow, hxy]
      exact DFunLike.congr_fun hcomp _
    apply conicCover_no_simple_preimage c ha hh
    rw [← f.commutes, ← map_sub, hWa]
    change (conicRatEval hv (A W / A z.denom) + conicRatEval hv 0 * w).order = 1
    rwa [map_zero, zero_mul, add_zero]
  have hWpos : 0 < W.natDegree := by
    by_contra! h
    have hd : z.denom.natDegree = 1 := by
      by_contra hn
      have hq0 : z.denom.natDegree = 0 := by omega
      have he := Polynomial.eq_C_of_natDegree_eq_zero hq0
      have hf := Polynomial.eq_C_of_natDegree_eq_zero (by omega : W.natDegree = 0)
      have hh := hWa
      rw [he,hf,map_div₀] at hh
      change x-algebraMap F E a =
        algebraMap F E (W.coeff 0) / algebraMap F E (z.denom.coeff 0) at hh
      apply hx
      refine ⟨a + W.coeff 0/z.denom.coeff 0,?_⟩
      rw [map_add,map_div₀]
      linear_combination -hh
    obtain ⟨w,hw,-,-⟩ := conicCover_infinite_place (F := F) d
    apply noPlace (conicLaurentMonomialTranscendental (-1) (by norm_num)) w hw
    change (conicRatAtInfty (A W / A z.denom)).order = _
    rw [map_div₀,div_eq_mul_inv,order_mul
      ((_root_.map_ne_zero (conicRatAtInfty (F := F))).2 (conicRatPoly_ne_zero hW))
      (inv_ne_zero ((_root_.map_ne_zero (conicRatAtInfty (F := F))).2 hDn)),
      conicLaurent_order_inv ((_root_.map_ne_zero (conicRatAtInfty (F := F))).2 hDn),
      (conicRatAtInfty_data _ hW).1,(conicRatAtInfty_data _ hD).1,hd]
    omega
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_aeval_eq_zero F (p := W)
    (by rw [degree_eq_natDegree hW]; exact_mod_cast (ne_of_gt hWpos))
  have hWr : W.eval r = 0 := by simpa [Polynomial.aeval_def] using hr
  have hqr : z.denom.eval r ≠ 0 := by
    intro hh
    have hp' : z.num.eval r = 0 := by simpa [W,hh] using hWr
    obtain ⟨u,v,huv⟩ := RatFunc.isCoprime_num_denom z
    have ht := congrArg (Polynomial.eval r) huv
    simp [hp',hh] at ht
  have heval : z.num.eval r / z.denom.eval r = a := by
    apply (div_eq_iff hqr).mpr
    simpa only [W,eval_sub,eval_mul,eval_C,sub_eq_zero] using hWr
  refine ⟨r,?_ ,hqr,heval⟩
  by_contra hnot
  obtain ⟨e,he,w,hw,_,_,_,hc⟩ := conicCover_finite_place d r
  have he1 := hc hnot
  subst e
  apply noPlace (conicLaurent_eval_shift_transc 1 (by norm_num) r) w hw
  change (conicRatAt r 1 (by norm_num) (A W / A z.denom)).order = _
  let f := conicRatAt r 1 (by norm_num)
  have ho : (f (A W)).order = 1 := by
    have hdec := Polynomial.eq_X_add_C_of_natDegree_le_one hWd
    have hcoeff : W.coeff 1 ≠ 0 := by
      have hdeg : W.natDegree = 1 := by omega
      rw [← hdeg,coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr hW
    have hv := congrArg (Polynomial.eval r) hdec
    rw [hWr,eval_add,eval_mul,eval_C,eval_C,eval_X] at hv
    have heq : W = (X-Polynomial.C r)*Polynomial.C (W.coeff 1) := by
      calc
        W = Polynomial.C (W.coeff 1)*X + Polynomial.C (W.coeff 0) := hdec
        _ = _ := by
          have hh : W.coeff 0 = -(W.coeff 1*r) := by linear_combination -hv
          rw [hh,map_neg,map_mul]
          ring
    rw [heq]
    exact (conicRatAt_order_root r (e := 1) (by norm_num)
      (Polynomial.C (W.coeff 1)) (by simpa only [eval_C] using hcoeff)).1
  have hqu := (conicRatAt_order_zero r (e := 1) (by norm_num) z.denom hqr).1
  have hnW : f (A W) ≠ 0 := (map_ne_zero f).2 (conicRatPoly_ne_zero hW)
  have hnD : f (A z.denom) ≠ 0 := (map_ne_zero f).2 hDn
  change (f (A W / A z.denom)).order = 1
  rw [map_div₀,div_eq_mul_inv,order_mul hnW (inv_ne_zero hnD),
    conicLaurent_order_inv hnD,ho,hqu,neg_zero,add_zero]

end OMA

namespace OMA

open Polynomial

theorem conicCover_eval_root {F : Type} [Field F] [Algebra ℂ F] (c : ConicParameters)
    {r : F} (hr : r ∈ conicCoverRoots (F := F) c) :
    (conicCoverBranch (F := F) c.val).eval r = 0 := by
  rw [conicCoverBranch_prod]
  classical
  have he : (X - Polynomial.C r) ∣ ((conicCoverRoots c).map
      (fun r : F => X - Polynomial.C r)).prod :=
    Multiset.dvd_prod (Multiset.mem_map.mpr ⟨r,hr,rfl⟩)
  exact dvd_iff_isRoot.mp he

theorem conicRat_degree_one_unique {F : Type} [Field F]
    (x y : RatFunc F)
    (hx : x.num.natDegree ≤ 1) (hx' : x.denom.natDegree ≤ 1)
    (hy : y.num.natDegree ≤ 1) (hy' : y.denom.natDegree ≤ 1)
    (r₁ r₂ r₃ : F) (hr₁₂ : r₁ ≠ r₂) (hr₁₃ : r₁ ≠ r₃) (hr₂₃ : r₂ ≠ r₃)
    (h : ∀ r : F, r = r₁ ∨ r = r₂ ∨ r = r₃ →
      x.denom.eval r ≠ 0 ∧ y.denom.eval r ≠ 0 ∧
        x.num.eval r / x.denom.eval r = y.num.eval r / y.denom.eval r) :
    x = y := by
  classical
  let p := x.num*y.denom - y.num*x.denom
  have hd : p.natDegree ≤ 2 := by
    have h₁ : (x.num*y.denom).natDegree ≤ 2 := (natDegree_mul_le).trans (by omega)
    have h₂ : (y.num*x.denom).natDegree ≤ 2 := (natDegree_mul_le).trans (by omega)
    simpa only [p, max_self] using natDegree_sub_le_of_le h₁ h₂
  have he : p = 0 := by
    by_contra hp
    have hs : ({r₁,r₂,r₃} : Finset F) ⊆ p.roots.toFinset := by
      intro r hr
      have hh := h r (by simpa using hr)
      have h' := (div_eq_div_iff hh.1 hh.2.1).mp hh.2.2
      rw [Multiset.mem_toFinset,mem_roots hp]
      simpa only [IsRoot,p,eval_mul,eval_sub,sub_eq_zero] using h'
    have hroots : p.roots.card ≤ p.natDegree := by
      have hh := Polynomial.card_roots hp
      rw [degree_eq_natDegree hp] at hh
      exact_mod_cast hh
    have hh := (Finset.card_le_card hs).trans
      ((Multiset.toFinset_card_le _).trans hroots)
    have hcard : ({r₁,r₂,r₃} : Finset F).card = 3 := by simp [hr₁₂,hr₁₃,hr₂₃]
    omega
  rw [← RatFunc.num_div_denom x, ← RatFunc.num_div_denom y]
  let A := algebraMap (Polynomial F) (RatFunc F)
  have nx : A x.denom ≠ 0 := by
    simpa [A] using (IsFractionRing.injective (Polynomial F) (RatFunc F)).ne (RatFunc.denom_ne_zero x)
  have ny : A y.denom ≠ 0 := by
    simpa [A] using (IsFractionRing.injective (Polynomial F) (RatFunc F)).ne (RatFunc.denom_ne_zero y)
  apply (div_eq_div_iff nx ny).mpr
  rw [← map_mul,← map_mul,sub_eq_zero.mp he]

set_option maxHeartbeats 600000 in
theorem conicCover_finite_parameters {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    [Algebra ℂ F] (d : ConicParameters) :
    {c : ConicParameters | ∃ x y : ConicCoverField F d,
      x ∉ Set.range (algebraMap F (ConicCoverField F d)) ∧
        y ^ 2 = aeval x (conicCoverBranch (F := F) c.val)}.Countable := by
  classical
  let S := {c : ConicParameters | ∃ x y : ConicCoverField F d,
      x ∉ Set.range (algebraMap F (ConicCoverField F d)) ∧
        y ^ 2 = aeval x (conicCoverBranch (F := F) c.val)}
  let R := {r : F // r ∈ conicCoverRoots (F := F) d}
  letI : Countable R := by
    change {r : F | r ∈ conicCoverRoots d}.Countable
    have he : {r : F | r ∈ conicCoverRoots d} = ↑(conicCoverRoots (F := F) d).toFinset := by
      ext r
      simp
    rw [he]
    exact (Finset.finite_toSet _).countable
  have hw (c : S) : ∃ z : RatFunc F, z.num.natDegree ≤ 1 ∧ z.denom.natDegree ≤ 1 ∧
      ∀ a : F, a ∈ conicCoverRoots (F := F) c.val →
        ∃ r : R, z.denom.eval r.val ≠ 0 ∧ z.num.eval r.val / z.denom.eval r.val = a := by
    obtain ⟨x,y,hx,hxy⟩ := c.property
    obtain ⟨z,hz,hp,hq⟩ := conicCover_rational_degree c.val d x y hx hxy
    refine ⟨z,hp,hq,?_⟩
    intro a ha
    obtain ⟨r,hr,hr',he⟩ := conicCover_root_preimage c.val d x y hx hxy z hz hp hq a
      (conicCover_eval_root c.val ha)
    exact ⟨⟨r,hr⟩,hr',he⟩
  choose z hp hq hroot using hw
  have h₁ (c : S) := hroot c 1 (by simp [conicCoverRoots])
  have h₂ (c : S) := hroot c (-1) (by simp [conicCoverRoots])
  have h₃ (c : S) := hroot c 2 (by simp [conicCoverRoots])
  have h₄ (c : S) := hroot c (algebraMap ℂ F c.val.val) (by simp [conicCoverRoots])
  choose a₁ ha₁ ea₁ using h₁
  choose a₂ ha₂ ea₂ using h₂
  choose a₃ ha₃ ea₃ using h₃
  choose a₄ ha₄ ea₄ using h₄
  let code (c : S) := (a₁ c, a₂ c, a₃ c, a₄ c)
  have hi : Function.Injective code := by
    intro c b h
    have e₁ : a₁ c = a₁ b := congrArg Prod.fst h
    have e₂ : a₂ c = a₂ b := congrArg (fun p => p.2.1) h
    have e₃ : a₃ c = a₃ b := congrArg (fun p => p.2.2.1) h
    have e₄ : a₄ c = a₄ b := congrArg (fun p => p.2.2.2) h
    have h₁₂ : (a₁ c).val ≠ (a₂ c).val := by
      intro h
      have h' := ea₁ c
      rw [h,ea₂ c] at h'
      norm_num at h'
    have h₁₃ : (a₁ c).val ≠ (a₃ c).val := by
      intro h
      have h' := ea₁ c
      rw [h,ea₃ c] at h'
      norm_num at h'
    have h₂₃ : (a₂ c).val ≠ (a₃ c).val := by
      intro h
      have h' := ea₂ c
      rw [h,ea₃ c] at h'
      norm_num at h'
    have hz : z c = z b := by
      apply conicRat_degree_one_unique _ _ (hp c) (hq c) (hp b) (hq b)
        _ _ _ h₁₂ h₁₃ h₂₃
      intro r hr
      rcases hr with rfl | rfl | rfl
      · exact ⟨ha₁ c, e₁.symm ▸ ha₁ b, (ea₁ c).trans (e₁.symm ▸ (ea₁ b).symm)⟩
      · exact ⟨ha₂ c, e₂.symm ▸ ha₂ b, (ea₂ c).trans (e₂.symm ▸ (ea₂ b).symm)⟩
      · exact ⟨ha₃ c, e₃.symm ▸ ha₃ b, (ea₃ c).trans (e₃.symm ▸ (ea₃ b).symm)⟩
    apply Subtype.ext
    apply Subtype.ext
    apply (algebraMap ℂ F).injective
    have hh := ea₄ c
    rw [hz,e₄,ea₄ b] at hh
    exact hh.symm
  exact Function.Injective.countable hi

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_306413.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 2 := ⟨n - 2, by omega⟩
  let : Uncountable OMA.ConicParameters := OMA.conicParameters_uncountable
  apply OMA.conicUncountableOfCountableFibers (OMA.conicFamily k)
  intro d
  let : CharZero (OMA.ConicConst k) := OMA.conicCharZero (algebraMap ℂ _)
  exact (OMA.conicCover_finite_parameters (F := OMA.ConicConst k) d).mono
    (fun c h => OMA.conicSquare_to_cover k h)
