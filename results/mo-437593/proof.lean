import OMAStatements.S_mo_437593

open Filter Topology
open scoped TensorProduct

namespace OMA.S_mo_437593

-- Flatness expresses every relation as a linear combination of relations over the source.
private theorem diagonal_flat_obstruction {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (v : S →+* ℂ) (a b : R) (c : S)
    (hc : f a = f b * c)
    (hr : ∀ r s : R, a * r + b * s = 0 → v (f r) = 0) :
    ¬ RingHom.Flat f := by
  intro hf
  letI : Algebra R S := f.toAlgebra
  change Module.Flat R S at hf
  let coeff : Fin 2 → R := ![a, b]
  let values : Fin 2 → S := ![1, -c]
  have hrel : ∑ i, coeff i • values i = 0 := by
    simp [Fin.sum_univ_two, coeff, values, Algebra.smul_def,
      show algebraMap R S = f from rfl, hc]
  obtain ⟨k, d, y, hd, he⟩ :=
    Module.Flat.iff_forall_isTrivialRelation.mp hf hrel
  have hz (j : Fin k) : v (f (d 0 j)) = 0 := by
    apply hr (d 0 j) (d 1 j)
    simpa [Fin.sum_univ_two, coeff] using he j
  have h1 : (1 : S) = ∑ j, d 0 j • y j := hd 0
  have := congrArg v h1
  simpa [Algebra.smul_def, show algebraMap R S = f from rfl, hz] using this

private abbrev H (n : ℕ) := ↥(holomorphicGerms n)

private noncomputable def germAtOrigin {n : ℕ} (f : (Fin n → ℂ) → ℂ)
    (hf : AnalyticAt ℂ f 0) : H n := ⟨Germ.ofFun f, f, hf, rfl⟩

private noncomputable def valueAtOrigin (n : ℕ) : H n →ₐ[ℂ] ℂ where
  toFun g := Germ.liftOn g.1 (fun f => f 0) (fun _ _ h => h.eq_of_nhds)
  map_zero' := rfl
  map_one' := rfl
  map_add' := by
    intro x y
    obtain ⟨_, f, hf, rfl⟩ := x
    obtain ⟨_, g, hg, rfl⟩ := y
    rfl
  map_mul' := by
    intro x y
    obtain ⟨_, f, hf, rfl⟩ := x
    obtain ⟨_, g, hg, rfl⟩ := y
    rfl
  commutes' _ := rfl

private noncomputable def coordGerm : H 1 :=
  germAtOrigin (fun z => z 0)
    ((ContinuousLinearMap.proj (0 : Fin 1) :
      (Fin 1 → ℂ) →L[ℂ] ℂ).analyticAt 0)

private theorem entire_exp (z : ℂ) : AnalyticAt ℂ Complex.exp z :=
  Complex.analyticAt_iff_eventually_differentiableAt.mpr
    (Eventually.of_forall fun w => (Complex.hasDerivAt_exp w).differentiableAt)

private noncomputable def expGerm : H 1 :=
  germAtOrigin (fun z => Complex.exp (z 0))
    ((entire_exp 0).comp_of_eq
      ((ContinuousLinearMap.proj (0 : Fin 1) :
        (Fin 1 → ℂ) →L[ℂ] ℂ).analyticAt 0) rfl)

private theorem entire_expSlope (z : ℂ) : AnalyticAt ℂ (dslope Complex.exp 0) z := by
  have hd : DifferentiableOn ℂ (dslope Complex.exp 0) Set.univ :=
    (Complex.differentiableOn_dslope (by simp : Set.univ ∈ 𝓝 (0 : ℂ))).mpr
      (fun w _ => (Complex.hasDerivAt_exp w).differentiableAt.differentiableWithinAt)
  exact Complex.analyticAt_iff_eventually_differentiableAt.mpr
    (Eventually.of_forall fun w => (hd w (Set.mem_univ _)).differentiableAt (by simp))

private theorem exp_sub_identity (x y : ℂ) :
    Complex.exp x - Complex.exp y =
      (x - y) * (Complex.exp y * dslope Complex.exp 0 (x - y)) := by
  by_cases h : x = y
  · simp [h]
  rw [dslope_of_ne _ (sub_ne_zero.mpr h)]
  simp only [slope, sub_zero, smul_eq_mul, vsub_eq_sub, Complex.exp_zero]
  have he : Complex.exp (x - y) * Complex.exp y = Complex.exp x := by
    rw [← Complex.exp_add, sub_add_cancel]
  field_simp [sub_ne_zero.mpr h]
  linear_combination -he

private noncomputable def expDividedDifference : H (1 + 1) :=
  germAtOrigin (fun z => Complex.exp (z 1) * dslope Complex.exp 0 (z 0 - z 1))
    (by
      have h₀ := (ContinuousLinearMap.proj (0 : Fin (1 + 1)) :
        (Fin (1 + 1) → ℂ) →L[ℂ] ℂ).analyticAt (0 : Fin (1 + 1) → ℂ)
      have h₁ := (ContinuousLinearMap.proj (1 : Fin (1 + 1)) :
        (Fin (1 + 1) → ℂ) →L[ℂ] ℂ).analyticAt (0 : Fin (1 + 1) → ℂ)
      exact ((entire_exp 0).comp_of_eq h₁ rfl).mul
        ((entire_expSlope 0).comp_of_eq (h₀.sub h₁) (sub_self _)))

private abbrev R := H 1 ⊗[ℂ] H 1

private noncomputable def deltaGerm (g : H 1) : R :=
  g ⊗ₜ[ℂ] (1 : H 1) - (1 : H 1) ⊗ₜ[ℂ] g

private theorem analytic_diagonal_relation :
    tensorToGerms 1 1 (deltaGerm expGerm) =
      tensorToGerms 1 1 (deltaGerm coordGerm) * expDividedDifference := by
  apply Subtype.ext
  simp only [deltaGerm, map_sub, tensorToGerms, Algebra.TensorProduct.lift_tmul,
    map_one, mul_one, one_mul]
  change Germ.ofFun (fun z : Fin (1 + 1) → ℂ => Complex.exp (z 0) - Complex.exp (z 1)) =
    Germ.ofFun (fun z : Fin (1 + 1) → ℂ =>
      (z 0 - z 1) * (Complex.exp (z 1) * dslope Complex.exp 0 (z 0 - z 1)))
  exact congrArg Germ.ofFun (funext fun z => exp_sub_identity (z 0) (z 1))

private abbrev BiPoly := Polynomial (Polynomial ℂ)

private noncomputable def bivariateEval {A : Type*} [CommRing A] (k : ℂ →+* A) (t e : A) :
    BiPoly →+* A :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom k t) e

private theorem bivariateEval_comp {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (k : ℂ →+* A) (t e : A) :
    f.comp (bivariateEval k t e) = bivariateEval (f.comp k) (f t) (f e) := by
  apply RingHom.ext
  intro p
  change f (p.eval₂ (Polynomial.eval₂RingHom k t) e) =
    p.eval₂ (Polynomial.eval₂RingHom (f.comp k) (f t)) (f e)
  rw [Polynomial.hom_eval₂]
  have h : f.comp (Polynomial.eval₂RingHom k t) =
      Polynomial.eval₂RingHom (f.comp k) (f t) := by
    apply RingHom.ext
    intro q
    exact Polynomial.hom_eval₂ q k f t
  rw [h]

private theorem polynomial_entire (p : Polynomial ℂ) (z : ℂ) :
    AnalyticAt ℂ (fun w : ℂ => p.eval w) z := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    convert hp.add hq using 1
    funext w
    simp [Polynomial.eval_add]
  | monomial n a =>
    convert (analyticAt_const (v := a)).mul
      (analyticAt_id.pow n : AnalyticAt ℂ (fun w : ℂ => w ^ n) z) using 1 <;> try rfl
    funext w
    simp [Polynomial.eval_monomial]

private theorem exp_polynomial_entire (p : BiPoly) (z : ℂ) :
    AnalyticAt ℂ (fun w => bivariateEval (RingHom.id ℂ) w (Complex.exp w) p) z := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    convert hp.add hq using 1
    funext w
    simp only [map_add, Pi.add_apply]
  | monomial n a =>
    change AnalyticAt ℂ (fun w => (Polynomial.monomial n a).eval₂
      (Polynomial.evalRingHom w) (Complex.exp w)) z
    convert (polynomial_entire a z).mul ((entire_exp z).pow n) using 1 <;> try rfl
    funext w
    simp [Polynomial.eval₂_monomial]

private noncomputable def axis : ℂ →L[ℂ] (Fin 1 → ℂ) :=
  ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℂ ℂ

private theorem axis_near_origin : Tendsto axis (𝓝 0) (𝓝 0) :=
  axis.map_zero ▸ axis.continuous.tendsto 0

private theorem axis_coord (z : Fin 1 → ℂ) : axis (z 0) = z := by
  ext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  rfl

private theorem origin_germs_domain : IsDomain (H 1) := by
  have hzero (f : (Fin 1 → ℂ) → ℂ) (hf : ∀ᶠ z : ℂ in 𝓝 0, f (axis z) = 0) :
      Germ.ofFun f = (0 : (𝓝 (0 : Fin 1 → ℂ)).Germ ℂ) := by
    apply Germ.coe_eq.mpr
    have ht : Tendsto (fun z : Fin 1 → ℂ => z 0) (𝓝 0) (𝓝 0) :=
      (continuous_apply 0).tendsto (0 : Fin 1 → ℂ)
    change ∀ᶠ z in 𝓝 (0 : Fin 1 → ℂ), f z = 0
    simpa only [axis_coord] using ht.eventually hf
  letI : NoZeroDivisors (H 1) := ⟨by
    intro x y he
    obtain ⟨_, f, hf, rfl⟩ := x
    obtain ⟨_, g, hg, rfl⟩ := y
    have hfg : Germ.ofFun (fun w => f w * g w) =
        (0 : (𝓝 (0 : Fin 1 → ℂ)).Germ ℂ) := congrArg Subtype.val he
    have hprod : ∀ᶠ z in 𝓝 (0 : ℂ), f (axis z) * g (axis z) = 0 :=
      axis_near_origin.eventually (Germ.coe_eq.mp hfg)
    have hfa : AnalyticAt ℂ (f ∘ axis) 0 :=
      hf.comp_of_eq (axis.analyticAt 0) axis.map_zero
    have hga : AnalyticAt ℂ (g ∘ axis) 0 :=
      hg.comp_of_eq (axis.analyticAt 0) axis.map_zero
    rcases hfa.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact Or.inl (Subtype.ext (hzero f h))
    rcases hga.eventually_eq_zero_or_eventually_ne_zero with h' | h'
    · exact Or.inr (Subtype.ext (hzero g h'))
    obtain ⟨z, hz, hz', hp⟩ :=
      (h.and (h'.and (hprod.filter_mono nhdsWithin_le_nhds))).exists
    exact ((mul_ne_zero hz hz') hp).elim⟩
  exact NoZeroDivisors.to_isDomain _

-- Each fiber of the exponential along its period gives infinitely many polynomial roots.
private theorem exp_polynomial_zero (p : BiPoly)
    (hp : ∀ z, bivariateEval (RingHom.id ℂ) z (Complex.exp z) p = 0) : p = 0 := by
  have hfiber (z : ℂ) :
      p.eval₂ (RingHom.id (Polynomial ℂ)) (Polynomial.C (Complex.exp z)) = 0 := by
    let q := p.eval₂ (RingHom.id (Polynomial ℂ)) (Polynomial.C (Complex.exp z))
    let period : ℂ := 2 * ↑Real.pi * Complex.I
    have hp0 : period ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
        Complex.I_ne_zero
    apply q.eq_zero_of_infinite_isRoot
    apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ => z + n • period)
    · intro i j hij
      have hh := add_left_cancel hij
      rw [nsmul_eq_mul, nsmul_eq_mul] at hh
      exact_mod_cast (mul_right_cancel₀ hp0 hh)
    · intro n
      change (p.eval₂ (RingHom.id (Polynomial ℂ))
        (Polynomial.C (Complex.exp z))).eval (z + n • period) = 0
      have h := (Complex.exp_periodic.nsmul n) z
      change Complex.exp (z + n • period) = Complex.exp z at h
      rw [← h]
      calc
        _ = p.eval₂ (Polynomial.evalRingHom (z + n • period))
            (Complex.exp (z + n • period)) := by
          simpa using Polynomial.hom_eval₂ p (RingHom.id _) (Polynomial.evalRingHom _)
            (Polynomial.C (Complex.exp (z + n • period)))
        _ = 0 := hp _
  have heval (x y : ℂ) :
      (p.eval₂ (RingHom.id (Polynomial ℂ)) (Polynomial.C y)).eval x =
        (p.map (Polynomial.evalRingHom x)).eval y := by
    rw [Polynomial.eval_map]
    simpa using Polynomial.hom_eval₂ p (RingHom.id _) (Polynomial.evalRingHom x) (Polynomial.C y)
  have hmap (x : ℂ) : p.map (Polynomial.evalRingHom x) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.infinite_of_injective_forall_mem (f := fun y : ℝ => Complex.ofReal (Real.exp y))
      (Complex.ofReal_injective.comp Real.exp_injective)
    intro y
    change (p.map (Polynomial.evalRingHom x)).eval (Complex.ofReal (Real.exp y)) = 0
    rw [Complex.ofReal_exp, ← heval, hfiber, Polynomial.eval_zero]
  apply Polynomial.ext
  intro n
  rw [Polynomial.coeff_zero]
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply Set.infinite_of_injective_forall_mem (f := fun x : ℂ => x) Function.injective_id
  intro x
  change (p.coeff n).eval x = 0
  have h := congrArg (fun q : Polynomial ℂ => q.coeff n) (hmap x)
  simpa using h

private theorem exp_coord_independent :
    Function.Injective (bivariateEval (algebraMap ℂ (H 1)) coordGerm expGerm) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  let P := bivariateEval (Pi.constRingHom (Fin 1 → ℂ) ℂ)
    (fun z => z 0) (fun z => Complex.exp (z 0))
  let coe : ((Fin 1 → ℂ) → ℂ) →+* (𝓝 (0 : Fin 1 → ℂ)).Germ ℂ := Germ.coeRingHom _
  let val : H 1 →+* (𝓝 (0 : Fin 1 → ℂ)).Germ ℂ :=
    { toFun := Subtype.val
      map_zero' := rfl
      map_one' := rfl
      map_add' _ _ := rfl
      map_mul' _ _ := rfl }
  have hcomp : coe.comp P =
      val.comp (bivariateEval (algebraMap ℂ (H 1)) coordGerm expGerm) := by
    dsimp only [P]
    rw [bivariateEval_comp, bivariateEval_comp]
    rfl
  have hg : coe (P p) = 0 := by
    change (coe.comp P) p = 0
    rw [hcomp, RingHom.comp_apply, hp, map_zero]
  have hev : ∀ᶠ z : Fin 1 → ℂ in 𝓝 0, P p z = 0 := Germ.coe_eq.mp hg
  have hpoint (z : ℂ) : P p (axis z) =
      bivariateEval (RingHom.id ℂ) z (Complex.exp z) p := by
    exact DFunLike.congr_fun
      (bivariateEval_comp (Pi.evalRingHom (fun _ : Fin 1 → ℂ => ℂ) (axis z))
        (Pi.constRingHom (Fin 1 → ℂ) ℂ) _ _) p
  have hlocal : (fun z => bivariateEval (RingHom.id ℂ) z (Complex.exp z) p) =ᶠ[𝓝 0]
      (fun _ => 0) := (axis_near_origin.eventually hev).mono fun z hz => (hpoint z).symm.trans hz
  apply exp_polynomial_zero
  have h := (fun z (_ : z ∈ Set.univ) => exp_polynomial_entire p z :
      AnalyticOnNhd ℂ (fun z => bivariateEval (RingHom.id ℂ) z (Complex.exp z) p) Set.univ)
  exact fun z => AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq h
    (fun _ _ => analyticAt_const) isPreconnected_univ (Set.mem_univ (0 : ℂ)) hlocal (Set.mem_univ z)

-- Lift polynomial evaluation to dual numbers with direction one in the second variable.
-- Splitting the projection over the fraction field extends this direction to L.
private theorem field_direction {L : Type*} [Field L] [Algebra ℂ L] (t e : L)
    (hind : Function.Injective (bivariateEval (algebraMap ℂ L) t e)) :
    ∃ D : L →ₗ[ℂ] L,
      (∀ x, D (t * x) = t * D x) ∧ (∀ x, D (e * x) = e * D x + x) := by
  let F := FractionRing BiPoly
  let E := TrivSqZeroExt L L
  let fst := TrivSqZeroExt.fstHom ℂ L L
  let inl := TrivSqZeroExt.inlAlgHom ℂ L L
  let t' : E := inl t
  let e' : E := inl e + TrivSqZeroExt.inr 1
  let ψ := bivariateEval (algebraMap ℂ E) t' e'
  have hfst : fst.toRingHom.comp ψ = bivariateEval (algebraMap ℂ L) t e := by
    have hc : fst.toRingHom.comp (algebraMap ℂ E) = algebraMap ℂ L := by
      apply RingHom.ext
      exact fst.commutes
    have ht : fst.toRingHom t' = t := rfl
    have he : fst.toRingHom e' = e := by
      change e + 0 = e
      exact add_zero e
    dsimp only [ψ]
    rw [bivariateEval_comp, hc, ht, he]
  have hunit (p : nonZeroDivisors BiPoly) : IsUnit (ψ p) := by
    apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
    change IsUnit ((fst.toRingHom.comp ψ) p)
    rw [hfst]
    exact isUnit_iff_ne_zero.mpr (fun hp =>
      (mem_nonZeroDivisors_iff_ne_zero.mp p.property) (hind (hp.trans (map_zero _).symm)))
  let τ : F →+* E := IsLocalization.lift hunit
  have hτ (p : BiPoly) : τ (algebraMap BiPoly F p) = ψ p :=
    IsLocalization.lift_eq hunit p
  let σ : F →+* L := fst.toRingHom.comp τ
  letI : Algebra F L := σ.toAlgebra
  letI : Algebra F E := τ.toAlgebra
  letI : Module F E := τ.toAlgebra.toModule
  let π : E →ₗ[F] L :=
    { toFun := fst
      map_add' := map_add fst
      map_smul' := fun c x => map_mul fst (τ c) x }
  have hπ : Function.Surjective π := fun x => ⟨inl x, rfl⟩
  obtain ⟨j, hj⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hπ)
  have hjfst (x : L) : (j x).fst = x := LinearMap.congr_fun hj x
  have hjmul (p : BiPoly) (x : L) :
      j ((ψ p).fst * x) = ψ p * j x := by
    have h := j.map_smul (algebraMap BiPoly F p) x
    simp only [Algebra.smul_def] at h
    change j ((τ (algebraMap BiPoly F p)).fst * x) = τ (algebraMap BiPoly F p) * j x at h
    simpa only [hτ] using h
  have hC (c : ℂ) : ψ (Polynomial.C (Polynomial.C c)) = inl (algebraMap ℂ L c) := by
    change (Polynomial.C (Polynomial.C c)).eval₂
      (Polynomial.eval₂RingHom (algebraMap ℂ E) t') e' = _
    rw [Polynomial.eval₂_C]
    change (Polynomial.C c).eval₂ (algebraMap ℂ E) t' = _
    rw [Polynomial.eval₂_C, inl.commutes]
  have ht : ψ (Polynomial.C Polynomial.X) = t' := by
    change (Polynomial.C Polynomial.X).eval₂
      (Polynomial.eval₂RingHom (algebraMap ℂ E) t') e' = _
    rw [Polynomial.eval₂_C]
    exact Polynomial.eval₂_X _ _
  have he : ψ Polynomial.X = e' := Polynomial.eval₂_X _ _
  let D : L →ₗ[ℂ] L :=
    { toFun := fun x => (j x).snd
      map_add' := by
        intro x y
        change (j (x + y)).snd = (j x).snd + (j y).snd
        rw [map_add]
        rfl
      map_smul' := by
        intro c x
        have h := hjmul (Polynomial.C (Polynomial.C c)) x
        rw [hC, show (inl (algebraMap ℂ L c)).fst = algebraMap ℂ L c from rfl] at h
        simp only [RingHom.id_apply, Algebra.smul_def]
        change (j (algebraMap ℂ L c * x)).snd = algebraMap ℂ L c * (j x).snd
        rw [h, TrivSqZeroExt.snd_mul]
        rw [show (inl (algebraMap ℂ L c)).fst = algebraMap ℂ L c from rfl,
          show (inl (algebraMap ℂ L c)).snd = 0 from rfl, smul_zero, add_zero, smul_eq_mul] }
  refine ⟨D, ?_, ?_⟩
  · intro x
    change (j (t * x)).snd = t * (j x).snd
    have h := hjmul (Polynomial.C Polynomial.X) x
    rw [ht] at h
    rw [show j (t * x) = t' * j x from h, TrivSqZeroExt.snd_mul]
    rw [show t'.fst = t from rfl, show t'.snd = 0 from rfl, smul_zero, add_zero, smul_eq_mul]
  · intro x
    change (j (e * x)).snd = e * (j x).snd + x
    have h := hjmul Polynomial.X x
    rw [he] at h
    have hefst : e'.fst = e := by
      change e + 0 = e
      exact add_zero e
    have hesnd : e'.snd = 1 := by
      change 0 + 1 = (1 : L)
      exact zero_add 1
    rw [hefst] at h
    rw [h, TrivSqZeroExt.snd_mul, hefst, hesnd, hjfst, smul_eq_mul]
    congr 1
    change (1 : L) * x = x
    exact one_mul x

private theorem tensor_diagonal_syzygy {A L : Type*}
    [CommRing A] [Algebra ℂ A] [Field L] [Algebra ℂ L]
    (i : A →ₐ[ℂ] L) (hi : Function.Injective i) (t e : A)
    (hind : Function.Injective (bivariateEval (algebraMap ℂ L) (i t) (i e)))
    (r s : A ⊗[ℂ] A)
    (h : (e ⊗ₜ[ℂ] 1 - 1 ⊗ₜ[ℂ] e) * r +
      (t ⊗ₜ[ℂ] 1 - 1 ⊗ₜ[ℂ] t) * s = 0) :
    (Algebra.TensorProduct.lift (AlgHom.id ℂ A) (AlgHom.id ℂ A)
      (fun _ _ => Commute.all _ _)) r = 0 := by
  obtain ⟨D, hDt, hDe⟩ := field_direction (i t) (i e) hind
  let μ : A ⊗[ℂ] A →ₐ[ℂ] L :=
    Algebra.TensorProduct.lift i i (fun _ _ => Commute.all _ _)
  let δ : A ⊗[ℂ] A →ₗ[ℂ] L :=
    (LinearMap.mul' ℂ L).comp (TensorProduct.map (D.comp i.toLinearMap) i.toLinearMap)
  have hδ (x y : A) : δ (x ⊗ₜ[ℂ] y) = D (i x) * i y := by
    simp [δ]
  have hEt (u : A ⊗[ℂ] A) : δ ((e ⊗ₜ[ℂ] 1 - 1 ⊗ₜ[ℂ] e) * u) = μ u := by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      simp only [sub_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_sub,
        hδ, map_mul, hDe, μ, Algebra.TensorProduct.lift_tmul]
      ring
    | add x y hx hy => simp only [mul_add, map_add, hx, hy]
  have hTt (u : A ⊗[ℂ] A) : δ ((t ⊗ₜ[ℂ] 1 - 1 ⊗ₜ[ℂ] t) * u) = 0 := by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      simp only [sub_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_sub,
        hδ, map_mul, hDt]
      ring
    | add x y hx hy => simp only [mul_add, map_add, hx, hy, add_zero]
  have h' := congrArg δ h
  rw [map_add, hEt, hTt, add_zero, map_zero] at h'
  let diag : A ⊗[ℂ] A →ₐ[ℂ] A :=
    Algebra.TensorProduct.lift (AlgHom.id ℂ A) (AlgHom.id ℂ A) fun _ _ => Commute.all _ _
  have hcomp (u : A ⊗[ℂ] A) : μ u = i (diag u) := by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [μ, diag, Algebra.TensorProduct.lift_tmul]
    | add x y hx hy => simp only [map_add, hx, hy]
  exact hi ((hcomp r).symm.trans (h'.trans (map_zero i).symm))

private theorem valueAtOrigin_tensor (r : R) :
    valueAtOrigin (1 + 1) (tensorToGerms 1 1 r) =
      valueAtOrigin 1 ((Algebra.TensorProduct.lift (AlgHom.id ℂ (H 1))
        (AlgHom.id ℂ (H 1)) (fun _ _ => Commute.all _ _)) r) := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    simp only [tensorToGerms, Algebra.TensorProduct.lift_tmul, map_mul, AlgHom.id_apply]
    obtain ⟨_, f, hf, rfl⟩ := x
    obtain ⟨_, g, hg, rfl⟩ := y
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem exp_diagonal_syzygy (r s : R)
    (h : deltaGerm expGerm * r + deltaGerm coordGerm * s = 0) :
    valueAtOrigin (1 + 1) (tensorToGerms 1 1 r) = 0 := by
  let A := H 1
  letI : IsDomain A := origin_germs_domain
  let L := FractionRing A
  letI : Algebra ℂ L := ((algebraMap A L).comp (algebraMap ℂ A)).toAlgebra
  let i : A →ₐ[ℂ] L :=
    { __ := algebraMap A L
      commutes' := fun _ => rfl }
  have hi : Function.Injective i := IsFractionRing.injective A L
  have hind : Function.Injective (bivariateEval (algebraMap ℂ L) (i coordGerm) (i expGerm)) := by
    change Function.Injective (bivariateEval (i.toRingHom.comp (algebraMap ℂ A))
      (i.toRingHom coordGerm) (i.toRingHom expGerm))
    rw [← bivariateEval_comp]
    exact hi.comp exp_coord_independent
  have hz := tensor_diagonal_syzygy i hi coordGerm expGerm hind r s h
  rw [valueAtOrigin_tensor, hz, map_zero]

end OMA.S_mo_437593

open OMA.S_mo_437593

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_437593.main) := by
  intro hf
  apply diagonal_flat_obstruction (tensorToGerms 1 1).toRingHom
    (valueAtOrigin (1 + 1)).toRingHom (deltaGerm expGerm) (deltaGerm coordGerm)
    expDividedDifference analytic_diagonal_relation _ (hf 1 1)
  exact exp_diagonal_syzygy
