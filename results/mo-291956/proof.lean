import OMAStatements.S_mo_291956

open OMA.S_mo_291956

lemma mo291956_poly_map (K : Type*) [Field K] :
    Algebra.algHom K (Polynomial K) (RatFunc K) = Polynomial.aeval RatFunc.X := by
  apply Polynomial.algHom_ext
  rw [Polynomial.aeval_X]
  exact RatFunc.algebraMap_X

noncomputable def mo291956_invHom (K : Type*) [Field K] : RatFunc K →ₐ[K] RatFunc K := by
  have ht : Transcendental K (RatFunc.X : RatFunc K)⁻¹ := by
    apply RatFunc.transcendental_of_ne_C
    rintro ⟨a, ha⟩
    have hh := congrArg RatFunc.intDegree ha
    simp [RatFunc.intDegree_inv, RatFunc.intDegree_X, RatFunc.intDegree_C] at hh
  apply IsFractionRing.liftAlgHom (g := Polynomial.aeval (RatFunc.X : RatFunc K)⁻¹)
  apply (injective_iff_map_eq_zero _).2
  intro p hp
  by_contra hn
  exact ht ⟨p, hn, hp⟩

lemma mo291956_invHom_X (K : Type*) [Field K] :
    mo291956_invHom K RatFunc.X = (RatFunc.X : RatFunc K)⁻¹ := by
  conv_lhs => rw [← RatFunc.algebraMap_X]
  rw [mo291956_invHom, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  exact Polynomial.aeval_X _

noncomputable def mo291956_invEquiv (K : Type*) [Field K] : RatFunc K ≃ₐ[K] RatFunc K := by
  have hi : (mo291956_invHom K).comp (mo291956_invHom K) = AlgHom.id K (RatFunc K) := by
    apply IsLocalization.algHom_ext (nonZeroDivisors (Polynomial K))
    apply Polynomial.algHom_ext
    simp [mo291956_poly_map, mo291956_invHom_X]
  have hinv : Function.Involutive (mo291956_invHom K) := fun z => AlgHom.congr_fun hi z
  exact AlgEquiv.ofBijective _ hinv.bijective

lemma mo291956_invEquiv_X (K : Type*) [Field K] :
    mo291956_invEquiv K RatFunc.X = (RatFunc.X : RatFunc K)⁻¹ :=
  mo291956_invHom_X K

lemma mo291956_eval_comp {K F : Type*} [Field K] [Field F] [Algebra K F]
    (e : RatFunc K ≃ₐ[K] F) :
    e.toAlgHom.comp (Algebra.algHom K (Polynomial K) (RatFunc K)) =
      Polynomial.aeval (e RatFunc.X) := by
  apply Polynomial.algHom_ext
  simp [mo291956_poly_map]

lemma mo291956_model {K F : Type*} [Field K] [Field F] [Algebra K F]
    (e : RatFunc K ≃ₐ[K] F) :
    let A : Subalgebra K F := (Polynomial.aeval (e RatFunc.X)).range
    Algebra.Smooth K A ∧ IsFractionRing A F := by
  let f := e.toAlgHom.comp (Algebra.algHom K (Polynomial K) (RatFunc K))
  have hf : Function.Injective f :=
    e.injective.comp (IsFractionRing.injective (Polynomial K) (RatFunc K))
  change Algebra.Smooth K (Polynomial.aeval (e RatFunc.X)).range ∧
    IsFractionRing (Polynomial.aeval (e RatFunc.X)).range F
  rw [← mo291956_eval_comp e]
  change Algebra.Smooth K f.range ∧ IsFractionRing f.range F
  let E := AlgEquiv.ofInjective f hf
  have : Algebra.Smooth K (Polynomial K) := ⟨inferInstance, inferInstance⟩
  refine ⟨Algebra.Smooth.of_equiv E, ?_⟩
  let : Algebra (Polynomial K) F := f.toRingHom.toAlgebra
  let e' : RatFunc K ≃ₐ[Polynomial K] F :=
    { e.toRingEquiv with commutes' := fun p => rfl }
  let : IsFractionRing (Polynomial K) F := IsFractionRing.of_algEquiv e'
  apply IsFractionRing.of_ringEquiv_left E.symm.toRingEquiv
  intro x
  change (x : F) = f (E.symm x)
  exact (congrArg Subtype.val (E.apply_symm_apply x)).symm

lemma mo291956_chain {K F : Type*} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : F) (p : Polynomial K) :
    D (Polynomial.aeval u p) = Polynomial.aeval u (Polynomial.derivative p) * D u := by
  have h := Derivation.compAEval_eq u D p
  rw [Derivation.compAEval_apply] at h
  have hh := congrArg (Module.AEval.of K F u).symm h
  simpa only [LinearEquiv.symm_apply_apply, Module.AEval.of_symm_smul, smul_eq_mul] using hh

lemma mo291956_eval_inj {K F : Type*} [Field K] [Field F] [Algebra K F]
    (e : RatFunc K ≃ₐ[K] F) :
    Function.Injective (fun D : Derivation K F F => D (e RatFunc.X)) := by
  intro D E h
  change D (e RatFunc.X) = E (e RatFunc.X) at h
  have he (p : Polynomial K) :
      D (e (algebraMap (Polynomial K) (RatFunc K) p)) =
        E (e (algebraMap (Polynomial K) (RatFunc K) p)) := by
    have hh := AlgHom.congr_fun (mo291956_eval_comp e) p
    change e (algebraMap (Polynomial K) (RatFunc K) p) = _ at hh
    rw [hh, mo291956_chain, mo291956_chain, h]
  ext z
  obtain ⟨p, q, _, hpq⟩ := IsFractionRing.div_surjective (Polynomial K) (e.symm z)
  have hz : e (algebraMap (Polynomial K) (RatFunc K) p) /
      e (algebraMap (Polynomial K) (RatFunc K) q) = z := by
    simpa using congrArg e hpq
  rw [← hz, div_eq_mul_inv, D.leibniz, E.leibniz, D.leibniz_inv, E.leibniz_inv, he, he]

lemma mo291956_derivation {K F : Type*} [Field K] [Field F] [Algebra K F]
    (e : RatFunc K ≃ₐ[K] F) : ∃ D : Derivation K F F, D (e RatFunc.X) = 1 := by
  let u := e RatFunc.X
  let g : Polynomial K →ₐ[K] TrivSqZeroExt F F := Polynomial.aeval ⟨u, 1⟩
  let fst := TrivSqZeroExt.fstHom K F F
  have hg : fst.comp g = e.toAlgHom.comp (Algebra.algHom K (Polynomial K) (RatFunc K)) := by
    apply Polynomial.algHom_ext
    rw [mo291956_poly_map]
    simp only [AlgHom.comp_apply, Polynomial.aeval_X]
    have hx : g Polynomial.X = ⟨u, 1⟩ := Polynomial.aeval_X _
    rw [hx]
    rfl
  have hunit (p : ↥(nonZeroDivisors (Polynomial K))) : IsUnit (g p) := by
    apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
    apply isUnit_iff_ne_zero.mpr
    change fst (g p) ≠ 0
    have hp := AlgHom.congr_fun hg (p : Polynomial K)
    change fst (g p) = e (algebraMap (Polynomial K) (RatFunc K) p) at hp
    rw [hp, map_ne_zero_iff e e.injective]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial K) (RatFunc K))).2
      (mem_nonZeroDivisors_iff_ne_zero.mp p.property)
  let l : RatFunc K →+* TrivSqZeroExt F F := IsLocalization.lift (g := g.toRingHom) hunit
  have hl (p : Polynomial K) : l (algebraMap (Polynomial K) (RatFunc K) p) = g p :=
    IsLocalization.lift_eq hunit p
  let L : RatFunc K →ₐ[K] TrivSqZeroExt F F :=
    { l with
      commutes' := fun a => by
        change l (algebraMap K (RatFunc K) a) = _
        rw [IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K), hl, AlgHom.commutes] }
  have hL : fst.comp L = e.toAlgHom := by
    apply IsLocalization.algHom_ext (nonZeroDivisors (Polynomial K))
    apply Polynomial.algHom_ext
    change fst (l (algebraMap (Polynomial K) (RatFunc K) Polynomial.X)) = e _
    rw [hl]
    exact AlgHom.congr_fun hg _
  let G := L.comp e.symm.toAlgHom
  have hfst (z : F) : (G z).fst = z := by
    have h := AlgHom.congr_fun hL (e.symm z)
    change (G z).fst = e (e.symm z) at h
    simpa using h
  let D : Derivation K F F := Derivation.mk'
    (((TrivSqZeroExt.sndHom F F).restrictScalars K).comp G.toLinearMap) (by
      intro a b
      change (G (a * b)).snd = a • (G b).snd + b • (G a).snd
      rw [map_mul, TrivSqZeroExt.snd_mul, hfst, hfst]
      simp [smul_eq_mul, mul_comm])
  refine ⟨D, ?_⟩
  change (L (e.symm (e RatFunc.X))).snd = 1
  rw [e.symm_apply_apply, ← RatFunc.algebraMap_X]
  change (l (algebraMap (Polynomial K) (RatFunc K) Polynomial.X)).snd = 1
  rw [hl]
  have hx : g Polynomial.X = ⟨u, 1⟩ := Polynomial.aeval_X _
  rw [hx]
  rfl

lemma mo291956_degree_mul_le {K : Type*} [Field K] {x y : RatFunc K}
    (hx : x.intDegree ≤ 0) (hy : y.intDegree ≤ 0) : (x * y).intDegree ≤ 0 := by
  by_cases hx0 : x = 0
  · simp [hx0, RatFunc.intDegree_zero]
  by_cases hy0 : y = 0
  · simp [hy0, RatFunc.intDegree_zero]
  rw [RatFunc.intDegree_mul hx0 hy0]
  omega

lemma mo291956_degree_pow {K : Type*} [Field K] {x : RatFunc K}
    (hx : x ≠ 0) (m : ℕ) : (x ^ m).intDegree = m * x.intDegree := by
  induction m with
  | zero => simp [RatFunc.intDegree_one]
  | succ m ih =>
    rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ hx) hx, ih, Nat.cast_succ, add_mul, one_mul]

lemma mo291956_degree_inv_eval {K : Type*} [Field K] (p : Polynomial K) :
    (Polynomial.aeval (RatFunc.X : RatFunc K)⁻¹ p).intDegree ≤ 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    let x := Polynomial.aeval (RatFunc.X : RatFunc K)⁻¹ p
    let y := Polynomial.aeval (RatFunc.X : RatFunc K)⁻¹ q
    change (x + y).intDegree ≤ 0
    by_cases h0 : x + y = 0
    · simp [h0, RatFunc.intDegree_zero]
    by_cases hy0 : y = 0
    · simpa [hy0] using hp
    exact (RatFunc.intDegree_add_le hy0 h0).trans (max_le hp hq)
  | monomial n a =>
    rw [Polynomial.aeval_monomial]
    apply mo291956_degree_mul_le
    · change (RatFunc.C a).intDegree ≤ 0
      rw [RatFunc.intDegree_C]
    · rw [mo291956_degree_pow (inv_ne_zero RatFunc.X_ne_zero), RatFunc.intDegree_inv,
        RatFunc.intDegree_X]
      simp

lemma mo291956_reg_chart {K F : Type*} [Field K] [Field F] [Algebra K F]
    (e : RatFunc K ≃ₐ[K] F) (D : Fin 1 → Derivation K F F) (m : ℕ) (c : F)
    (h : IsRegularPluriform D m c) :
    ∃ p : Polynomial K, c = Polynomial.aeval (e RatFunc.X) p * D 0 (e RatFunc.X) ^ m := by
  let u := e RatFunc.X
  let A : Subalgebra K F := (Polynomial.aeval u).range
  have hc := h A (mo291956_model e)
  have he :
      Submodule.span A (Set.range fun x : Fin 1 → A =>
        Matrix.det (Matrix.of fun i j => D i (x j : F))) ≤ A ∙ D 0 u := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨p, hp⟩ : ∃ p : Polynomial K, Polynomial.aeval u p = (x 0 : F) := (x 0).property
    change (Matrix.of fun (i j : Fin 1) => D i (x j : F)).det ∈ _
    rw [Matrix.det_fin_one]
    change D 0 (x 0 : F) ∈ _
    rw [← hp, mo291956_chain]
    exact Submodule.mem_span_singleton.mpr
      ⟨⟨Polynomial.aeval u (Polynomial.derivative p), ⟨_, rfl⟩⟩, rfl⟩
  have hh : c ∈ (A ∙ D 0 u) ^ m := (pow_le_pow_left' he m) hc
  rw [Submodule.span_pow, Set.singleton_pow] at hh
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hh
  obtain ⟨p, hp⟩ : ∃ p : Polynomial K, Polynomial.aeval u p = (a : F) := a.property
  exact ⟨p, by rw [hp, ← ha]; rfl⟩

lemma mo291956_not_general_type {K F : Type*} [Field K] [Field F] [Algebra K F]
    (e : RatFunc K ≃ₐ[K] F) : ¬ IsOfGeneralType K F := by
  rintro ⟨d, B, m, hm, c, _, hc, hreg, _, _⟩
  let L : Derivation K F F →ₗ[F] F :=
    { toFun := fun D => D (e RatFunc.X)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL : Function.Injective L := mo291956_eval_inj e
  have hdle := LinearMap.finrank_le_finrank_of_injective hL
  rw [Module.finrank_eq_card_basis B, Module.finrank_self, Fintype.card_fin] at hdle
  have hd0 : d ≠ 0 := by
    rintro rfl
    obtain ⟨D, hD⟩ := mo291956_derivation e
    have hz : D = 0 := B.repr.injective (Subsingleton.elim _ _)
    simp [hz] at hD
  have hd : d = 1 := by omega
  subst d
  let u := e RatFunc.X
  have hu : B 0 u ≠ 0 := by
    intro hz
    apply B.ne_zero 0
    apply hL
    exact hz
  obtain ⟨p, hp⟩ := mo291956_reg_chart e B m c hreg
  obtain ⟨q, hq⟩ := mo291956_reg_chart ((mo291956_invEquiv K).trans e) B m c hreg
  change c = Polynomial.aeval u p * B 0 u ^ m at hp
  have he : ((mo291956_invEquiv K).trans e) RatFunc.X = u⁻¹ := by
    change e (mo291956_invEquiv K RatFunc.X) = _
    rw [mo291956_invEquiv_X, map_inv₀]
  rw [he, Derivation.leibniz_inv, smul_eq_mul, mul_pow, ← mul_assoc] at hq
  have hh : Polynomial.aeval u p =
      Polynomial.aeval u⁻¹ q * (-u⁻¹ ^ 2) ^ m := by
    apply mul_right_cancel₀ (pow_ne_zero m hu)
    exact hp.symm.trans hq
  have heval (v : RatFunc K) (f : Polynomial K) :
      e (Polynomial.aeval v f) = Polynomial.aeval (e v) f := by
    have hcomp : e.toAlgHom.comp (Polynomial.aeval v) = Polynomial.aeval (e v) := by
      apply Polynomial.algHom_ext
      simp only [AlgHom.comp_apply, Polynomial.aeval_X]
      rfl
    exact AlgHom.congr_fun hcomp f
  let a := Polynomial.aeval (RatFunc.X : RatFunc K) p
  let b := Polynomial.aeval (RatFunc.X : RatFunc K)⁻¹ q
  let z : RatFunc K := -((RatFunc.X : RatFunc K)⁻¹ ^ 2)
  have hab : a = b * z ^ m := by
    apply e.injective
    simp only [a, b, z, map_mul, map_pow, map_neg, heval, map_inv₀]
    exact hh
  have ha0 : a ≠ 0 := by
    intro ha
    apply hc
    rw [hp, ← heval, show Polynomial.aeval (RatFunc.X : RatFunc K) p = a from rfl, ha, map_zero,
      zero_mul]
  have hb0 : b ≠ 0 := by
    intro hb
    exact ha0 (by rw [hab, hb, zero_mul])
  have hz0 : z ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero RatFunc.X_ne_zero))
  have hz : z.intDegree = -2 := by
    change (-((RatFunc.X : RatFunc K)⁻¹ ^ 2)).intDegree = -2
    rw [RatFunc.intDegree_neg, mo291956_degree_pow (inv_ne_zero (RatFunc.X_ne_zero (K := K))),
      RatFunc.intDegree_inv, RatFunc.intDegree_X]
    norm_num
  have ha : 0 ≤ a.intDegree := by
    have h := AlgHom.congr_fun (mo291956_poly_map K) p
    change (algebraMap (Polynomial K) (RatFunc K)) p = a at h
    rw [← h, RatFunc.intDegree_polynomial]
    positivity
  have hb : b.intDegree ≤ 0 := mo291956_degree_inv_eval q
  rw [hab, RatFunc.intDegree_mul hb0 (pow_ne_zero m hz0), mo291956_degree_pow hz0, hz] at ha
  omega
lemma mo291956_line {R : Type*} [CommRing R] {n : ℕ} (h : 2 < n)
    (b : Fin (n + 1) → R) (t : R) (i : Fin (n + 1)) :
    determinantEquation h 2 b (fun j => 1 + b j * t) i = 0 := by
  let M : Matrix (Option (Fin 3)) (Option (Fin 3)) R :=
    Matrix.of fun row col => (b (col.elim i (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt h))))) ^
      (row.elim 0 Fin.val)
  have he (e : Fin 3) : (M.updateRow none (M (some e))).det = 0 := by
    apply Matrix.det_zero_of_row_eq (i := none) (j := some e) (by simp)
    ext j
    simp
  have hm : (Matrix.of fun (row col : Option (Fin 3)) =>
      let j := col.elim i (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt h)))
      match row with
      | some e => b j ^ e.val
      | none => (1 + b j * t) ^ 2) =
      M.updateRow none (M (some 0) + (2 * t) • M (some 1) + t ^ 2 • M (some 2)) := by
    ext row col
    cases row with
    | none =>
      simp [M, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    | some e => simp [M]
  unfold determinantEquation
  refine (congrArg Matrix.det hm).trans ?_
  rw [Matrix.det_updateRow_add, Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
    Matrix.det_updateRow_smul, he, he, he]
  simp

def mo291956_b {K : Type*} [Field K] (j : Fin 7) : K := j.val

noncomputable def mo291956_map {K : Type*} [Field K] : MvPolynomial (Fin 6) K →ₐ[K] Polynomial K :=
  MvPolynomial.aeval fun j => 1 + Polynomial.C (mo291956_b j.succ) *
    Polynomial.X

lemma mo291956_map_surj {K : Type*} [Field K] : Function.Surjective (mo291956_map (K := K)) := by
  let g : Polynomial K →ₐ[K] MvPolynomial (Fin 6) K :=
    Polynomial.aeval (MvPolynomial.X (0 : Fin 6) - 1)
  have he : mo291956_map.comp g = AlgHom.id K (Polynomial K) := by
    apply Polynomial.algHom_ext
    simp [g, mo291956_map, mo291956_b]
  intro p
  exact ⟨g p, AlgHom.congr_fun he p⟩

lemma mo291956_equations {k : Type*} [Field k] {K : Type*} [Field K] [Algebra k K] :
    chartEquations (by decide : 2 < 6) 2
      (fun j => algebraMap k K (mo291956_b j)) 0 ⊆ RingHom.ker (mo291956_map (K := K)) := by
  rintro p ⟨i, rfl⟩
  have hb (j : Fin 7) : algebraMap k K (mo291956_b j) = mo291956_b j := by
    exact map_natCast _ _
  let y := Fin.insertNth (α := fun _ => MvPolynomial (Fin 6) K)
    (0 : Fin 7) 1 MvPolynomial.X
  change mo291956_map (determinantEquation _ 2
    (fun j => MvPolynomial.C (algebraMap k K (mo291956_b j))) y i.val) = 0
  have hy (j : Fin 7) : mo291956_map (y j) =
      1 + Polynomial.C (algebraMap k K (mo291956_b j)) * Polynomial.X := by
    refine Fin.cases ?_ (fun u => ?_) j
    · simp [y, hb, mo291956_b]
    · simp [y, hb, mo291956_map]
  unfold determinantEquation
  rw [show mo291956_map _ = mo291956_map.toRingHom _ from rfl, RingHom.map_det]
  have hz := mo291956_line (by decide : 2 < 6)
    (fun j => Polynomial.C (algebraMap k K (mo291956_b j))) Polynomial.X i.val
  unfold determinantEquation at hz
  refine Eq.trans (congrArg Matrix.det ?_) hz
  ext row col
  cases row <;> simp [RingHom.mapMatrix, hy]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_291956.main) := by
  intro h
  let k := ULift ℚ
  have : CharZero k := ⟨fun _ _ hab => Nat.cast_injective (R := ℚ) (congrArg ULift.down hab)⟩
  let K := AlgebraicClosure k
  let I : Ideal (MvPolynomial (Fin 6) K) := RingHom.ker (mo291956_map (K := K))
  have : I.IsPrime := RingHom.ker_isPrime _
  have hb : Function.Injective (mo291956_b (K := k)) :=
    fun _ _ he => Fin.ext (Nat.cast_injective he)
  have he := h k 2 2 6 (by decide) (by decide) (by decide) (by decide)
    mo291956_b hb 0 I (mo291956_equations (k := k))
  let e0 : (MvPolynomial (Fin 6) K ⧸ I) ≃ₐ[K] Polynomial K :=
    Ideal.quotientKerAlgEquivOfSurjective mo291956_map_surj
  let e : FractionRing (MvPolynomial (Fin 6) K ⧸ I) ≃ₐ[K] RatFunc K :=
    IsFractionRing.algEquivOfAlgEquiv e0
  exact mo291956_not_general_type e.symm he
