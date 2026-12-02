-- sprint: S63
import OMAStatements.S_mo_348205

open OMA.S_mo_348205
open scoped NNReal
open WithZero MonoidWithZeroHom

noncomputable section

private abbrev k := ZMod 2
private abbrev K := LaurentSeries k
private abbrev v : Valuation K ℤᵐ⁰ := Valued.v
private abbrev t : K := (PowerSeries.X : PowerSeries k)

private theorem vt : v t = exp (-1 : ℤ) := by
  have h := LaurentSeries.valuation_X_pow k 1
  simpa only [pow_one, Nat.cast_one] using h

private instance localRankOne : v.RankOne where
  hom' := (WithZeroMulInt.toNNReal (e := 2) (by norm_num)).comp ValueGroup₀.embedding
  strictMono' := (WithZeroMulInt.toNNReal_strictMono (e := 2) (by norm_num)).comp
    ValueGroup₀.embedding_strictMono
  exists_val_nontrivial := by
    exact ⟨t, by rw [vt]; simp, by rw [vt]; simp⟩

private instance localNorm : NontriviallyNormedField K :=
  Valued.toNontriviallyNormedField K ℤᵐ⁰

private instance localUltra : IsUltrametricDist K :=
  Valued.instIsUltrametricDist K ℤᵐ⁰

private def powerSeriesInteger : PowerSeries k ≃+* Valued.integer K := by
  refine (LaurentSeries.powerSeriesEquivSubring k).trans (RingEquiv.subringCongr ?_)
  ext x
  change x ∈ LaurentSeries.powerSeries_as_subring k ↔ x ∈ v.integer
  rw [Valuation.mem_integer_iff, LaurentSeries.val_le_one_iff_eq_coe k x]
  simp [LaurentSeries.powerSeries_as_subring]

private instance localIntegerLocal : IsLocalRing (Valued.integer K) :=
  powerSeriesInteger.isLocalRing

private instance localProper : ProperSpace K := by
  apply (Valued.integer.properSpace_iff_completeSpace_and_isDiscreteValuationRing_integer_and_finite_residueField
    (K := K) (Γ₀ := ℤᵐ⁰)).mpr
  refine ⟨inferInstance, IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing powerSeriesInteger, ?_⟩
  let e := (IsLocalRing.ResidueField.mapEquiv powerSeriesInteger.symm).trans
    (PowerSeries.residueFieldOfPowerSeries (k := k))
  exact Finite.of_injective _ e.injective

private instance localChar : CharP K 2 :=
  ((HahnSeries.C : k →+* K).charP_iff_charP 2).mp inferInstance

private theorem tsmall : ‖t‖ < 1 := by
  apply (Valued.toNormedField.norm_lt_one_iff (Γ₀ := ℤᵐ⁰)).mpr
  rw [vt, ← exp_zero]
  exact exp_lt_exp.mpr (by norm_num)

private theorem tnonsquare (x : K) : x ^ 2 ≠ t := by
  intro h
  have he := congrArg (fun y : K => log (v y)) h
  change log (v (x ^ 2)) = log (v t) at he
  rw [map_pow, log_pow, vt, log_exp] at he
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at he
  omega

private abbrev L := AlgebraicClosure K

private instance algNorm : NormedField L := spectralNorm.normedField K L
private instance algNormedAlgebra : NormedAlgebra K L := spectralNorm.normedAlgebra K L
private instance algUltra : IsUltrametricDist L :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    (isNonarchimedean_spectralNorm (K := K) (L := L))

private abbrev C := UniformSpace.Completion L

private theorem norm_map_base (x : K) : ‖algebraMap K C x‖ = ‖x‖ := by
  change ‖((algebraMap K L x : L) : C)‖ = ‖x‖
  simp

private instance completeNontrivial : NontriviallyNormedField C where
  __ := (inferInstance : NormedField C)
  non_trivial := by
    obtain ⟨x, hx⟩ := NontriviallyNormedField.non_trivial (α := K)
    exact ⟨algebraMap K C x, by rwa [norm_map_base]⟩

private instance completeUltra : IsUltrametricDist C :=
  IsUltrametricDist.of_normedAlgebra K

private instance completeChar : CharP C 2 :=
  ((algebraMap K C).charP_iff_charP 2).mp inferInstance

private theorem squares_surjective : Function.Surjective (fun z : C => z ^ 2) := by
  let f : C → C := fun z => z ^ 2
  have hd (x y : C) : dist (f x) (f y) = (dist x y) ^ 2 := by
    have h := (frobenius C 2).map_sub x y
    change (x - y) ^ 2 = x ^ 2 - y ^ 2 at h
    simp only [dist_eq_norm, f]
    rw [← h, norm_pow]
  have hu : IsUniformEmbedding f := by
    rw [Metric.isUniformEmbedding_iff']
    constructor
    · intro ε hε
      refine ⟨Real.sqrt ε, Real.sqrt_pos.2 hε, fun {a b} h => ?_⟩
      rw [hd, ← Real.sq_sqrt hε.le]
      exact pow_lt_pow_left₀ h dist_nonneg (by decide)
    · intro ε hε
      refine ⟨ε ^ 2, by positivity, fun {a b} h => ?_⟩
      rw [hd] at h
      by_contra! hle
      exact h.not_ge (pow_le_pow_left₀ hε.le hle 2)
  have hc : IsClosed (Set.range f) := hu.isUniformInducing.isComplete_range.isClosed
  have hdense : Dense (Set.range f) := by
    apply UniformSpace.Completion.denseRange_coe.mono
    rintro _ ⟨z, rfl⟩
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq z (n := 2) (by decide)
    refine ⟨(b : C), ?_⟩
    change (UniformSpace.Completion.coeRingHom b) ^ 2 = UniformSpace.Completion.coeRingHom z
    rw [← map_pow, hb]
  intro z
  have hz : z ∈ closure (Set.range f) := hdense z
  rwa [hc.closure_eq] at hz

/- Adapted from Mathlib Analysis.Normed.Field.Dense, Apache-2.0.
The Krasner argument needs the irreducible polynomial to be separable,
which also holds over a perfect field of positive characteristic. -/
open Polynomial in
set_option maxHeartbeats 800000 in
private theorem algClosed_of_perfect_denseRange {K L : Type*} [Field K] [NontriviallyNormedField L]
    [CompleteSpace L] [PerfectField L] [IsUltrametricDist L] [Algebra K L]
    (hi : DenseRange (algebraMap K L)) [IsAlgClosed K] : IsAlgClosed L := by
  -- Fix any monic irreducible polynomial `f` in `L`.
  -- Let `F` be the splitting field of `f`. Let `a` be a root of `f` in `F`.
  apply IsAlgClosed.of_exists_root
  intro f fmon firr
  have fnatdeg0 : f.natDegree ≠ 0 := (Irreducible.natDegree_pos firr).ne'
  let F := f.SplittingField
  let : NormedField F := spectralNorm.normedField L F
  let : NormedAlgebra L F := spectralNorm.normedAlgebra L F
  let a := rootOfSplits (SplittingField.splits f)
      (by simpa using degree_ne_of_natDegree_ne fnatdeg0)
  have fa0 : f.aeval a = 0 := by
    rw [← eval_map_algebraMap]
    exact eval_rootOfSplits (Polynomial.SplittingField.splits f)
      (by simpa using degree_ne_of_natDegree_ne fnatdeg0)
  -- Let `δ` be a positive real number such that `δ ≤ ‖a - a'‖` for
  -- every Galois conjugates `a'` of `a`
  classical
  let S : Finset F := {x ∈ (f.rootSet F).toFinset | x ≠ a}
  let δ : ℝ := if hS : S.Nonempty then Finset.min' (S.image fun x => ‖a - x‖)
      (Finset.image_nonempty.mpr hS) else 1
  have norm_sub_le : ∀ a' : F, IsConjRoot L a a' → a ≠ a' → δ ≤ ‖a - a'‖ := by
    intro a' conj ne
    by_cases hS : S.Nonempty <;> simp only [hS, ↓reduceDIte, δ]
    · apply Finset.min'_le (S.image fun x => ‖a - x‖) (‖a - a'‖)
      apply Finset.mem_image_of_mem
      simp only [minpoly.eq_of_irreducible_of_monic firr fa0 fmon, Finset.mem_filter,
        Set.mem_toFinset, S]
      rw [← (isConjRoot_iff_mem_minpoly_rootSet ⟨f, fmon, fa0⟩)]
      exact ⟨conj, ne.symm⟩
    · simp only [ne_eq, Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff,
      Set.mem_toFinset, not_not, S] at hS
      rw [isConjRoot_iff_mem_minpoly_rootSet ⟨f, fmon, fa0⟩,
          ← minpoly.eq_of_irreducible_of_monic firr fa0 fmon] at conj
      exact (ne (hS conj).symm).elim
  have δpos : δ > 0 := by
    by_cases hS : S.Nonempty <;> simp only [hS, ↓reduceDIte, δ]
    · simp only [gt_iff_lt, Finset.lt_min'_iff, Finset.mem_image, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
      rintro a' ha'
      simp only [Finset.mem_filter, Set.mem_toFinset, S] at ha'
      rw [norm_pos_iff, sub_ne_zero]
      exact ha'.2.symm
    · linarith
  have hε : (δ / (max ‖a‖ 1)) ^ f.natDegree / (f.natDegree + 1) > 0 := by positivity
  -- We can find a `g ∈ K[X]` whose coefficients sufficiently close to coefficients of `f`.
  -- By continuity of roots, there exists a root `b` of `g` in `K` such that `‖a - b‖ ≤ δ`.
  obtain ⟨g, gmon, gdeg, gcoeff⟩ :=
    exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt hi fmon hε
  let ⟨b, hb, hab⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt
      hε fa0 fmon (gmon.map _) (gdeg ▸ (g.natDegree_map _)) gcoeff
      (by simpa [Polynomial.map_map] using (IsAlgClosed.splits g).map ((algebraMap L F).comp _))
  have hab : ‖a - b‖ < δ := by
    rw [← Real.rpow_natCast, ← mul_comm_div, div_self, one_mul,
        ← Real.rpow_mul (div_pos δpos (by positivity)).le, mul_inv_cancel₀] at hab
    · simpa [mul_assoc, div_mul_cancel₀ _ (by positivity : (max ‖a‖ 1) > 0).ne'] using hab
    · simp [fnatdeg0]
    · positivity
  have bbot : b ∈ (⊥ : IntermediateField L F) := by
    rw [Polynomial.aroots_def, Splits.roots_map ((IsAlgClosed.splits g).map _),
        Multiset.mem_map] at hb
    obtain ⟨bCp, _, hbCp⟩ := hb
    rw [IntermediateField.mem_bot]
    exact ⟨bCp, hbCp⟩
  simp only [Polynomial.mem_roots', ne_eq, Polynomial.map_eq_zero, Polynomial.IsRoot.def,
    Polynomial.eval_map_algebraMap] at hb
  -- By Krasner's lemma, `a ∈ L(b) = L`. Thus `f` has a root in `L`.
  have abot : a ∈ (⊥ : IntermediateField L F) := by
    have masp : ((minpoly L a).map (algebraMap L F)).Splits := by
      simpa [minpoly.eq_of_irreducible_of_monic firr fa0 fmon] using
        (Polynomial.SplittingField.splits f)
    simpa [IntermediateField.adjoin_simple_eq_bot_iff.mpr bbot] using
      IsKrasner.krasner (PerfectField.separable_of_irreducible (minpoly.irreducible ⟨f, fmon, fa0⟩))
        masp ⟨(g.map _), gmon.map _, hb.2⟩ fun a' h1 h2 ↦ lt_of_lt_of_le hab (norm_sub_le a' h1 h2)
  obtain ⟨aCp, haCp⟩ := IntermediateField.mem_bot.mp abot
  use aCp
  apply_fun algebraMap L F
  · rwa [← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, haCp, map_zero]
  · exact RingHom.injective _

private instance completeAlgClosed : IsAlgClosed C := by
  let : ExpChar C 2 := .prime Nat.prime_two
  let : PerfectRing C 2 := PerfectRing.ofSurjective C 2 squares_surjective
  let : PerfectField C := PerfectRing.toPerfectField C 2
  exact algClosed_of_perfect_denseRange (K := L) UniformSpace.Completion.denseRange_coe

private theorem alg_dense : Dense {z : C | IsAlgebraic K z} := by
  apply UniformSpace.Completion.denseRange_coe.mono
  rintro _ ⟨z, rfl⟩
  exact IsAlgebraic.algHom (IsScalarTower.toAlgHom K L C)
    (Algebra.IsAlgebraic.isAlgebraic (R := K) z)

section Counterexample

variable {F E : Type*} [NormedField F] [IsUltrametricDist F]
  [NormedField E] [Algebra F E]

private abbrev e (n : ℕ) : Fin 1 →₀ ℕ := Finsupp.single 0 n

private def series (a : integerRing F) : MvPowerSeries (Fin 1) (integerRing F) :=
  MvPowerSeries.monomial (e 3) 1 - MvPowerSeries.monomial (e 1) a

private theorem jacobian (a : integerRing F) (ha : a ≠ 0) :
    (Matrix.of fun i _j : Fin 1 =>
      MvPowerSeries.constantCoeff (MvPowerSeries.pderiv (integerRing F) i (series a))).det ≠ 0 := by
  have he : e 3 ≠ e 1 := by
    intro h
    have := congrArg (fun f : Fin 1 →₀ ℕ => f 0) h
    simp at this
  rw [Matrix.det_fin_one]
  change MvPowerSeries.coeff 0 (MvPowerSeries.pderiv (integerRing F) 0 (series a)) ≠ 0
  rw [MvPowerSeries.coeff_pderiv]
  simp only [zero_add, Finsupp.zero_apply]
  simpa [series, MvPowerSeries.coeff_monomial, he, Ne.symm he] using ha

private theorem monomial_sum (b : integerRing F) (n : ℕ) (z : E) :
    HasSum (seriesTerm (MvPowerSeries.monomial (e n) b) (fun _ => z))
      (algebraMap F E (b : F) * z ^ n) := by
  have h (d : Fin 1 →₀ ℕ) (hd : d ≠ e n) :
      seriesTerm (MvPowerSeries.monomial (e n) b) (fun _ => z) d = 0 := by
    simp [seriesTerm, MvPowerSeries.coeff_monomial, hd]
  convert hasSum_single (e n) h using 1
  simp [seriesTerm]

private theorem series_zero (a : integerRing F) (z : E)
    (hz : z ^ 2 = algebraMap F E (a : F)) :
    HasSum (seriesTerm (series a) (fun _ => z)) 0 := by
  have h := (monomial_sum (1 : integerRing F) 3 z).sub (monomial_sum a 1 z)
  have he : algebraMap F E ((1 : integerRing F) : F) * z ^ 3 -
      algebraMap F E (a : F) * z ^ 1 = 0 := by
    change algebraMap F E 1 * z ^ 3 - algebraMap F E (a : F) * z ^ 1 = 0
    rw [← hz, map_one]
    ring
  rw [he] at h
  have heq : (fun d => seriesTerm (K := F)
      (MvPowerSeries.monomial (e 3) (1 : integerRing F)) (fun _ => z) d -
      seriesTerm (MvPowerSeries.monomial (e 1) a) (fun _ => z) d) =
      seriesTerm (series a) (fun _ => z) := by
    funext d
    simp [seriesTerm, series, sub_mul]
  rwa [heq] at h

omit [IsUltrametricDist F] in
private theorem square_root_not_separable [CharP F 2] (t : F)
    (ht : ∀ b : F, b ^ 2 ≠ t) (z : E) (hz : z ^ 2 = algebraMap F E t) :
    z ∉ separableClosure F E := by
  intro hs
  have hi : Irreducible (Polynomial.X ^ 2 - Polynomial.C t) :=
    X_pow_sub_C_irreducible_of_prime Nat.prime_two ht
  have hm := minpoly.eq_of_irreducible_of_monic hi
    (show Polynomial.aeval z (Polynomial.X ^ 2 - Polynomial.C t) = 0 by simp [hz])
    (Polynomial.monic_X_pow_sub_C t (by decide))
  have hs' : (minpoly F z).Separable := mem_separableClosure_iff.mp hs
  rw [← hm] at hs'
  have hd := (Polynomial.separable_iff_derivative_ne_zero hi).mp hs'
  apply hd
  have htwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
  simp [Polynomial.derivative_pow, htwo]

end Counterexample

universe u v'

private instance liftNormedField (F : Type*) [NormedField F] :
    NormedField (ULift.{u} F) where
  __ := (inferInstance : Field (ULift.{u} F))
  __ := (inferInstance : MetricSpace (ULift.{u} F))
  norm := fun x => ‖x.down‖
  dist_eq x y := NormedField.dist_eq x.down y.down
  norm_mul x y := norm_mul x.down y.down

private instance liftNontriviallyNormedField (F : Type*) [NontriviallyNormedField F] :
    NontriviallyNormedField (ULift.{u} F) where
  __ := liftNormedField F
  non_trivial := by
    obtain ⟨x, hx⟩ := NontriviallyNormedField.non_trivial (α := F)
    exact ⟨ULift.up x, hx⟩

private instance liftUltra (F : Type*) [NormedField F] [IsUltrametricDist F] :
    IsUltrametricDist (ULift.{u} F) :=
  ⟨fun x y z => IsUltrametricDist.dist_triangle_max x.down y.down z.down⟩

private instance liftAlgClosed (F : Type*) [Field F] [IsAlgClosed F] :
    IsAlgClosed (ULift.{u} F) := by
  apply IsAlgClosed.of_exists_root
  intro p hmon hirr
  let d : ULift.{u} F ≃+* F := ULift.ringEquiv
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_eval₂_eq_zero d.toRingHom p
    (Polynomial.degree_ne_of_natDegree_ne hirr.natDegree_pos.ne')
  refine ⟨d.symm a, d.injective ?_⟩
  rw [map_zero, ← Polynomial.eval₂_id]
  change d.toRingHom (p.eval₂ (RingHom.id _) (d.symm a)) = 0
  rw [Polynomial.hom_eval₂, RingHom.comp_id]
  change p.eval₂ d.toRingHom (d (d.symm a)) = 0
  rwa [RingEquiv.apply_symm_apply]

private theorem lift_dense : let _ : Algebra (ULift.{u} K) (ULift.{v'} C) := ULift.algebra' K (ULift.{v'} C)
    Dense {z : ULift.{v'} C | IsAlgebraic (ULift.{u} K) z} := by
  intro
  have hd : Dense {z : ULift.{v'} C | IsAlgebraic K z.down} :=
    alg_dense.preimage (Homeomorph.ulift : ULift.{v'} C ≃ₜ C).isOpenMap
  refine hd.mono fun z hc => ?_
  obtain ⟨p, hp, he⟩ := hc
  let f : K →+* ULift.{u} K := ULift.ringEquiv.symm.toRingHom
  refine ⟨p.map f, Polynomial.map_ne_zero hp, ?_⟩
  let d : ULift.{v'} C →+* C := ULift.ringEquiv.toRingHom
  apply d.injective
  change d (Polynomial.eval₂ (algebraMap (ULift.{u} K) (ULift.{v'} C)) z (p.map f)) = 0
  rw [Polynomial.eval₂_map, Polynomial.hom_eval₂]
  have hcomp : d.comp ((algebraMap (ULift.{u} K) (ULift.{v'} C)).comp f) =
      algebraMap K C := RingHom.ext fun x => rfl
  rw [hcomp]
  exact he

set_option maxHeartbeats 800000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_348205.main) := by
  intro h
  let F := ULift K
  let E := ULift C
  let : Algebra F E := ULift.algebra' K E
  let : LocallyCompactSpace F :=
    (Homeomorph.ulift : F ≃ₜ K).isClosedEmbedding.locallyCompactSpace
  have hnorm (x : F) : ‖algebraMap F E x‖ = ‖x‖ := norm_map_base x.down
  have hiso : Isometry (algebraMap F E) :=
    AddMonoidHomClass.isometry_of_norm _ hnorm
  let t' : F := ULift.up t
  have hs : ‖t'‖ < 1 := tsmall
  have ht (x : F) : x ^ 2 ≠ t' := by
    intro hx
    exact tnonsquare x.down (congrArg ULift.down hx)
  let a : integerRing F := ⟨t', (Valuation.mem_integer_iff _ t').mpr
    (show ‖t'‖₊ ≤ 1 from hs.le)⟩
  have ha : a ≠ 0 := by
    intro h0
    have : t' = 0 := congrArg Subtype.val h0
    exact ht 0 (by simp [this])
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F E t') (n := 2) (by decide)
  have hzball : z ∈ integralOpenBall F E := by
    refine ⟨⟨Polynomial.X ^ 2 - Polynomial.C a,
      Polynomial.monic_X_pow_sub_C a (by decide), ?_⟩, ?_⟩
    · simpa [a] using sub_eq_zero.mpr hz
    · have hnormz := congrArg norm hz
      rw [norm_pow, hnorm] at hnormz
      nlinarith [norm_nonneg z]
  have hzsep := h F E hiso lift_dense 1 (fun _ => series a) (jacobian a ha) (fun _ => z)
    (fun _ => hzball) (fun _ => series_zero a z hz) 0
  exact square_root_not_separable t' ht z hz hzsep
