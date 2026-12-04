import OMAStatements.S_mo_67085

open scoped NumberField NumberField.mixedEmbedding
open NumberField OMA.S_mo_67085 IsDedekindDomain MeasureTheory

namespace OMA.Mo67085
variable {K : Type} [Field K]

lemma span_ne_bot {a : 𝓞 K} (ha : a ≠ 0) : Ideal.span {a} ≠ ⊥ := by simpa

variable [NumberField K]

lemma norm_ne_zero {J : Ideal (𝓞 K)} (hJ : J ≠ ⊥) : J.absNorm ≠ 0 :=
  fun h => hJ (Ideal.absNorm_eq_zero_iff.mp h)

lemma maxPow_eq (p : HeightOneSpectrum (𝓞 K)) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    p.maxPowDividing I = p.asIdeal ^ multiplicity p.asIdeal I := by
  rw [p.maxPowDividing_eq_pow_multiset_count hI, p.count_normalizedFactors_eq_multiplicity hI]

lemma norm_maxPow (p : HeightOneSpectrum (𝓞 K)) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    ((p.maxPowDividing I).absNorm : ℝ) = (p.asIdeal.absNorm : ℝ) ^ multiplicity p.asIdeal I := by
  rw [maxPow_eq p hI, map_pow, Nat.cast_pow]

lemma place_int (p : HeightOneSpectrum (𝓞 K)) {a : 𝓞 K} (ha : a ≠ 0) :
    (FinitePlace.equivHeightOneSpectrum.symm p) (a : K) =
      ((p.asIdeal.absNorm : ℝ) ^ multiplicity p.asIdeal (Ideal.span {a}))⁻¹ := by
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding_int,
    p.intValuation_eq_exp_neg_multiplicity ha, WithZero.exp_neg, map_inv₀, NNReal.coe_inv]
  congr 1

lemma pair_multiplicity (p : HeightOneSpectrum (𝓞 K)) {a b : 𝓞 K} (ha : a ≠ 0) (hb : b ≠ 0) :
    multiplicity p.asIdeal (generatedIdeal a b) =
      min (multiplicity p.asIdeal (Ideal.span {a})) (multiplicity p.asIdeal (Ideal.span {b})) := by
  let I := generatedIdeal a b
  have hI : I ≠ ⊥ := by
    intro he
    have hm : b ∈ I := Ideal.subset_span (by simp)
    exact hb (by simpa [he] using hm)
  have fp : ∀ (J : Ideal (𝓞 K)), J ≠ ⊥ → FiniteMultiplicity p.asIdeal J :=
    fun J hJ => FiniteMultiplicity.of_prime_left p.prime hJ
  apply Nat.le_antisymm
  · rw [le_min_iff]
    have h := Ideal.dvd_iff_le.mp (pow_multiplicity_dvd p.asIdeal I)
    change generatedIdeal a b ≤ _ at h
    rw [generatedIdeal, Ideal.span_insert, sup_le_iff] at h
    exact ⟨(fp _ (span_ne_bot ha)).pow_dvd_iff_le_multiplicity.mp (Ideal.dvd_iff_le.mpr h.1),
      (fp _ (span_ne_bot hb)).pow_dvd_iff_le_multiplicity.mp (Ideal.dvd_iff_le.mpr h.2)⟩
  · apply (fp I hI).pow_dvd_iff_le_multiplicity.mp
    rw [Ideal.dvd_iff_le]
    change generatedIdeal a b ≤ _
    rw [generatedIdeal, Ideal.span_insert, sup_le_iff]
    exact ⟨Ideal.dvd_iff_le.mp ((fp _ (span_ne_bot ha)).pow_dvd_iff_le_multiplicity.mpr (min_le_left _ _)),
      Ideal.dvd_iff_le.mp ((fp _ (span_ne_bot hb)).pow_dvd_iff_le_multiplicity.mpr (min_le_right _ _))⟩

lemma absNorm_factor {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    (I.absNorm : ℝ) = ∏ᶠ p : HeightOneSpectrum (𝓞 K), ((p.maxPowDividing I).absNorm : ℝ) := by
  classical
  have hf : Function.HasFiniteMulSupport (fun p : HeightOneSpectrum (𝓞 K) => p.maxPowDividing I) := by
    apply (Ideal.finite_factors hI).subset
    intro p hp
    change p.maxPowDividing I ≠ 1 at hp
    change p.asIdeal ∣ I
    by_contra hn
    have hm : multiplicity p.asIdeal I = 0 := by
      by_contra hm
      have hd : p.asIdeal ^ 1 ∣ I :=
        (FiniteMultiplicity.of_prime_left p.prime hI).pow_dvd_iff_le_multiplicity.mpr
          (Nat.one_le_iff_ne_zero.mpr hm)
      exact hn (by simpa using hd)
    exact hp (by simp [maxPow_eq p hI, hm])
  let f : Ideal (𝓞 K) →* ℝ :=
    (Nat.castRingHom ℝ).toMonoidHom.comp Ideal.absNorm.toMonoidHom
  calc
    f I = f (∏ᶠ p : HeightOneSpectrum (𝓞 K), p.maxPowDividing I) :=
      congrArg f (Ideal.finprod_heightOneSpectrum_factorization hI).symm
    _ = _ := f.map_finprod hf

lemma finite_pair (a b : 𝓞 K) (hb : b ≠ 0) :
    (∏ᶠ v : FinitePlace K, max (v (a : K)) (v (b : K))) =
      (Ideal.absNorm (generatedIdeal a b) : ℝ)⁻¹ := by
  by_cases ha : a = 0
  · subst a
    have hv (v : FinitePlace K) : max (v (0 : 𝓞 K)) (v (b : K)) = v (b : K) := by
      simp
    simp_rw [hv, FinitePlace.prod_eq_inv_abs_norm_int hb]
    rw [generatedIdeal, Ideal.span_insert, Ideal.span_singleton_zero, bot_sup_eq,
      Ideal.absNorm_span_singleton]
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  let I := generatedIdeal a b
  have hI : I ≠ ⊥ := by
    intro he
    have hm : b ∈ I := Ideal.subset_span (by simp)
    exact hb (by simpa [he] using hm)
  rw [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
  change _ = (I.absNorm : ℝ)⁻¹
  rw [absNorm_factor hI, ← finprod_inv_distrib]
  congr 1
  funext p
  rw [norm_maxPow p hI, pair_multiplicity p ha hb, place_int p ha, place_int p hb]
  have hp : (1 : ℝ) ≤ p.asIdeal.absNorm := by
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal p).le
  generalize multiplicity p.asIdeal (Ideal.span {a}) = m
  generalize multiplicity p.asIdeal (Ideal.span {b}) = n
  rcases le_total m n with h | h
  · rw [min_eq_left h, max_eq_left]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hp h)
  · rw [min_eq_right h, max_eq_right]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hp h)

lemma place_pair (a b : 𝓞 K) (hb : b ≠ 0) :
    Height.mulHeight₁ ((a : K) / (b : K)) * Ideal.absNorm (generatedIdeal a b) =
      ∏ v : InfinitePlace K, max (v (a : K)) (v (b : K)) ^ v.mult := by
  let z : Fin 2 → K := ![(a : K), (b : K)]
  let I := generatedIdeal a b
  have hbK : (b : K) ≠ 0 := RingOfIntegers.coe_eq_zero_iff.not.mpr hb
  have hI : I ≠ ⊥ := by
    intro he
    have hm : b ∈ I := Ideal.subset_span (by simp)
    exact hb (by simpa [he] using hm)
  have hz : z ≠ 0 := by
    intro h
    exact hbK (congrFun h 1)
  have hscale : (b : K) • ![(a : K) / (b : K), 1] = z := by
    ext i
    fin_cases i
    · change (b : K) * ((a : K) / (b : K)) = (a : K)
      rw [mul_comm, div_mul_cancel₀ _ hbK]
    · change (b : K) * 1 = (b : K)
      exact mul_one _
  have sup_pair (g : K → ℝ) : (⨆ i : Fin 2, g (z i)) = max (g (a : K)) (g (b : K)) := by
    have hd := (Set.finite_range (fun i : Fin 2 => g (z i))).bddAbove
    refine le_antisymm (ciSup_le fun i => ?_) (max_le (le_ciSup hd 0) (le_ciSup hd 1))
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  rw [Height.mulHeight₁_eq_mulHeight, ← Height.mulHeight_smul_eq_mulHeight _ hbK,
    hscale, NumberField.mulHeight_eq hz]
  simp_rw [sup_pair, finite_pair a b hb]
  rw [mul_assoc, inv_mul_cancel₀ (show (I.absNorm : ℝ) ≠ 0 by exact_mod_cast norm_ne_zero hI), mul_one]

end OMA.Mo67085

namespace OMA.Mo67085
variable {K : Type} [Field K] [NumberField K]

lemma arch_prod (f : InfinitePlace K → ℝ) :
    (∏ v, f v ^ v.mult) = ∏ σ : K →+* ℂ, f (InfinitePlace.mk σ) := by
  classical
  rw [← show (∏ v : InfinitePlace K, ∏ σ : K →+* ℂ with InfinitePlace.mk σ = v,
      f (InfinitePlace.mk σ)) = (∏ σ : K →+* ℂ, f (InfinitePlace.mk σ)) from by
    simpa using Finset.prod_fiberwise_eq_prod_filter Finset.univ Finset.univ
      InfinitePlace.mk (f ∘ InfinitePlace.mk)]
  apply Finset.prod_congr rfl
  intro v _
  rw [← InfinitePlace.card_filter_mk_eq]
  rw [← Finset.prod_const]
  exact Finset.prod_congr rfl fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]

variable {F : Type} [Field F] [NumberField F] [Algebra F K]

lemma arch_prod_map (f : (F →+* ℂ) → ℝ) :
    (∏ τ : K →+* ℂ, f (τ.comp (algebraMap F K))) =
      (∏ σ : F →+* ℂ, f σ) ^ Module.finrank F K := by
  classical
  have : FiniteDimensional F K := FiniteDimensional.right ℚ F K
  rw [← Finset.prod_pow]
  let r : (K →+* ℂ) → (F →+* ℂ) := fun τ => τ.comp (algebraMap F K)
  change (∏ τ, f (r τ)) = _
  rw [← show (∏ σ, ∏ τ with r τ = σ, f (r τ)) = (∏ τ, f (r τ)) from by
    simpa using Finset.prod_fiberwise_eq_prod_filter Finset.univ Finset.univ r (f ∘ r)]
  apply Finset.prod_congr rfl
  intro σ _
  let : Algebra F ℂ := σ.toAlgebra
  let T := Finset.univ.filter (fun τ => r τ = σ)
  let e : (↥T) ≃ (K →ₐ[F] ℂ) :=
    { toFun := fun τ => ⟨τ.1, fun x => DFunLike.congr_fun (Finset.mem_filter.mp τ.2).2 x⟩
      invFun := fun τ => ⟨τ.toRingHom, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, RingHom.ext fun x => τ.commutes x⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => by ext x; rfl }
  have hc : T.card = Module.finrank F K := by
    rw [← Fintype.card_coe, Fintype.card_congr e, AlgHom.card]
  rw [← hc, ← Finset.prod_const]
  exact Finset.prod_congr rfl fun τ hτ => by rw [(Finset.mem_filter.mp hτ).2]

lemma ideal_pair_map (a b : 𝓞 F) :
    Ideal.map (algebraMap (𝓞 F) (𝓞 K)) (generatedIdeal a b) =
      generatedIdeal (algebraMap (𝓞 F) (𝓞 K) a) (algebraMap (𝓞 F) (𝓞 K) b) := by
  rw [generatedIdeal, Ideal.map_span]
  simp [generatedIdeal, Set.image_insert_eq]

lemma absNorm_map (I : Ideal (𝓞 F)) :
    Ideal.absNorm (Ideal.map (algebraMap (𝓞 F) (𝓞 K)) I) =
      Ideal.absNorm I ^ Module.finrank F K := by
  rw [← Ideal.absNorm_relNorm (𝓞 F) (𝓞 K), Ideal.relNorm_algebraMap, map_pow]
  congr 1
  exact (IsFractionRing.finrank_eq (𝓞 F) F (𝓞 K) K).symm

lemma relative_map
    (pair : ∀ {L : Type} [Field L] [NumberField L] (a b : 𝓞 L), b ≠ 0 →
      Height.mulHeight₁ ((a : L) / (b : L)) * Ideal.absNorm (generatedIdeal a b) =
        ∏ σ : L →+* ℂ, max ‖σ (a : L)‖ ‖σ (b : L)‖)
    (x : F) :
    Height.mulHeight₁ (algebraMap F K x) = Height.mulHeight₁ x ^ Module.finrank F K := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (𝓞 F) x
  have hb' : b ≠ 0 := nonZeroDivisors.ne_zero hb
  let A := algebraMap (𝓞 F) (𝓞 K) a
  let B := algebraMap (𝓞 F) (𝓞 K) b
  have hB : B ≠ 0 := by
    simpa [B] using (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 K)).ne hb'
  have hN : Ideal.absNorm (generatedIdeal A B) ≠ 0 := by
    intro h
    have he := Ideal.absNorm_eq_zero_iff.mp h
    have hm : B ∈ generatedIdeal A B := Ideal.subset_span (by simp)
    exact hB (by simpa [he] using hm)
  have hPairK := pair A B hB
  have hPairF := pair a b hb'
  have coe_map (c : 𝓞 F) :
      ((algebraMap (𝓞 F) (𝓞 K) c : 𝓞 K) : K) = algebraMap F K (c : F) := rfl
  rw [map_div₀]
  apply mul_right_cancel₀ (show (Ideal.absNorm (generatedIdeal A B) : ℝ) ≠ 0 by exact_mod_cast hN)
  change Height.mulHeight₁ (algebraMap F K (a : F) / algebraMap F K (b : F)) * _ = _
  rw [← coe_map a, ← coe_map b]
  change Height.mulHeight₁ ((A : K) / (B : K)) * _ = _
  rw [hPairK, ← ideal_pair_map a b, absNorm_map, Nat.cast_pow, ← mul_pow]
  change _ = (Height.mulHeight₁ ((a : F) / (b : F)) * _) ^ _
  rw [hPairF]
  simp only [A, B, coe_map]
  exact arch_prod_map (fun σ => max ‖σ (a : F)‖ ‖σ (b : F)‖)

end OMA.Mo67085

namespace OMA.Mo67085
variable {K : Type} [Field K] [NumberField K]

lemma mink_boxes :
    ∃ M : NNReal, ∀ (J : Ideal (𝓞 K)), J ≠ ⊥ → ∀ r : InfinitePlace K → NNReal,
      M * (J.absNorm : NNReal) < ∏ v, r v ^ v.mult →
      ∃ t : 𝓞 K, t ∈ J ∧ t ≠ 0 ∧ ∀ v : InfinitePlace K, v (t : K) < r v := by
  classical
  let c : ℝ := (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces K * Real.sqrt |(discr K : ℝ)|
  let C : NNReal := c.toNNReal
  have hc : (C : ℝ) = c := Real.coe_toNNReal _ (by dsimp [c]; positivity)
  refine ⟨2 ^ Module.finrank ℚ K * C, ?_⟩
  intro J hJ r hr
  let I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ :=
    Units.mk0 (J : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) (FractionalIdeal.coeIdeal_ne_zero.mpr hJ)
  let L := mixedEmbedding.idealLattice K I
  let e := mixedEmbedding.fractionalIdealLatticeBasis K I
  let F := ZSpan.fundamentalDomain e
  have hfund : IsAddFundamentalDomain (↥L) F volume := by
    have hf := ZSpan.isAddFundamentalDomain e volume
    change IsAddFundamentalDomain (↥(Submodule.span ℤ (Set.range
      (mixedEmbedding.fractionalIdealLatticeBasis K I)))) F volume at hf
    rw [mixedEmbedding.span_idealLatticeBasis] at hf
    exact hf
  have hfin : volume F ≠ ⊤ := (ZSpan.fundamentalDomain_isBounded e).measure_lt_top.ne
  have hvol : volume F = (↑((J.absNorm : NNReal) * C) : ENNReal) := by
    rw [← ENNReal.ofReal_toReal hfin, ← measureReal_def,
      ← ZLattice.covolume_eq_measure_fundamentalDomain L volume hfund,
      mixedEmbedding.covolume_idealLattice, ← ENNReal.ofReal_coe_nnreal]
    congr 1
    change (↑(FractionalIdeal.absNorm (J : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)) : ℝ) *
      _ * _ = _
    rw [FractionalIdeal.coeIdeal_absNorm, NNReal.coe_mul, hc]
    push_cast
    dsimp [c]
    ring
  have hineq : volume F * 2 ^ Module.finrank ℝ (mixedEmbedding.mixedSpace K) <
      volume (mixedEmbedding.convexBodyLT K r) := by
    rw [hvol, mixedEmbedding.finrank, mixedEmbedding.convexBodyLT_volume]
    have hlt : ((J.absNorm : NNReal) * C) * 2 ^ Module.finrank ℚ K <
        mixedEmbedding.convexBodyLTFactor K * ∏ v, r v ^ v.mult := by
      calc
        ((J.absNorm : NNReal) * C) * 2 ^ Module.finrank ℚ K =
            (2 ^ Module.finrank ℚ K * C) * J.absNorm := by ring
        _ < ∏ v, r v ^ v.mult := hr
        _ ≤ _ := le_mul_of_one_le_left (by positivity) (mixedEmbedding.one_le_convexBodyLTFactor K)
    exact_mod_cast hlt
  have : Countable ↥L.toAddSubgroup := by
    let bK := Module.finBasis ℚ K
    have : Countable K := bK.equivFun.injective.countable
    change (L : Set (mixedEmbedding.mixedSpace K)).Countable
    apply (Set.countable_range (mixedEmbedding K)).mono
    intro z hz
    obtain ⟨y, _, he⟩ := (mixedEmbedding.mem_idealLattice K I).mp hz
    exact ⟨y, he⟩
  obtain ⟨z, hz, hzmem⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure (L := L.toAddSubgroup) hfund
      (mixedEmbedding.convexBodyLT_neg_mem K r) (mixedEmbedding.convexBodyLT_convex K r) hineq
  obtain ⟨y, hy, hyz⟩ := (mixedEmbedding.mem_idealLattice K I).mp z.property
  change y ∈ (J : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) at hy
  obtain ⟨t, ht, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hy
  refine ⟨t, ht, ?_, (mixedEmbedding.convexBodyLT_mem K r).mp (hyz.symm ▸ hzmem)⟩
  intro h
  apply hz
  apply Subtype.ext
  simpa [h] using hyz.symm

end OMA.Mo67085

namespace OMA.Mo67085
variable {K : Type} [Field K] [NumberField K]

lemma cover (M : NNReal)
    (mink : ∀ (J : Ideal (𝓞 K)), J ≠ ⊥ → ∀ r : InfinitePlace K → NNReal,
      M * (J.absNorm : NNReal) < ∏ v, r v ^ v.mult →
      ∃ t : 𝓞 K, t ∈ J ∧ t ≠ 0 ∧ ∀ v : InfinitePlace K, v (t : K) < r v)
    (pair : ∀ (a b : 𝓞 K), b ≠ 0 →
      Height.mulHeight₁ ((a : K) / (b : K)) * Ideal.absNorm (generatedIdeal a b) =
        ∏ v : InfinitePlace K, max (v (a : K)) (v (b : K)) ^ v.mult)
    (C B : ℝ) (hC : 1 ≤ C) (hCM : (M : ℝ) < C ^ Module.finrank ℚ K)
    (hB : 1 ≤ B) (x : K) (hx : Height.mulHeight₁ x ≤ B ^ Module.finrank ℚ K) :
    ∃ a ∈ integerBox K (C * B), ∃ b ∈ integerBox K (C * B),
      b ≠ 0 ∧ x = (a : K) / (b : K) := by
  classical
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (𝓞 K) x
  have hb' : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbK : (b : K) ≠ 0 := by exact_mod_cast hb'
  let I := generatedIdeal a b
  have haI : a ∈ I := Ideal.subset_span (by simp)
  have hbI : b ∈ I := Ideal.subset_span (by simp)
  have hI : I ≠ ⊥ := fun h => hb' (by simpa [h] using hbI)
  have hIN : (I.absNorm : ℝ) ≠ 0 := by exact_mod_cast norm_ne_zero hI
  have hdiv : I ∣ Ideal.span {b} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hbI)
  obtain ⟨J, hJ⟩ := hdiv
  have hJ' : J ≠ ⊥ := by
    intro he
    have : Ideal.span {b} = ⊥ := by simp [hJ, he]
    exact hb' (by simpa using this)
  have hbprod : (Ideal.absNorm (Ideal.span {b}) : ℝ) =
      ∏ v : InfinitePlace K, (v (b : K)) ^ v.mult := by
    simpa [generatedIdeal, Set.insert_comm] using pair 0 b hb'
  let x : K := (a : K) / (b : K)
  let F : InfinitePlace K → ℝ := fun v => max (v x) 1
  have hF (v) : 1 ≤ F v := le_max_right _ _
  have hF0 (v) : 0 < F v := lt_of_lt_of_le zero_lt_one (hF v)
  have he (v : InfinitePlace K) :
      F v * v (b : K) = max (v (a : K)) (v (b : K)) := by
    have hvb : 0 < v (b : K) := InfinitePlace.pos_iff.mpr hbK
    simp only [F, x, map_div₀]
    rw [max_mul_of_nonneg _ _ hvb.le, div_mul_cancel₀ _ hvb.ne', one_mul]
  have harch : (∏ v, F v ^ v.mult) * (J.absNorm : ℝ) = Height.mulHeight₁ x := by
    apply mul_right_cancel₀ hIN
    rw [mul_assoc, ← Nat.cast_mul, ← map_mul, mul_comm J I, ← hJ, hbprod,
      ← Finset.prod_mul_distrib]
    simp_rw [← mul_pow, he]
    exact (pair a b hb').symm
  let r : InfinitePlace K → NNReal := fun v => Real.toNNReal ((C * B) / F v)
  have hCB : 0 < C * B := by positivity
  have hr (v) : (r v : ℝ) = (C * B) / F v :=
    Real.coe_toNNReal _ (div_nonneg hCB.le (hF0 v).le)
  have hprod : (∏ v, (r v : ℝ) ^ v.mult) * (∏ v, F v ^ v.mult) =
      (C * B) ^ Module.finrank ℚ K := by
    rw [← Finset.prod_mul_distrib, ← InfinitePlace.sum_mult_eq]
    simp_rw [← mul_pow, hr]
    simp_rw [div_mul_cancel₀ _ (hF0 _).ne']
    exact Finset.prod_pow_eq_pow_sum _ _ _
  have hlt : (M : ℝ) * J.absNorm < ∏ v, (r v : ℝ) ^ v.mult := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ ∏ v, F v ^ v.mult from by positivity)
    rw [mul_assoc, mul_comm (J.absNorm : ℝ), harch, hprod, mul_pow]
    have hp : 0 < B ^ Module.finrank ℚ K := by positivity
    exact (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (M : ℝ))).trans_lt
      (mul_lt_mul_of_pos_right hCM hp)
  have hlt' : M * (J.absNorm : NNReal) < ∏ v, r v ^ v.mult := by
    exact_mod_cast hlt
  obtain ⟨t, htJ, ht0, htv⟩ := mink J hJ' r hlt'
  have hta : (t * a) ∈ Ideal.span {b} := by
    rw [hJ, mul_comm I J]
    exact Ideal.mul_mem_mul htJ haI
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hta
  have hux : (u : K) = x * (t : K) := by
    have huK : (t : K) * (a : K) = (b : K) * (u : K) := by exact_mod_cast hu
    calc
      (u : K) = ((t : K) * (a : K)) / (b : K) :=
        (eq_div_iff hbK).mpr (by simpa [mul_comm] using huK.symm)
      _ = x * (t : K) := by dsimp [x]; simp only [div_eq_mul_inv]; ring
  have hbbox : t ∈ integerBox K (C * B) := by
    intro σ
    let v := InfinitePlace.mk σ
    change v (t : K) ≤ C * B
    have ht := (htv v).le
    rw [hr] at ht
    exact ht.trans (div_le_self hCB.le (hF v))
  have habox : u ∈ integerBox K (C * B) := by
    intro σ
    let v := InfinitePlace.mk σ
    change v (u : K) ≤ C * B
    rw [hux, map_mul]
    have ht := (htv v).le
    rw [hr] at ht
    calc
      v x * v (t : K) ≤ F v * v (t : K) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ F v * ((C * B) / F v) := mul_le_mul_of_nonneg_left ht (hF0 v).le
      _ = C * B := mul_div_cancel₀ _ (hF0 v).ne'
  have htK : (t : K) ≠ 0 := by exact_mod_cast ht0
  exact ⟨u, habox, t, hbbox, ht0, (eq_div_iff htK).mpr hux.symm⟩

end OMA.Mo67085

namespace OMA.Mo67085

variable {K : Type} [Field K] [NumberField K]

lemma box_count (C B : ℝ) (hC : 0 < C) (hB : 1 ≤ B)
    (hsmall : ∀ c : 𝓞 K, (∀ σ : K →+* ℂ, ‖σ (c : K)‖ < 1) → c = 0) :
    (integerBox K (C * B)).Finite ∧
      ((integerBox K (C * B)).ncard : ℝ) ≤
        (2 * C + 1) ^ Module.finrank ℚ K * B ^ Module.finrank ℚ K := by
  let m := ⌊2 * (C * B)⌋₊ + 1
  let I : Ideal (𝓞 K) := Ideal.span {(m : 𝓞 K)}
  have hR : 0 ≤ 2 * (C * B) := by positivity
  have hm : 2 * (C * B) < (m : ℝ) := by
    simpa [m, Nat.cast_add] using Nat.lt_floor_add_one (2 * (C * B))
  have hm' : (m : ℝ) ≤ (2 * C + 1) * B := by
    have := Nat.floor_le hR
    dsimp [m]
    push_cast
    nlinarith
  have hm0 : (m : 𝓞 K) ≠ 0 := by
    exact_mod_cast (show m ≠ 0 by simp [m])
  have hI : I ≠ ⊥ := by simp [I, hm0]
  let f : integerBox K (C * B) → (𝓞 K) ⧸ I := fun a => Ideal.Quotient.mk I a.1
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    have hmem : (a : 𝓞 K) - b ∈ I := Ideal.Quotient.eq.mp hab
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
    have hc0 : c = 0 := hsmall c fun σ => by
      have hh := congrArg (fun y : 𝓞 K => σ (y : K)) hc
      push_cast at hh
      rw [map_sub, map_mul, map_natCast] at hh
      have htri := norm_sub_le (σ (a.1 : K)) (σ (b.1 : K))
      have ha := a.2 σ
      have hb := b.2 σ
      rw [hh, norm_mul, Complex.norm_natCast] at htri
      by_contra! h
      have hh' : (m : ℝ) ≤ (m : ℝ) * ‖σ (c : K)‖ := by
        simpa using mul_le_mul_of_nonneg_left h (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
      linarith
    exact sub_eq_zero.mp (by simpa [hc0] using hc)
  let : Finite ((𝓞 K) ⧸ I) := Nat.finite_of_card_ne_zero ((fun he => hI (Ideal.absNorm_eq_zero_iff.mp he)))
  let : Finite (integerBox K (C * B)) := Finite.of_injective f hf
  refine ⟨Set.toFinite _, ?_⟩
  have hcard := Nat.card_le_card_of_injective f hf
  change (integerBox K (C * B)).ncard ≤ Ideal.absNorm (Ideal.span {(m : 𝓞 K)}) at hcard
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank] at hcard
  have hcard' : ((integerBox K (C * B)).ncard : ℝ) ≤ (m : ℝ) ^ Module.finrank ℚ K := by
    exact_mod_cast hcard
  rw [← mul_pow]
  exact hcard'.trans (pow_le_pow_left₀ (by positivity) hm' _)

end OMA.Mo67085

namespace OMA.Mo67085
variable {K : Type} [Field K] [NumberField K]

lemma embedding_pair (a b : 𝓞 K) (hb : b ≠ 0) :
    Height.mulHeight₁ ((a : K) / (b : K)) * Ideal.absNorm (generatedIdeal a b) =
      ∏ σ : K →+* ℂ, max ‖σ (a : K)‖ ‖σ (b : K)‖ := by
  exact (place_pair a b hb).trans (arch_prod (fun v => max (v (a : K)) (v (b : K))))

lemma abs_height_pow (x : K) :
    absMulHeight₁ x ^ Module.finrank ℚ K = Height.mulHeight₁ x := by
  let F : IntermediateField ℚ K := IntermediateField.adjoin ℚ {x}
  let y : F := IntermediateField.AdjoinSimple.gen ℚ x
  have hF : 0 < (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ F)
  rw [absMulHeight₁, dif_pos (Algebra.IsIntegral.isIntegral (R := ℚ) x)]
  change (Height.mulHeight₁ y ^ (Module.finrank ℚ F : ℝ)⁻¹) ^ Module.finrank ℚ K = _
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Height.mulHeight₁_pos _).le,
    ← Module.finrank_mul_finrank ℚ F K, Nat.cast_mul, ← mul_assoc, inv_mul_cancel₀ hF.ne',
    one_mul, Real.rpow_natCast]
  exact (relative_map @embedding_pair (K := K) y).symm

lemma small_zero (c : 𝓞 K) (hc : ∀ σ : K →+* ℂ, ‖σ (c : K)‖ < 1) : c = 0 := by
  by_contra hn
  have hnK : (c : K) ≠ 0 := RingOfIntegers.coe_eq_zero_iff.not.mpr hn
  have hN : 1 ≤ (Ideal.absNorm (Ideal.span {c}) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (norm_ne_zero (span_ne_bot hn))
  have hprod : (∏ v : InfinitePlace K, v (c : K) ^ v.mult) < 1 := by
    rw [← Finset.prod_const_one (s := (Finset.univ : Finset (InfinitePlace K)))]
    apply Finset.prod_lt_prod_of_nonempty
    · intro v _
      exact pow_pos (InfinitePlace.pos_iff.mpr hnK) _
    · intro v _
      have hv : v (c : K) < 1 := by simpa only [InfinitePlace.norm_embedding_eq] using hc v.embedding
      exact pow_lt_one₀ (InfinitePlace.pos_iff.mpr hnK).le hv (InfinitePlace.mult_pos.ne')
    · exact Finset.univ_nonempty
  have he : (Ideal.absNorm (Ideal.span {c}) : ℝ) = ∏ v : InfinitePlace K, v (c : K) ^ v.mult := by
    simpa [generatedIdeal, Set.insert_comm] using place_pair 0 c hn
  exact (not_lt_of_ge hN) (he.symm ▸ hprod)

end OMA.Mo67085

open OMA.Mo67085

theorem OMA.solution : type_of% @OMA.S_mo_67085.main := by
  intro K _ _
  refine ⟨?_, ?_⟩
  · intro a b hb
    rw [abs_height_pow]
    exact embedding_pair a b hb
  obtain ⟨M, hM⟩ := mink_boxes (K := K)
  let C : ℝ := (M : ℝ) + 1
  have hC : 1 ≤ C := le_add_of_nonneg_left (by positivity : 0 ≤ (M : ℝ))
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hMC : (M : ℝ) < C ^ Module.finrank ℚ K := by
    calc
      (M : ℝ) < C := by dsimp [C]; linarith
      _ = C ^ 1 := (pow_one C).symm
      _ ≤ C ^ Module.finrank ℚ K :=
        pow_le_pow_right₀ hC (Module.finrank_pos : 0 < Module.finrank ℚ K)
  refine ⟨C, (2 * C + 1) ^ Module.finrank ℚ K, hC0, by positivity, ?_⟩
  intro B hB
  obtain ⟨hfin, hcount⟩ := box_count (K := K) C B hC0 hB small_zero
  refine ⟨hfin, hcount, ?_⟩
  intro x hx
  apply cover M hM place_pair C B hC hMC hB x
  rw [← abs_height_pow]
  have hnon : 0 ≤ absMulHeight₁ x := by
    rw [absMulHeight₁, dif_pos (Algebra.IsIntegral.isIntegral (R := ℚ) x)]
    exact Real.rpow_nonneg (Height.mulHeight₁_pos _).le _
  exact pow_le_pow_left₀ hnon hx _
