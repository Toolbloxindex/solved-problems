import OMAStatements.S_mo_278445

open Polynomial
open scoped Topology

private lemma mo278445_coeff_translate {R : Type} [CommSemiring R]
    (f : R[X]) (a : R) (i : ℕ) :
    (f.comp (X + C a)).coeff i =
      ∑ j ∈ Finset.range (f.natDegree + 1), f.coeff j * (a ^ (j - i) * ↑(j.choose i)) := by
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow]
  simp only [sum_comp, mul_comp, C_comp, pow_comp, X_comp, finsetSum_coeff, coeff_C_mul,
    coeff_X_add_C_pow]

private lemma mo278445_translate_ne {K : Type} [Field K] [CharZero K]
    (f : K[X]) (hf : 0 < f.natDegree) {a : K} (ha : a ≠ 0) :
    f.comp (X + C a) ≠ f := by
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hf)
  change f.natDegree = i + 1 at hi
  intro h
  have hc := congrArg (fun p : K[X] => p.coeff i) h
  change (f.comp (X + C a)).coeff i = f.coeff i at hc
  rw [mo278445_coeff_translate, hi, Finset.sum_range_succ, Finset.sum_range_succ] at hc
  have hs : (∑ j ∈ Finset.range i, f.coeff j * (a ^ (j - i) * ↑(j.choose i))) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hj)]
  rw [hs] at hc
  simp at hc
  have hl : f.coeff (i + 1) ≠ 0 := by
    rw [← hi, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hf)
  have hn : ((i + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact (hc.resolve_left hl).elim ha (by simpa using hn)

private lemma mo278445_continuous_coeff (p : ℂ[X]) (i : ℕ) :
    Continuous (fun z : ℂ => (p.comp (X + C z)).coeff i) := by
  simp only [mo278445_coeff_translate]
  exact continuous_finsetSum _ (fun j _ =>
    continuous_const.mul ((continuous_id.pow (j - i)).mul continuous_const))

private lemma mo278445_root_translate {K L : Type} [Field K] [Field L] [Algebra K L]
    {f : K[X]} {a : K} (hf : f ≠ 0) (hg : f.comp (X + C a) ≠ 0) (r : L) :
    r ∈ f.rootSet L ↔
      r - algebraMap K L a ∈ (f.comp (X + C a)).rootSet L := by
  simp [mem_rootSet, hf, hg, aeval_comp]

private lemma mo278445_splitting_equiv {K : Type} [Field K]
    (f : K[X]) (a : K) (hf : f ≠ 0) (hg : f.comp (X + C a) ≠ 0) :
    let g := f.comp (X + C a)
    ∃ e : f.SplittingField ≃ₐ[K] g.SplittingField,
      ∀ r : f.SplittingField, r ∈ f.rootSet f.SplittingField ↔
        e r - algebraMap K g.SplittingField a ∈ g.rootSet g.SplittingField := by
  dsimp only
  let g := f.comp (X + C a)
  change ∃ e : f.SplittingField ≃ₐ[K] g.SplittingField,
    ∀ r : f.SplittingField, r ∈ f.rootSet f.SplittingField ↔
      e r - algebraMap K g.SplittingField a ∈ g.rootSet g.SplittingField
  let F := f.SplittingField
  have hs : (g.map (algebraMap K F)).Splits := by
    simpa [g, map_comp] using (SplittingField.splits f).comp_X_add_C (algebraMap K F a)
  have htop : Algebra.adjoin K (g.rootSet F) = ⊤ := by
    rw [eq_top_iff, ← IsSplittingField.adjoin_rootSet F f]
    apply Algebra.adjoin_le_iff.mpr
    intro r hr
    have hrs : r - algebraMap K F a ∈ Algebra.adjoin K (g.rootSet F) :=
      Algebra.subset_adjoin ((mo278445_root_translate hf hg r).mp hr)
    simpa using (Algebra.adjoin K (g.rootSet F)).add_mem hrs (Subalgebra.algebraMap_mem _ a)
  have : IsSplittingField K F g := ⟨hs, htop⟩
  let e := IsSplittingField.algEquiv F g
  refine ⟨e, fun r => ?_⟩
  rw [← mo278445_root_translate hf hg (e r)]
  simp only [mem_rootSet, Polynomial.aeval_algHom_apply e r f, map_eq_zero_iff e e.injective]

theorem OMA.solution : type_of% @OMA.S_mo_278445.main := by
  constructor
  · intro K _ _ embedding f hf ε hε
    let p := f.map embedding
    have hsmall (i : ℕ) :
        ∀ᶠ z : ℂ in 𝓝 0, ‖(p.comp (X + C z)).coeff i - p.coeff i‖ < ε := by
      apply ContinuousAt.eventually_lt
        (((mo278445_continuous_coeff p i).sub continuous_const).norm.continuousAt)
        continuousAt_const
      simpa using hε
    have hu : ∀ᶠ z : ℂ in 𝓝 0, ∀ i ∈ Finset.range (f.natDegree + 1),
        ‖(p.comp (X + C z)).coeff i - p.coeff i‖ < ε :=
      (Finset.eventually_all _).mpr (fun i _ => hsmall i)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hu
    obtain ⟨a, ha, had⟩ := exists_rat_btwn hδ
    have ha0 : a ≠ 0 := by
      intro h
      simp [h] at ha
    have hac : (a : K) ≠ 0 := Rat.cast_ne_zero.mpr ha0
    have hdist : dist (a : ℂ) 0 < δ := by
      rwa [dist_zero_right, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ha]
    let g := f.comp (X + C (a : K))
    have hdeg : g.natDegree = f.natDegree := by
      simp [g, natDegree_comp]
    refine ⟨a, ha0, mo278445_translate_ne f hf hac, hdeg, ?_, ?_, ?_⟩
    · rw [leadingCoeff_comp (by simp),
        (monic_X_add_C (a : K)).leadingCoeff, one_pow, mul_one]
    · intro i
      by_cases hi : i ∈ Finset.range (f.natDegree + 1)
      · have hm : g.map embedding = p.comp (X + C (a : ℂ)) := by
          simp [g, p, map_comp]
        simpa only [← hm, p, coeff_map] using hball hdist i hi
      · have hf' : f.natDegree < i := by
          rw [Finset.mem_range] at hi
          omega
        have hg' : g.natDegree < i := hdeg.trans_lt hf'
        change ‖embedding (g.coeff i) - embedding (f.coeff i)‖ < ε
        rwa [coeff_eq_zero_of_natDegree_lt hf', coeff_eq_zero_of_natDegree_lt hg',
          map_zero, sub_zero, norm_zero]
    · exact mo278445_splitting_equiv f (a : K) (ne_zero_of_natDegree_gt hf)
        (ne_zero_of_natDegree_gt (hdeg.symm ▸ hf))
  · intro f g hfg
    have h : ¬ ∀ i, f.coeff i = g.coeff i := fun he => hfg (Polynomial.ext he)
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact ⟨i, Int.one_le_abs (sub_ne_zero.mpr hi)⟩
