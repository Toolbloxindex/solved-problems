import OMAStatements.S_mo_249189

open Filter MeasureTheory ProbabilityTheory OMA.S_mo_249189
open scoped BigOperators ENNReal Topology RealInnerProductSpace

section
variable {H B : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]

private theorem wiener_charFun {n : ℕ} (i : H →L[ℝ] B) (u : Fin n → H)
    (L : B →L[ℝ] ℝ) :
    charFunDual (finiteGaussian i u : Measure B) L =
      Complex.exp (-((∑ j, (L (i (u j))) ^ 2 : ℝ) : ℂ) / 2) := by
  let f : (Fin n → ℝ) → B := fun z => ∑ j, z j • i (u j)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hg : Continuous (fun x : B => Complex.exp ((L x : ℂ) * Complex.I)) := by
    fun_prop
  rw [charFunDual_apply]
  change ∫ x : B, Complex.exp ((L x : ℂ) * Complex.I)
    ∂Measure.map f (Measure.pi (fun _ => gaussianReal 0 1)) = _
  rw [integral_map hf.measurable.aemeasurable hg.measurable.aestronglyMeasurable]
  calc
    _ = ∫ z : Fin n → ℝ, ∏ j, Complex.exp (((z j * L (i (u j)) : ℝ) : ℂ) * Complex.I)
          ∂Measure.pi (fun _ => gaussianReal 0 1) := by
      congr 1
      funext z
      simp only [f, map_sum, map_smul, smul_eq_mul, Complex.ofReal_sum, Finset.sum_mul,
        Complex.exp_sum]
    _ = ∏ j : Fin n, charFun (gaussianReal 0 1) (L (i (u j))) := by
      rw [integral_fintype_prod_eq_prod
        (fun j (x : ℝ) => Complex.exp (((x * L (i (u j)) : ℝ) : ℂ) * Complex.I))]
      simp only [charFun_apply, Real.inner_apply, mul_comm]
    _ = _ := by
      simp only [charFun_gaussianReal, Complex.ofReal_zero, mul_zero, zero_mul,
        NNReal.coe_one, Complex.ofReal_one, one_mul, zero_sub, ← Complex.exp_sum,
        ← Complex.ofReal_pow]
      congr 1
      simp only [neg_div, Finset.sum_neg_distrib, ← Finset.sum_div, Complex.ofReal_sum]
end
section
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]

private theorem wiener_charFun_map (μ : Measure B) (L : B →L[ℝ] ℝ) (t : ℝ) :
    charFun (μ.map L) t = charFunDual μ (t • L) := by
  have hc : Continuous (fun x : ℝ => Complex.exp ((⟪x, t⟫ : ℂ) * Complex.I)) := by
    fun_prop
  rw [charFun_apply, charFunDual_apply,
    integral_map L.continuous.measurable.aemeasurable hc.measurable.aestronglyMeasurable]
  congr 1

private theorem wiener_charFun_add [TopologicalSpace.SeparableSpace B] (μ ν : Measure B) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (L : B →L[ℝ] ℝ) :
    charFunDual ((μ.prod ν).map (fun p : B × B => p.1 + p.2)) L =
      charFunDual μ L * charFunDual ν L := by
  have hadd : Continuous (fun p : B × B => p.1 + p.2) := continuous_fst.add continuous_snd
  have hc : Continuous (fun x : B => Complex.exp ((L x : ℂ) * Complex.I)) := by fun_prop
  simp only [charFunDual_apply]
  rw [integral_map hadd.measurable.aemeasurable hc.measurable.aestronglyMeasurable]
  calc
    _ = ∫ p : B × B, Complex.exp ((L p.1 : ℂ) * Complex.I) *
        Complex.exp ((L p.2 : ℂ) * Complex.I) ∂(μ.prod ν) := by
      congr 1
      funext p
      simp only [map_add, Complex.ofReal_add, add_mul, Complex.exp_add]
    _ = _ := integral_prod_mul (μ := μ) (ν := ν)
      (fun x : B => Complex.exp ((L x : ℂ) * Complex.I))
      (fun y : B => Complex.exp ((L y : ℂ) * Complex.I))

private theorem wiener_charFun_spec (μ : ProbabilityMeasure B)
    (q : (B →L[ℝ] ℝ) → ℝ)
    (hq : ∀ L, 0 ≤ q L) (hscale : ∀ (t : ℝ) L, q (t • L) = t ^ 2 * q L) :
    (∀ L : B →L[ℝ] ℝ, (μ : Measure B).map L = gaussianReal 0 (q L).toNNReal) ↔
      ∀ L : B →L[ℝ] ℝ, charFunDual (μ : Measure B) L = Complex.exp (-(q L : ℂ) / 2) := by
  constructor
  · intro h L
    rw [charFunDual_eq_charFun_map_one, h, charFun_gaussianReal]
    simp [Real.coe_toNNReal _ (hq L), neg_div]
  · intro h L
    apply Measure.ext_of_charFun
    funext t
    rw [wiener_charFun_map, h, hscale, charFun_gaussianReal]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Real.coe_toNNReal _ (hq L),
      Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
    congr 1
    ring

private theorem wiener_charFun_unique [CompleteSpace B] [TopologicalSpace.SeparableSpace B]
    {μ ν : ProbabilityMeasure B}
    (h : ∀ L : B →L[ℝ] ℝ, charFunDual (μ : Measure B) L = charFunDual (ν : Measure B) L) :
    μ = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  exact Measure.ext_of_charFunDual (funext h)

end

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem wiener_basis (S : Submodule ℝ H) [FiniteDimensional ℝ S] :
    ∃ (n : ℕ) (u : Fin n → H), Orthonormal ℝ u ∧ Submodule.span ℝ (Set.range u) = S := by
  let b := stdOrthonormalBasis ℝ S
  refine ⟨_, fun j => (b j : H), ?_, ?_⟩
  · rw [orthonormal_iff_ite]
    intro j k
    exact (orthonormal_iff_ite.mp b.orthonormal) j k
  · change Submodule.span ℝ (Set.range (S.subtype ∘ b)) = S
    rw [Set.range_comp, ← Submodule.map_span]
    change Submodule.map S.subtype (Submodule.span ℝ (Set.range b.toBasis)) = S
    rw [b.toBasis.span_eq, Submodule.map_top, Submodule.range_subtype]

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]

private theorem wiener_exhaustion [TopologicalSpace.SeparableSpace H]
    (i : H →L[ℝ] B) (hi : HasMeasurableNorm i) :
    ∃ dim : ℕ → ℕ, ∃ u : (n : ℕ) → Fin (dim n) → H,
      (∀ n, Orthonormal ℝ (u n)) ∧
      Monotone (fun n => Submodule.span ℝ (Set.range (u n))) ∧
      Dense (⋃ n, (Submodule.span ℝ (Set.range (u n)) : Set H)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∀ (m : ℕ) (v : Fin m → H), Orthonormal ℝ v →
        (∀ j k, ⟪v j, u n k⟫ = 0) →
        (finiteGaussian i v : Measure B) {b | ε < ‖b‖} ≤ ENNReal.ofReal ε) := by
  classical
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq H
  let r : ℕ → ℝ := fun n => (1 / 2) ^ n
  have hr : ∀ n, 0 < r n := fun n => pow_pos (by norm_num) n
  choose dim₀ u₀ hu₀ htail using fun n => hi (r n) (hr n)
  let F : ℕ → Finset H := fun n =>
    Nat.rec ∅ (fun k s => insert (d k) (s ∪ Finset.univ.image (u₀ k))) n
  let S : ℕ → Submodule ℝ H := fun n => Submodule.span ℝ {x | x ∈ F n}
  have hmon : Monotone S := by
    apply monotone_nat_of_le_succ
    intro n
    apply Submodule.span_mono
    intro x hx
    change x ∈ F n at hx
    change x ∈ insert (d n) (F n ∪ Finset.univ.image (u₀ n))
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
  have hdn : ∀ n, d n ∈ S (n + 1) := by
    intro n
    apply Submodule.subset_span
    change d n ∈ insert (d n) (F n ∪ Finset.univ.image (u₀ n))
    simp
  have hu₀n : ∀ n k, u₀ n k ∈ S (n + 1) := by
    intro n k
    apply Submodule.subset_span
    change u₀ n k ∈ insert (d n) (F n ∪ Finset.univ.image (u₀ n))
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have hb (n : ℕ) :
      ∃ (m : ℕ) (v : Fin m → H), Orthonormal ℝ v ∧ Submodule.span ℝ (Set.range v) = S n := by
    let : FiniteDimensional ℝ (S n) := FiniteDimensional.span_of_finite ℝ (F n).finite_toSet
    exact wiener_basis (S n)
  choose dim u hu hspan using hb
  refine ⟨dim, u, hu, ?_, ?_, ?_⟩
  · simpa only [hspan] using hmon
  · simp only [hspan]
    exact hd.mono (by rintro _ ⟨n, rfl⟩; exact Set.mem_iUnion.mpr ⟨n+1, hdn n⟩)
  · intro ε hε
    have hr0 : Tendsto r atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨n, hn⟩ := (hr0.eventually (gt_mem_nhds hε)).exists
    refine ⟨n + 1, fun m v hv horth => ?_⟩
    have horth₀ : ∀ j k, ⟪v j, u₀ n k⟫ = 0 := by
      intro j k
      have hker : S (n + 1) ≤ (innerSL ℝ (v j)).ker := by
        calc
          S (n + 1) = _ := (hspan (n + 1)).symm
          _ ≤ _ := Submodule.span_le.mpr (by rintro _ ⟨l, rfl⟩; exact horth j l)
      exact hker (hu₀n n k)
    exact (measure_mono (fun x hx => lt_trans hn hx)).trans
      ((htail n m v hv horth₀).trans (ENNReal.ofReal_le_ofReal hn.le))
end

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem wiener_projection_coeff (S : Submodule ℝ H) [S.HasOrthogonalProjection]
    {x y : H} (hy : y ∈ S) : ⟪x, y⟫ = ⟪S.starProjection x, y⟫ := by
  have hh := Submodule.starProjection_inner_eq_zero x y hy
  rwa [inner_sub_left, sub_eq_zero] at hh

private theorem wiener_projection_unique (S : Submodule ℝ H) [S.HasOrthogonalProjection]
    {x p : H} (hp : p ∈ S) (horth : x - p ∈ Sᗮ) : S.starProjection x = p := by
  have hdiff : S.starProjection x - p ∈ S := S.sub_mem (S.starProjection_apply_mem x) hp
  have h := (Submodule.mem_orthogonal' S _).mp horth _ hdiff
  rw [inner_sub_left, wiener_projection_coeff S hdiff, ← inner_sub_left,
    real_inner_self_eq_norm_sq] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))

private theorem wiener_variance (S : Submodule ℝ H) [S.HasOrthogonalProjection]
    {n : ℕ} (u : Fin n → H) (hu : Orthonormal ℝ u)
    (hs : Submodule.span ℝ (Set.range u) = S) (x : H) :
    ∑ j, ⟪x, u j⟫ ^ 2 = ‖S.starProjection x‖ ^ 2 := by
  have hmem : ∀ j, u j ∈ S := fun j => hs ▸ Submodule.subset_span (Set.mem_range_self j)
  let p := ∑ j, ⟪x, u j⟫ • u j
  have hp : p ∈ S := S.sum_mem (fun j _ => S.smul_mem _ (hmem j))
  have horth : x - p ∈ Sᗮ := by
    rw [Submodule.mem_orthogonal']
    have hker : S ≤ (innerSL ℝ (x - p)).ker := by
      rw [← hs, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      change ⟪x - p, u j⟫ = 0
      rw [inner_sub_left, sub_eq_zero]
      dsimp [p]
      rw [sum_inner, Finset.sum_eq_single j]
      · simp [real_inner_smul_left, hu.norm_eq_one j]
      · intro k _ hkj
        simp [real_inner_smul_left, orthonormal_iff_ite.mp hu, hkj]
      · simp
    exact fun y hy => hker hy
  have heq := wiener_projection_unique S hp horth
  calc
    ∑ j, ⟪x, u j⟫ ^ 2 = ⟪x, p⟫ := by
      simp only [p, inner_sum, real_inner_smul_right, pow_two]
    _ = ‖S.starProjection x‖ ^ 2 := by
      rw [wiener_projection_coeff S hp, ← heq, real_inner_self_eq_norm_sq]

private theorem wiener_variance_split (S T : Submodule ℝ H) (hST : S ≤ T)
    [FiniteDimensional ℝ S] [FiniteDimensional ℝ T] [FiniteDimensional ℝ ↥(T ⊓ Sᗮ)]
    (x : H) :
    ‖T.starProjection x‖ ^ 2 =
      ‖S.starProjection x‖ ^ 2 + ‖(T ⊓ Sᗮ).starProjection x‖ ^ 2 := by
  let W := T ⊓ Sᗮ
  let d := T.starProjection x - S.starProjection x
  have hS := S.starProjection_apply_mem x
  have hT := T.starProjection_apply_mem x
  have hd : d ∈ W := by
    refine ⟨T.sub_mem hT (hST hS), ?_⟩
    change d ∈ Sᗮ
    rw [Submodule.mem_orthogonal']
    intro y hy
    change ⟪T.starProjection x - S.starProjection x, y⟫ = 0
    rw [inner_sub_left, ← wiener_projection_coeff T (hST hy), ← wiener_projection_coeff S hy,
      sub_self]
  have horth : x - d ∈ Wᗮ := by
    rw [Submodule.mem_orthogonal']
    intro y hy
    change ⟪x - (T.starProjection x - S.starProjection x), y⟫ = 0
    rw [show x - (T.starProjection x - S.starProjection x) =
        x - T.starProjection x + S.starProjection x by abel,
      inner_add_left, inner_sub_left,
      wiener_projection_coeff T (show y ∈ T from hy.1),
      sub_self, zero_add]
    exact (Submodule.mem_orthogonal S y).mp hy.2 _ hS
  have hdEq := wiener_projection_unique W hd horth
  have hsum : T.starProjection x = S.starProjection x + d := by simp [d]
  have hor : ⟪S.starProjection x, d⟫ = 0 := (Submodule.mem_orthogonal S d).mp hd.2 _ hS
  calc
    ‖T.starProjection x‖ ^ 2 = ‖S.starProjection x + d‖ ^ 2 := congrArg (fun z : H => ‖z‖ ^ 2) hsum
    _ = _ := by rw [norm_add_sq_real, hor, ← hdEq]; ring

private theorem wiener_projection_tendsto
    (S : ℕ → Submodule ℝ H) [∀ n, (S n).HasOrthogonalProjection]
    (hmon : Monotone S) (hdense : Dense (⋃ n, (S n : Set H))) (x : H) :
    Tendsto (fun n => (S n).starProjection x) atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨y, hy, hym⟩ := Metric.dense_iff.mp hdense x ε hε
  obtain ⟨N, hN⟩ := Set.mem_iUnion.mp hym
  refine ⟨N, fun n hn => ?_⟩
  have hyn : y ∈ S n := hmon hn hN
  rw [dist_comm, dist_eq_norm, Submodule.starProjection_minimal]
  exact (ciInf_le ⟨0, by rintro _ ⟨z, rfl⟩; positivity⟩ ⟨y, hyn⟩).trans_lt
    (by simpa only [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy)
end

section
variable {B : Type*} [NormedAddCommGroup B] [CompleteSpace B]
  [TopologicalSpace.SeparableSpace B] [MeasurableSpace B] [BorelSpace B]

private theorem wiener_coupling_bound (μ ν : ProbabilityMeasure B) {K C : Set B}
    (hC : IsClosed C) (r : ℝ)
    (hKC : ∀ x ∈ K, ∀ y : B, ‖y‖ ≤ r → x + y ∈ C) :
    ((μ : Measure B).prod (ν : Measure B)).map (fun p : B × B => p.1 + p.2) Cᶜ ≤
      (μ : Measure B) Kᶜ + (ν : Measure B) {b | r < ‖b‖} := by
  have hadd : Measurable (fun p : B × B => p.1 + p.2) :=
    (continuous_fst.add continuous_snd).measurable
  have hnorm : MeasurableSet {b : B | r < ‖b‖} :=
    measurableSet_lt measurable_const continuous_norm.measurable
  rw [Measure.map_apply hadd hC.measurableSet.compl]
  have hsub : (fun p : B × B => p.1 + p.2) ⁻¹' Cᶜ ⊆
      (Kᶜ ×ˢ (Set.univ : Set B)) ∪ ((Set.univ : Set B) ×ˢ {b : B | r < ‖b‖}) := by
    intro p hp
    by_cases h : p.1 ∈ K
    · right
      exact ⟨Set.mem_univ _, lt_of_not_ge (fun hy => hp (hKC _ h _ hy))⟩
    · left
      exact ⟨h, Set.mem_univ _⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, mul_one, one_mul]

private theorem wiener_finite_cover (μ : ℕ → ProbabilityMeasure B) (r : ℝ) (hr : 0 < r)
    (n : ℕ)
    (hc : ∀ m, n ≤ m → ∃ ν : ProbabilityMeasure B,
      (μ m : Measure B) =
        ((μ n : Measure B).prod (ν : Measure B)).map (fun p : B × B => p.1 + p.2) ∧
      (ν : Measure B) {b | r < ‖b‖} ≤ ENNReal.ofReal r) :
    ∃ c : Finset B, ∀ m, (μ m : Measure B)
        (⋃ y : c, Metric.closedBall (y : B) (2 * r))ᶜ ≤ ENNReal.ofReal (2 * r) := by
  classical
  have hex (j : Fin (n + 1)) :
      ∃ K : Set B, IsCompact K ∧ (μ j : Measure B) Kᶜ ≤ ENNReal.ofReal r := by
    obtain ⟨K, hK, h⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_singleton (μ := (μ j : Measure B))) (ENNReal.ofReal r)
      (ENNReal.ofReal_pos.mpr hr)
    exact ⟨K, hK, h _ (Set.mem_singleton _)⟩
  choose K hK hmeasure using hex
  let D := ⋃ j, K j
  have hD : IsCompact D := isCompact_iUnion hK
  obtain ⟨s, hs, hcov⟩ := Metric.totallyBounded_iff.mp hD.totallyBounded r hr
  let c := hs.toFinset
  let C := ⋃ y : c, Metric.closedBall (y : B) (2 * r)
  have hC : IsClosed C := isClosed_iUnion_of_finite (fun _ => Metric.isClosed_closedBall)
  have hDC : ∀ x ∈ D, ∀ y : B, ‖y‖ ≤ r → x + y ∈ C := by
    intro x hx y hy
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (hcov hx)
    obtain ⟨hzs, hzx⟩ := Set.mem_iUnion.mp hz
    have hzc : z ∈ c := hs.mem_toFinset.mpr hzs
    refine Set.mem_iUnion.mpr ⟨⟨z, hzc⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_right_comm]
    have hzx' : ‖x - z‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using hzx
    exact (norm_add_le _ _).trans (by linarith)
  have hDm (m : ℕ) (hm : m ≤ n) : (μ m : Measure B) Dᶜ ≤ ENNReal.ofReal r := by
    let j : Fin (n + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
    exact (measure_mono (Set.compl_subset_compl.mpr (Set.subset_iUnion K j))).trans (hmeasure j)
  refine ⟨c, fun m => ?_⟩
  change (μ m : Measure B) Cᶜ ≤ ENNReal.ofReal (2 * r)
  by_cases hm : m ≤ n
  · have hsub : D ⊆ C := fun x hx => by simpa using hDC x hx 0 (by simpa using hr.le)
    exact (measure_mono (Set.compl_subset_compl.mpr hsub)).trans
      ((hDm m hm).trans (ENNReal.ofReal_le_ofReal (by linarith)))
  · obtain ⟨ν, heq, htail⟩ := hc m (Nat.le_of_lt (Nat.lt_of_not_ge hm))
    rw [heq]
    apply (wiener_coupling_bound (μ n) ν hC r hDC).trans
    rw [show 2 * r = r + r by ring, ENNReal.ofReal_add hr.le hr.le]
    exact add_le_add (hDm n le_rfl) htail

private theorem wiener_tight (μ : ℕ → ProbabilityMeasure B)
    (hc : ∀ r : ℝ, 0 < r → ∃ n : ℕ, ∀ m, n ≤ m → ∃ ν : ProbabilityMeasure B,
      (μ m : Measure B) =
        ((μ n : Measure B).prod (ν : Measure B)).map (fun p : B × B => p.1 + p.2) ∧
      (ν : Measure B) {b | r < ‖b‖} ≤ ENNReal.ofReal r) :
    IsTightMeasureSet (Set.range fun n => (μ n : Measure B)) := by
  classical
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases hε' : ε = ⊤
  · exact ⟨∅, isCompact_empty, by simp [hε']⟩
  let a := ε.toReal / 4
  have ha : 0 < a := div_pos (ENNReal.toReal_pos hε.ne' hε') (by norm_num)
  let r : ℕ → ℝ := fun n => a * (1 / 2) ^ n
  have hr : ∀ n, 0 < r n := fun n => mul_pos ha (pow_pos (by norm_num) n)
  have hr0 : Tendsto r atTop (𝓝 0) := by
    simpa [r] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ))
      (by norm_num : (1/2 : ℝ) < 1)).const_mul a
  have hcover (k : ℕ) :
      ∃ c : Finset B, ∀ m, (μ m : Measure B)
        (⋃ y : c, Metric.closedBall (y : B) (2 * r k))ᶜ ≤ ENNReal.ofReal (2 * r k) := by
    obtain ⟨n, hn⟩ := hc (r k) (hr k)
    exact wiener_finite_cover μ (r k) (hr k) n hn
  choose c hmeasure using hcover
  let C : ℕ → Set B := fun k => ⋃ y : c k, Metric.closedBall (y : B) (2 * r k)
  -- The intersection has finite covers at arbitrarily small radii.
  let D := ⋂ k, C k
  refine ⟨D, ?_, ?_⟩
  · apply isCompact_iff_totallyBounded_isComplete.mpr
    refine ⟨Metric.totallyBounded_iff.mpr ?_, (isClosed_iInter (fun k => ?_)).isComplete⟩
    · intro δ hδ
      obtain ⟨k, hk⟩ := (hr0.eventually (gt_mem_nhds (show 0 < δ / 2 by positivity))).exists
      refine ⟨(c k : Set B), (c k).finite_toSet, ?_⟩
      intro x hx
      obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hx k)
      exact Set.mem_iUnion.mpr ⟨(y : B), Set.mem_iUnion.mpr ⟨y.property,
        (Metric.mem_closedBall.mp hy).trans_lt (by linarith)⟩⟩
    · exact isClosed_iUnion_of_finite fun _ => Metric.isClosed_closedBall
  · rintro _ ⟨m, rfl⟩
    change (μ m : Measure B) (⋂ k, C k)ᶜ ≤ _
    rw [Set.compl_iInter]
    apply (measure_iUnion_le _).trans
    refine (ENNReal.tsum_le_tsum (fun k => hmeasure k m)).trans ?_
    have hsum : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hsum' : Summable (fun k : ℕ => 2 * r k) := by
      simpa only [r, mul_assoc] using hsum.mul_left (2 * a)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (by norm_num) (hr k).le) hsum']
    rw [← ENNReal.ofReal_toReal hε']
    apply ENNReal.ofReal_le_ofReal
    simp only [r, ← mul_assoc, tsum_mul_left, tsum_geometric_of_lt_one
      (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num : (1/2 : ℝ) < 1)]
    dsimp [a]
    ring_nf
    exact le_rfl
end

section
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]

private theorem wiener_continuous_charFun (L : B →L[ℝ] ℝ) :
    Continuous (fun μ : ProbabilityMeasure B => charFunDual (μ : Measure B) L) := by
  let f : BoundedContinuousFunction B ℂ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun x => Complex.exp ((L x : ℂ) * Complex.I), by fun_prop⟩ 2 (by
        intro x y
        change dist (Complex.exp ((L x : ℂ) * Complex.I))
          (Complex.exp ((L y : ℂ) * Complex.I)) ≤ 2
        rw [dist_eq_norm]
        apply (norm_sub_le _ _).trans
        norm_num [Complex.norm_exp_ofReal_mul_I])
  rw [continuous_iff_continuousAt]
  intro μ
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
    (tendsto_id (x := 𝓝 μ)) f

variable [CompleteSpace B] [TopologicalSpace.SeparableSpace B]

private theorem wiener_weak_limit (μ : ℕ → ProbabilityMeasure B)
    (hK : IsCompact (closure (Set.range μ))) (q : (B →L[ℝ] ℝ) → ℝ)
    (hlim : ∀ L : B →L[ℝ] ℝ, Tendsto (fun n => charFunDual (μ n : Measure B) L)
      atTop (𝓝 (Complex.exp (-(q L : ℂ) / 2)))) :
    (∃! ν : ProbabilityMeasure B, ∀ L : B →L[ℝ] ℝ,
      charFunDual (ν : Measure B) L = Complex.exp (-(q L : ℂ) / 2)) ∧
    (∀ ν : ProbabilityMeasure B, (∀ L : B →L[ℝ] ℝ,
      charFunDual (ν : Measure B) L = Complex.exp (-(q L : ℂ) / 2)) →
      Tendsto μ atTop (𝓝 ν)) := by
  let K := closure (Set.range μ)
  let F := Filter.map μ atTop
  have hFK : F ≤ 𝓟 K := Filter.le_principal_iff.mpr (show ∀ᶠ n in atTop, μ n ∈ K from
    Filter.Eventually.of_forall (fun n => subset_closure (Set.mem_range_self n)))
  have model : ∀ ν, ClusterPt ν F → ∀ L : B →L[ℝ] ℝ,
      charFunDual (ν : Measure B) L = Complex.exp (-(q L : ℂ) / 2) := by
    intro ν hν L
    have : (𝓝 ν ⊓ F).NeBot := hν
    have h₁ : Tendsto (fun ρ : ProbabilityMeasure B => charFunDual (ρ : Measure B) L)
        (𝓝 ν ⊓ F) (𝓝 (charFunDual (ν : Measure B) L)) :=
      (wiener_continuous_charFun L).continuousAt.tendsto.mono_left inf_le_left
    exact tendsto_nhds_unique h₁ ((tendsto_map' (hlim L)).mono_left inf_le_right)
  have unique : ∀ ν ρ : ProbabilityMeasure B,
      (∀ L : B →L[ℝ] ℝ, charFunDual (ν : Measure B) L = Complex.exp (-(q L : ℂ) / 2)) →
      (∀ L : B →L[ℝ] ℝ, charFunDual (ρ : Measure B) L = Complex.exp (-(q L : ℂ) / 2)) →
      ν = ρ := by
    intro ν ρ hν hρ
    exact wiener_charFun_unique (fun L => (hν L).trans (hρ L).symm)
  obtain ⟨ν, _, hν⟩ := hK.exists_clusterPt hFK
  refine ⟨⟨ν, model ν hν, fun ρ hρ => unique ρ ν hρ (model ν hν)⟩, ?_⟩
  intro ρ hρ
  exact hK.tendsto_nhds_of_unique_mapClusterPt
    (Filter.Eventually.of_forall (fun n => subset_closure (Set.mem_range_self n)))
    (fun η _ hη => unique η ρ (model η hη) hρ)
end

section
variable {H B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  [TopologicalSpace.SeparableSpace B] [MeasurableSpace B] [BorelSpace B]

private theorem wiener_gaussian_split (i : H →L[ℝ] B)
    (S T : Submodule ℝ H) (hST : S ≤ T)
    [FiniteDimensional ℝ S] [FiniteDimensional ℝ T] [FiniteDimensional ℝ ↥(T ⊓ Sᗮ)]
    {n m k : ℕ} (u : Fin n → H) (v : Fin m → H) (w : Fin k → H)
    (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v) (hw : Orthonormal ℝ w)
    (hS : Submodule.span ℝ (Set.range u) = S)
    (hT : Submodule.span ℝ (Set.range v) = T)
    (hW : Submodule.span ℝ (Set.range w) = T ⊓ Sᗮ) :
    (finiteGaussian i v : Measure B) =
      ((finiteGaussian i u : Measure B).prod (finiteGaussian i w : Measure B)).map
        (fun p : B × B => p.1 + p.2) := by
  apply Measure.ext_of_charFunDual
  funext L
  rw [wiener_charFun_add, wiener_charFun, wiener_charFun, wiener_charFun, ← Complex.exp_add]
  let x := (InnerProductSpace.toDual ℝ H).symm (L.comp i)
  have hx (y : H) : ⟪x, y⟫ = L (i y) := InnerProductSpace.toDual_symm_apply
  simp only [← hx]
  rw [wiener_variance T v hv hT, wiener_variance S u hu hS, wiener_variance _ w hw hW,
    wiener_variance_split S T hST x, Complex.ofReal_add]
  congr 1
  ring

private theorem wiener_gaussian_charFun_tendsto (i : H →L[ℝ] B)
    (dim : ℕ → ℕ) (u : (n : ℕ) → Fin (dim n) → H)
    (hu : ∀ n, Orthonormal ℝ (u n))
    (hmon : Monotone (fun n => Submodule.span ℝ (Set.range (u n))))
    (hdense : Dense (⋃ n, (Submodule.span ℝ (Set.range (u n)) : Set H)))
    (L : B →L[ℝ] ℝ) :
    Tendsto (fun n => charFunDual (finiteGaussian i (u n) : Measure B) L)
      atTop (𝓝 (Complex.exp (-((‖L.comp i‖ ^ 2 : ℝ) : ℂ) / 2))) := by
  let S (n : ℕ) := Submodule.span ℝ (Set.range (u n))
  let (n : ℕ) : FiniteDimensional ℝ (S n) := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  let x := (InnerProductSpace.toDual ℝ H).symm (L.comp i)
  have hx (y : H) : ⟪x, y⟫ = L (i y) := InnerProductSpace.toDual_symm_apply
  have hnorm : ‖x‖ = ‖L.comp i‖ := (InnerProductSpace.toDual ℝ H).symm.norm_map _
  let f (z : H) : ℂ := Complex.exp (-((‖z‖ ^ 2 : ℝ) : ℂ) / 2)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have heq (n : ℕ) : charFunDual (finiteGaussian i (u n) : Measure B) L =
      f ((S n).starProjection x) := by
    rw [wiener_charFun]
    simp only [← hx, wiener_variance (S n) (u n) (hu n) rfl, f]
  simp only [heq]
  simpa only [Function.comp_def, f, hnorm] using
    (hf.continuousAt (x := x)).tendsto.comp (wiener_projection_tendsto S hmon hdense x)

end

theorem OMA.solution : type_of% @OMA.S_mo_249189.main := by
  classical
  intro H B _ _ _ _ _ _ _ _ _ _ i _ _ hi
  obtain ⟨dim, u, hu, hmon, hdense, htail⟩ := wiener_exhaustion i hi
  let S (n : ℕ) := Submodule.span ℝ (Set.range (u n))
  let (n : ℕ) : FiniteDimensional ℝ (S n) := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  let μ (n : ℕ) := finiteGaussian i (u n)
  -- Orthogonal increments couple each tail of the sequence to one finite Gaussian law.
  have htight : IsTightMeasureSet (Set.range fun n => (μ n : Measure B)) := by
    apply wiener_tight
    intro r hr
    obtain ⟨n, hn⟩ := htail r hr
    refine ⟨n, fun m hnm => ?_⟩
    let W := S m ⊓ (S n)ᗮ
    have hWm : W ≤ S m := inf_le_left
    let : FiniteDimensional ℝ W :=
      FiniteDimensional.of_injective (Submodule.inclusion hWm) (Submodule.inclusion_injective hWm)
    obtain ⟨k, w, hw, hwspan⟩ := wiener_basis W
    refine ⟨finiteGaussian i w, ?_, hn k w hw ?_⟩
    · exact wiener_gaussian_split i (S n) (S m) (hmon hnm) (u n) (u m) w
        (hu n) (hu m) hw rfl rfl hwspan
    · intro j l
      have hwj : w j ∈ W := hwspan ▸ Submodule.subset_span (Set.mem_range_self j)
      exact (Submodule.mem_orthogonal' (S n) (w j)).mp hwj.2 _ (Submodule.subset_span (Set.mem_range_self l))
  have hcompact : IsCompact (closure (Set.range μ)) := by
    apply isCompact_closure_of_isTightMeasureSet
    convert htight using 1
    ext x
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨μ n, Set.mem_range_self n, rfl⟩
  let q (L : B →L[ℝ] ℝ) := ‖L.comp i‖ ^ 2
  have hq (L : B →L[ℝ] ℝ) : 0 ≤ q L := sq_nonneg _
  have hscale (t : ℝ) (L : B →L[ℝ] ℝ) : q (t • L) = t ^ 2 * q L := by
    have h : (t • L).comp i = t • (L.comp i) := by ext x; rfl
    simp only [q, h, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hlim := wiener_gaussian_charFun_tendsto i dim u hu hmon hdense
  obtain ⟨⟨ν, hν, huniq⟩, hconv⟩ := wiener_weak_limit μ hcompact q hlim
  refine ⟨dim, u, hu, hmon, hdense, htail, htight, hcompact, ?_, ?_⟩
  · exact ⟨ν, (wiener_charFun_spec ν q hq hscale).mpr hν,
      fun ρ hρ => huniq ρ ((wiener_charFun_spec ρ q hq hscale).mp hρ)⟩
  · exact fun ρ hρ => hconv ρ ((wiener_charFun_spec ρ q hq hscale).mp hρ)
