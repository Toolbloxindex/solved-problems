import OMAStatements.S_mo_434986

open OMA.S_mo_434986 MeasureTheory
open scoped ENNReal InnerProductSpace

private theorem mo434986_inner_integral {d : ℕ} {Ω : Set (Ambient d)}
    (a b : DomainL2 Ω) :
    ⟪a, b⟫_ℝ = ∫ x, a x * b x ∂domainMeasure Ω := by
  rw [L2.inner_def]
  congr 1
  funext x
  simp [mul_comm]

private theorem mo434986_equation {d : ℕ} {Ω : Set (Ambient d)}
    {μ : ℝ} {f : DomainL2 Ω} {u : H1 Ω} :
    IsWeakNeumannSolution μ f u ↔
      ∀ v : H1 Ω, (∑ i, ⟪u.grad i, v.grad i⟫_ℝ) =
        μ * ⟪u.value, v.value⟫_ℝ + ⟪f, v.value⟫_ℝ := by
  have prodIntegrable (a b : DomainL2 Ω) :
      Integrable (fun x => a x * b x) (domainMeasure Ω) :=
    (Lp.memLp a).integrable_mul (Lp.memLp b)
  unfold IsWeakNeumannSolution
  apply forall_congr'
  intro v
  simp only [mo434986_inner_integral]
  rw [integral_finsetSum _ (fun i _ => prodIntegrable (u.grad i) (v.grad i))]
  simp only [add_mul, mul_assoc]
  rw [integral_add ((prodIntegrable u.value v.value).const_mul μ)
    (prodIntegrable f v.value), integral_const_mul]

open Filter Set
open scoped ENNReal InnerProductSpace NNReal Topology

private theorem mo434986_fredholm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (K : E →L[ℝ] E)
    (hK : IsCompactOperator K) (A : E →L[ℝ] E)
    (hA : ∀ x, A x = x - K x)
    (hs : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ)
    (b : E) (hb : ∀ y, A y = 0 → ⟪b, y⟫_ℝ = 0) :
    ∃ x, A x = b := by
  let N := LinearMap.ker A.toLinearMap
  have hN : IsClosed (N : Set E) := A.isClosed_ker
  letI : CompleteSpace N := @IsClosed.completeSpace_coe E _ _ (N : Set E) hN
  have hbound : ∃ c : ℝ, 0 < c ∧ ∀ x : Nᗮ, c * ‖(x : E)‖ ≤ ‖A x‖ := by
    by_contra! h
    have hex (n : ℕ) : ∃ x : Nᗮ, ‖(x : E)‖ = 1 ∧ ‖A x‖ ≤ 1 / ((n : ℝ) + 1) := by
      obtain ⟨v, hv⟩ := h (1 / ((n : ℝ) + 1)) (by positivity)
      have hn : 0 < ‖(v : E)‖ := by
        by_contra! hn
        have hzero : (v : E) = 0 := norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))
        simp [hzero] at hv
      refine ⟨‖(v : E)‖⁻¹ • v, ?_, ?_⟩
      · change ‖‖(v : E)‖⁻¹ • (v : E)‖ = 1
        rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hn.ne']
      · change ‖A (‖(v : E)‖⁻¹ • (v : E))‖ ≤ _
        rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity), ← div_eq_inv_mul]
        exact (div_le_iff₀ hn).2 hv.le
    choose x hx hxA using hex
    have hball (n : ℕ) : (x n : E) ∈ Metric.closedBall 0 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right, hx n]
    have hseq (n : ℕ) : K (x n) ∈ closure (K '' Metric.closedBall 0 1) :=
      subset_closure ⟨x n, hball n, rfl⟩
    obtain ⟨y, hy, φ, hφ, hlim⟩ :=
      (IsCompactOperator.isCompact_closure_image_closedBall (f := K.toLinearMap) hK 1).tendsto_subseq hseq
    have hnull : Tendsto (fun n => A (x n)) atTop (𝓝 0) :=
      squeeze_zero_norm hxA tendsto_one_div_add_atTop_nhds_zero_nat
    have hlimA : Tendsto (fun n => A (x (φ n))) atTop (𝓝 0) :=
      hnull.comp hφ.tendsto_atTop
    have hlimx : Tendsto (fun n => (x (φ n) : E)) atTop (𝓝 y) := by
      have hh := hlim.add hlimA
      simp only [Function.comp_apply, add_zero] at hh
      convert hh using 1
      funext n
      rw [hA]
      abel
    have hyA : A y = 0 :=
      tendsto_nhds_unique (A.continuous.continuousAt.tendsto.comp hlimx) hlimA
    have hyN : y ∈ Nᗮ := (Submodule.isClosed_orthogonal N).mem_of_tendsto hlimx
      (Filter.Eventually.of_forall fun n => (x (φ n)).property)
    have hyn : ‖y‖ = 1 := by
      apply tendsto_nhds_unique hlimx.norm
      simpa only [hx] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
    have hyy := (Submodule.mem_orthogonal _ _).mp hyN y hyA
    rw [inner_self_eq_zero.mp hyy, norm_zero] at hyn
    norm_num at hyn
  obtain ⟨c, hc, hbound⟩ := hbound
  let B : Nᗮ →L[ℝ] E := A.comp Nᗮ.subtypeL
  have hB : AntilipschitzWith ⟨c⁻¹, by positivity⟩ B := by
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    change ‖((x - y : Nᗮ) : E)‖ ≤ c⁻¹ * ‖A (x - y : Nᗮ)‖
    rw [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
    exact hbound (x - y)
  have hrange : Set.range B = Set.range A := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      exact ⟨x, rfl⟩
    · rintro _ ⟨x, rfl⟩
      obtain ⟨z, hz, w, hw, hzw⟩ := Submodule.exists_add_mem_mem_orthogonal (K := N) x
      refine ⟨⟨w, hw⟩, ?_⟩
      change A w = A x
      have hz0 : A z = 0 := hz
      rw [hzw, map_add, hz0, zero_add]
  have hclosed : IsClosed (LinearMap.range A.toLinearMap : Set E) := by
    change IsClosed (Set.range A)
    rw [← hrange]
    exact hB.isClosed_range B.uniformContinuous
  have horth : (LinearMap.range A.toLinearMap)ᗮ = N := by
    ext y
    rw [Submodule.mem_orthogonal]
    constructor
    · intro hy
      change A y = 0
      have hh := hy (A (A y)) ⟨A y, rfl⟩
      rw [hs] at hh
      exact inner_self_eq_zero.mp hh
    · intro hy z hz
      obtain ⟨x, rfl⟩ := hz
      have hAy : A y = 0 := hy
      change ⟪A x, y⟫_ℝ = 0
      rw [hs, hAy, inner_zero_right]
  have hb' : b ∈ Nᗮ := (Submodule.mem_orthogonal _ _).mpr fun y hy => by
    rw [real_inner_comm]
    exact hb y hy
  rw [← horth, Submodule.orthogonal_orthogonal_eq_closure] at hb'
  have hc' : (LinearMap.range A.toLinearMap).topologicalClosure =
      LinearMap.range A.toLinearMap := by
    ext x
    change x ∈ closure (LinearMap.range A.toLinearMap : Set E) ↔ _
    rw [hclosed.closure_eq]
    rfl
  rw [hc'] at hb'
  exact hb'

open scoped ContDiff

private noncomputable abbrev mo434986_AmbientGraph {d : ℕ} (Ω : Set (Ambient d)) :=
  PiLp 2 (fun _ : Option (Fin (d + 1)) => DomainL2 Ω)

private structure mo434986_Test {d : ℕ} (Ω : Set (Ambient d)) where
  fun' : Ambient d → ℝ
  smooth : ContDiff ℝ ∞ fun'
  compact : HasCompactSupport fun'
  support_subset : tsupport fun' ⊆ Ω

private theorem mo434986_test_memLp {d : ℕ} {Ω : Set (Ambient d)}
    (φ : mo434986_Test Ω) : MemLp φ.fun' 2 (domainMeasure Ω) := by
  letI : IsFiniteMeasureOnCompacts (domainMeasure Ω) := by
    unfold domainMeasure
    infer_instance
  exact φ.smooth.continuous.memLp_of_hasCompactSupport φ.compact

private theorem mo434986_test_deriv_memLp {d : ℕ} {Ω : Set (Ambient d)}
    (φ : mo434986_Test Ω) (i : Fin (d + 1)) :
    MemLp (fun x => fderiv ℝ φ.fun' x (EuclideanSpace.single i 1)) 2 (domainMeasure Ω) := by
  letI : IsFiniteMeasureOnCompacts (domainMeasure Ω) := by
    unfold domainMeasure
    infer_instance
  have hcont : Continuous (fun x => fderiv ℝ φ.fun' x (EuclideanSpace.single i 1)) :=
    (φ.smooth.continuous_fderiv (by decide)).clm_apply continuous_const
  have hc : HasCompactSupport (fun x => fderiv ℝ φ.fun' x (EuclideanSpace.single i 1)) := by
    change HasCompactSupport ((fun L : Ambient d →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) ∘
      fderiv ℝ φ.fun')
    exact (φ.compact.fderiv ℝ).comp_left
      (show (0 : Ambient d →L[ℝ] ℝ) (EuclideanSpace.single i 1) = 0 from rfl)
  exact hcont.memLp_of_hasCompactSupport hc

private theorem mo434986_test_integral {d : ℕ} {Ω : Set (Ambient d)}
    (a : DomainL2 Ω) {g : Ambient d → ℝ} (hg : MemLp g 2 (domainMeasure Ω)) :
    ⟪a, hg.toLp g⟫_ℝ = ∫ x, a x * g x ∂domainMeasure Ω := by
  rw [mo434986_inner_integral]
  apply integral_congr_ae
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [hx]

private noncomputable def mo434986_coord {d : ℕ} {Ω : Set (Ambient d)}
    (j : Option (Fin (d + 1))) : mo434986_AmbientGraph Ω →L[ℝ] DomainL2 Ω :=
  PiLp.proj 2 _ j

private noncomputable def mo434986_constraint {d : ℕ} {Ω : Set (Ambient d)}
    (i : Fin (d + 1)) (φ : mo434986_Test Ω) :
    mo434986_AmbientGraph Ω →L[ℝ] ℝ :=
  (innerSL ℝ ((mo434986_test_deriv_memLp φ i).toLp _)).comp (mo434986_coord none) +
  (innerSL ℝ ((mo434986_test_memLp φ).toLp _)).comp (mo434986_coord (some i))

private noncomputable def mo434986_graph {d : ℕ} (Ω : Set (Ambient d)) :
    Submodule ℝ (mo434986_AmbientGraph Ω) :=
  ⨅ (i : Fin (d + 1)) (φ : mo434986_Test Ω),
    LinearMap.ker (mo434986_constraint i φ).toLinearMap

private theorem mo434986_graph_closed {d : ℕ} (Ω : Set (Ambient d)) :
    IsClosed (mo434986_graph Ω : Set (mo434986_AmbientGraph Ω)) := by
  simp only [mo434986_graph, Submodule.coe_iInf]
  exact isClosed_iInter fun i => isClosed_iInter fun φ =>
    (mo434986_constraint i φ).isClosed_ker

private theorem mo434986_mem_graph {d : ℕ} {Ω : Set (Ambient d)}
    (z : mo434986_AmbientGraph Ω) : z ∈ mo434986_graph Ω ↔
    ∀ (i : Fin (d + 1)) (φ : mo434986_Test Ω),
      (∫ x, z.ofLp none x * fderiv ℝ φ.fun' x (EuclideanSpace.single i 1) ∂domainMeasure Ω) =
        -(∫ x, z.ofLp (some i) x * φ.fun' x ∂domainMeasure Ω) := by
  simp only [mo434986_graph, Submodule.mem_iInf, LinearMap.mem_ker]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro φ
  change ⟪(mo434986_test_deriv_memLp φ i).toLp _, z.ofLp none⟫_ℝ +
    ⟪(mo434986_test_memLp φ).toLp _, z.ofLp (some i)⟫_ℝ = 0 ↔ _
  rw [← real_inner_comm _ (z.ofLp none), ← real_inner_comm _ (z.ofLp (some i)),
    mo434986_test_integral, mo434986_test_integral, add_eq_zero_iff_eq_neg]

private noncomputable def mo434986_encode {d : ℕ} {Ω : Set (Ambient d)}
    (u : H1 Ω) : mo434986_graph Ω :=
  ⟨WithLp.toLp 2 (fun j => j.elim u.value u.grad), by
    apply (mo434986_mem_graph _).mpr
    intro i φ
    exact u.weakDerivative i φ.fun' φ.smooth φ.compact φ.support_subset⟩

private noncomputable def mo434986_decode {d : ℕ} {Ω : Set (Ambient d)}
    (z : mo434986_graph Ω) : H1 Ω where
  value := z.val.ofLp none
  grad i := z.val.ofLp (some i)
  weakDerivative i φ hs hc hsub :=
    (mo434986_mem_graph _).mp z.property i ⟨φ, hs, hc, hsub⟩

private theorem mo434986_decode_encode {d : ℕ} {Ω : Set (Ambient d)} (u : H1 Ω) :
    mo434986_decode (mo434986_encode u) = u := by
  cases u
  rfl

private noncomputable def mo434986_inclusion {d : ℕ} (Ω : Set (Ambient d)) :
    mo434986_graph Ω →L[ℝ] DomainL2 Ω :=
  (mo434986_coord none).comp (mo434986_graph Ω).subtypeL

private theorem mo434986_graph_inner {d : ℕ} {Ω : Set (Ambient d)}
    (x y : mo434986_graph Ω) :
    ⟪x, y⟫_ℝ = ⟪mo434986_inclusion Ω x, mo434986_inclusion Ω y⟫_ℝ +
      ∑ i, ⟪(mo434986_decode x).grad i, (mo434986_decode y).grad i⟫_ℝ := by
  change ⟪x.val, y.val⟫_ℝ = _
  rw [PiLp.inner_apply, Fintype.sum_option]
  rfl

private theorem mo434986_sufficient_of_compact {d : ℕ} {Ω : Set (Ambient d)}
    {μ : ℝ} {f : DomainL2 Ω}
    (hJ : IsCompactOperator (mo434986_inclusion Ω : mo434986_graph Ω → DomainL2 Ω))
    (hf : ∀ v : H1 Ω, IsNeumannEigenfunction μ v → ⟪f, v.value⟫_ℝ = 0) :
    ∃ u : H1 Ω, IsWeakNeumannSolution μ f u := by
  letI : CompleteSpace (mo434986_graph Ω) :=
    @IsClosed.completeSpace_coe (mo434986_AmbientGraph Ω) _ _ _ (mo434986_graph_closed Ω)
  let J := mo434986_inclusion Ω
  let K := ((μ + 1) • J.adjoint).comp J
  let A := ContinuousLinearMap.id ℝ (mo434986_graph Ω) - K
  let b := J.adjoint f
  have hK : IsCompactOperator (K : mo434986_graph Ω → mo434986_graph Ω) :=
    hJ.clm_comp ((μ + 1) • J.adjoint)
  have hKform (x y : mo434986_graph Ω) :
      ⟪K x, y⟫_ℝ = (μ + 1) * ⟪J x, J y⟫_ℝ := by
    change ⟪(μ + 1) • J.adjoint (J x), y⟫_ℝ = _
    calc
      _ = (μ + 1) * ⟪J.adjoint (J x), y⟫_ℝ :=
        real_inner_smul_left (J.adjoint (J x)) y (μ + 1)
      _ = _ := congrArg ((μ + 1) * ·) (J.adjoint_inner_left y (J x))
  have hAform (x y : mo434986_graph Ω) :
      ⟪A x, y⟫_ℝ =
        (∑ i, ⟪(mo434986_decode x).grad i, (mo434986_decode y).grad i⟫_ℝ) -
          μ * ⟪J x, J y⟫_ℝ := by
    change ⟪x - K x, y⟫_ℝ = _
    rw [inner_sub_left, hKform, mo434986_graph_inner]
    change ⟪J x, J y⟫_ℝ + _ - _ = _
    ring
  have hsym (x y : mo434986_graph Ω) : ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ := by
    rw [real_inner_comm (A y) x, hAform, hAform, real_inner_comm (J x) (J y)]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact real_inner_comm _ _
  have hvalue (x : mo434986_graph Ω) : J x = (mo434986_decode x).value := rfl
  have hforward (x : mo434986_graph Ω) (g : DomainL2 Ω)
      (hx : ∀ y : mo434986_graph Ω, ⟪A x, y⟫_ℝ = ⟪g, J y⟫_ℝ) :
      IsWeakNeumannSolution μ g (mo434986_decode x) := by
    apply mo434986_equation.mpr
    intro v
    have hv := hx (mo434986_encode v)
    rw [hAform, hvalue, hvalue, mo434986_decode_encode] at hv
    linarith
  have hb (y : mo434986_graph Ω) (hy : A y = 0) : ⟪b, y⟫_ℝ = 0 := by
    change ⟪J.adjoint f, y⟫_ℝ = 0
    rw [J.adjoint_inner_left, hvalue]
    by_cases h0 : (mo434986_decode y).value = 0
    · rw [h0, inner_zero_right]
    · apply hf _ ⟨h0, hforward y 0 ?_⟩
      intro z
      rw [hy, inner_zero_left, inner_zero_left]
  obtain ⟨x, hx⟩ := mo434986_fredholm K hK A (fun _ => rfl) hsym b hb
  refine ⟨mo434986_decode x, hforward x f ?_⟩
  intro y
  rw [hx]
  exact J.adjoint_inner_left y f

private noncomputable def mo434986_horizontal (d : ℕ) :
    Ambient d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun z => WithLp.toLp 2 (fun i => z (Fin.castSucc i))
       map_add' := by intros; rfl
       map_smul' := by intros; rfl } : Ambient d →ₗ[ℝ] EuclideanSpace ℝ (Fin d))

private theorem mo434986_horizontal_norm {d : ℕ} (z : Ambient d) :
    ‖mo434986_horizontal d z‖ ≤ ‖z‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  rw [Fin.sum_univ_castSucc (fun i => ‖z.ofLp i‖ ^ 2)]
  change (∑ i : Fin d, ‖z.ofLp (Fin.castSucc i)‖ ^ 2) ≤ _
  exact le_add_of_nonneg_right (sq_nonneg _)

private theorem mo434986_inward_at {d : ℕ} {Ω : Set (Ambient d)}
    (hΩ : IsBoundedLipschitzDomain Ω) {x : Ambient d} (hx : x ∈ closure Ω) :
    ∃ (r c : ℝ) (v : Ambient d), 0 < r ∧ 0 < c ∧
      ∀ t : ℝ, 0 < t → t < r → ∀ y ∈ Ω ∩ Metric.ball x r,
        Metric.ball (y + t • v) (c * t) ⊆ Ω := by
  by_cases hxΩ : x ∈ Ω
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ.1 x hxΩ
    refine ⟨r / 3, 1, 0, by linarith, by norm_num, ?_⟩
    intro t ht htr y hy w hw
    apply hball
    have hw' : dist w y < t := by simpa [Metric.mem_ball] using hw
    have hy' : dist y x < r / 3 := hy.2
    exact (dist_triangle w y x).trans_lt (by linarith)
  have hfront : x ∈ frontier Ω :=
    ⟨hx, fun h => hxΩ (interior_subset h)⟩
  obtain ⟨q, r, K, g, hr, hg, hchart⟩ := hΩ.2.2.2 x hfront
  let e : Ambient d := EuclideanSpace.single (Fin.last d) 1
  let v : Ambient d := q.symm e
  let P := mo434986_horizontal d
  let c : ℝ := 1 / (2 * ((K : ℝ) + 1))
  have hK : 0 ≤ (K : ℝ) := K.coe_nonneg
  have hc : 0 < c := by dsimp [c]; positivity
  have hc1 : c ≤ 1 := by
    dsimp [c]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hct (t : ℝ) : ((K : ℝ) + 1) * (c * t) = t / 2 := by
    dsimp [c]
    have hne : (K : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have hv : ‖v‖ = 1 := by
    simp [v, e]
  have hPe : P e = 0 := by
    change WithLp.toLp 2 (fun i : Fin d => e (Fin.castSucc i)) = 0
    ext i
    simp [e, Fin.castSucc_ne_last]
  refine ⟨r / 4, c, v, by linarith, hc, ?_⟩
  intro t ht htr y hy w hw
  have hyx : dist y x < r / 4 := hy.2
  have hwy : dist w (y + t • v) < c * t := hw
  have hty : dist (y + t • v) y = t := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le, hv, mul_one]
  have hct' : c * t ≤ t := by simpa using mul_le_mul_of_nonneg_right hc1 ht.le
  have hwr : w ∈ Metric.ball x r := by
    change dist w x < r
    have h₁ := dist_triangle w (y + t • v) x
    have h₂ := dist_triangle (y + t • v) y x
    linarith
  have hyr : y ∈ Metric.ball x r := by
    change dist y x < r
    linarith
  let z := q (y - x)
  let δ := q (w - (y + t • v))
  have hδ : ‖δ‖ < c * t := by
    change ‖q (w - (y + t • v))‖ < c * t
    rw [q.norm_map, ← dist_eq_norm]
    exact hwy
  have hq : q (w - x) = z + t • e + δ := by
    calc
      _ = q ((y - x) + t • v + (w - (y + t • v))) := by
        congr 1
        abel
      _ = _ := by simp [z, δ, v]
  have hpw : P (q (w - x)) - P z = P δ := by
    rw [hq, map_add, map_add, map_smul, hPe, smul_zero, add_zero, add_sub_cancel_left]
  have hpz_ball : P z ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, dist_zero_right]
    refine (mo434986_horizontal_norm z).trans_lt ?_
    change ‖q (y - x)‖ < r
    rw [q.norm_map, ← dist_eq_norm]
    exact hyr
  have hpw_ball : P (q (w - x)) ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, dist_zero_right]
    refine (mo434986_horizontal_norm _).trans_lt ?_
    rw [q.norm_map, ← dist_eq_norm]
    exact hwr
  have hgy := (hchart y hyr).mp hy.1
  change g (P z) < z (Fin.last d) at hgy
  have hL : g (P (q (w - x))) - g (P z) ≤ (K : ℝ) * ‖δ‖ := by
    have h := hg.dist_le_mul _ hpw_ball _ hpz_ball
    rw [Real.dist_eq, dist_eq_norm, hpw] at h
    exact (le_abs_self _).trans (h.trans
      (mul_le_mul_of_nonneg_left (mo434986_horizontal_norm δ) hK))
  have hδlast : -‖δ‖ ≤ δ (Fin.last d) := by
    have h := PiLp.norm_apply_le δ (Fin.last d)
    rw [Real.norm_eq_abs] at h
    exact (abs_le.mp h).1
  have hshift : (K : ℝ) * ‖δ‖ + ‖δ‖ < t := by
    have h := mul_lt_mul_of_pos_left hδ (show 0 < (K : ℝ) + 1 by positivity)
    rw [hct] at h
    nlinarith
  apply (hchart w hwr).mpr
  change g (P (q (w - x))) < q (w - x) (Fin.last d)
  have hlast : q (w - x) (Fin.last d) = z (Fin.last d) + t + δ (Fin.last d) := by
    rw [hq]
    change z (Fin.last d) + t * e (Fin.last d) + δ (Fin.last d) = _
    simp [e]
  linarith

private theorem mo434986_inward_cover {d : ℕ} {Ω : Set (Ambient d)}
    (hΩ : IsBoundedLipschitzDomain Ω) :
    ∃ (s : Finset (closure Ω)) (r c : closure Ω → ℝ) (v : closure Ω → Ambient d),
      Ω ⊆ ⋃ x ∈ s, Metric.ball (x : Ambient d) (r x) ∧
      ∀ x ∈ s, 0 < r x ∧ 0 < c x ∧
        ∀ t : ℝ, 0 < t → t < r x → ∀ y ∈ Ω ∩ Metric.ball (x : Ambient d) (r x),
          Metric.ball (y + t • v x) (c x * t) ⊆ Ω := by
  classical
  have h (x : closure Ω) := mo434986_inward_at hΩ x.property
  choose r c v hr hc hin using h
  obtain ⟨s, hs⟩ := hΩ.2.2.1.isCompact_closure.elim_finite_subcover
    (fun x : closure Ω => Metric.ball (x : Ambient d) (r x))
    (fun _ => Metric.isOpen_ball) (by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr ⟨x, hx⟩)⟩)
  exact ⟨s, r, c, v, subset_closure.trans hs, fun x _ => ⟨hr x, hc x, hin x⟩⟩

private theorem mo434986_shift_pairing {d : ℕ} {Ω S : Set (Ambient d)}
    (hΩ : Bornology.IsBounded Ω) (u : H1 Ω) (φ : mo434986_Test S) (h : Ambient d)
    (hinside : ∀ t ∈ Icc (0 : ℝ) 1, (fun x => x + t • h) '' tsupport φ.fun' ⊆ Ω) :
    ‖(∫ x, u.value x * φ.fun' (x - h) ∂domainMeasure Ω) -
      (∫ x, u.value x * φ.fun' x ∂domainMeasure Ω)‖ ≤
      ‖h‖ * (∑ i, ‖u.grad i‖) * (eLpNorm φ.fun' 2 volume).toReal := by
  letI : IsFiniteMeasure (domainMeasure Ω) := ⟨by
    rw [domainMeasure, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (measure_mono subset_closure).trans_lt hΩ.isCompact_closure.measure_lt_top⟩
  have hint : Integrable u.value (domainMeasure Ω) :=
    (Lp.memLp u.value).integrable (by norm_num)
  let ψ (t : ℝ) (x : Ambient d) := φ.fun' (x - t • h)
  let F (t : ℝ) : ℝ := ∫ x, u.value x * ψ t x ∂domainMeasure Ω
  let D (t : ℝ) (x : Ambient d) :=
    u.value x * (fderiv ℝ φ.fun' (x - t • h)) (-h)
  have hcψ (t : ℝ) : ContDiff ℝ ∞ (ψ t) :=
    φ.smooth.comp (contDiff_id.sub contDiff_const)
  have hψc (t : ℝ) : HasCompactSupport (ψ t) :=
    φ.compact.comp_homeomorph (Homeomorph.subRight (t • h))
  have hψs (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : tsupport (ψ t) ⊆ Ω := by
    change tsupport (φ.fun' ∘ Homeomorph.subRight (t • h)) ⊆ Ω
    rw [tsupport_comp_eq_preimage]
    intro x hx
    apply hinside t ht
    exact ⟨x - t • h, hx, sub_add_cancel _ _⟩
  let cφ : MemLp φ.fun' 2 (volume : Measure (Ambient d)) :=
    φ.smooth.continuous.memLp_of_hasCompactSupport φ.compact
  have hψLp (t : ℝ) : MemLp (ψ t) 2 (domainMeasure Ω) :=
    ((hcψ t).continuous.memLp_of_hasCompactSupport (hψc t) :
      MemLp (ψ t) 2 (volume : Measure (Ambient d))).restrict Ω
  have hdc : Continuous (fderiv ℝ φ.fun') := φ.smooth.continuous_fderiv (by decide)
  obtain ⟨C, hC⟩ := (φ.compact.fderiv ℝ).isCompact.exists_bound_of_continuousOn hdc.continuousOn
  have hderivbound (x : Ambient d) : ‖fderiv ℝ φ.fun' x‖ ≤ max C 0 := by
    by_cases hx : x ∈ tsupport (fderiv ℝ φ.fun')
    · exact (hC x hx).trans (le_max_left _ _)
    · have hzero : fderiv ℝ φ.fun' x = 0 :=
        Function.notMem_support.mp (fun h => hx (subset_tsupport _ h))
      rw [hzero, norm_zero]
      exact le_max_right _ _
  have hdiff (t : ℝ) : HasDerivAt F (∫ x, D t x ∂domainMeasure Ω) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := univ) (F := fun t x => u.value x * ψ t x) (F' := D)
      (bound := fun x => (max C 0 * ‖h‖) * ‖u.value x‖)
      univ_mem ?_ ?_ ?_ ?_ ?_ ?_).2
    · exact Eventually.of_forall fun s =>
        ((Lp.memLp u.value).integrable_mul (hψLp s)).aestronglyMeasurable
    · exact (Lp.memLp u.value).integrable_mul (hψLp t)
    · exact hint.aestronglyMeasurable.mul
        ((hdc.comp (continuous_id.sub continuous_const)).clm_apply continuous_const).aestronglyMeasurable
    · refine Eventually.of_forall fun x s _ => ?_
      change ‖u.value x * (fderiv ℝ φ.fun' (x - s • h)) (-h)‖ ≤ _
      rw [norm_mul, mul_comm (‖u.value x‖)]
      gcongr
      calc
        ‖(fderiv ℝ φ.fun' (x - s • h)) (-h)‖ ≤ ‖fderiv ℝ φ.fun' (x - s • h)‖ * ‖-h‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ _ := by rw [norm_neg]; gcongr; exact hderivbound _
    · exact hint.norm.const_mul _
    · refine Eventually.of_forall fun x s _ => ?_
      have hl : HasDerivAt (fun t : ℝ => x - t • h) (-h) s := by
        change HasDerivAt ((fun _ : ℝ => x) - fun t : ℝ => t • h) (-h) s
        simpa only [one_smul, zero_sub, id_eq] using
          (hasDerivAt_const s x).sub ((hasDerivAt_id s).smul_const h)
      have hh := ((φ.smooth.differentiable (by decide) _).hasFDerivAt).comp_hasDerivAt s hl
      exact hh.const_mul (u.value x)
  have hdψ (t : ℝ) (x : Ambient d) : fderiv ℝ (ψ t) x = fderiv ℝ φ.fun' (x - t • h) := by
    have hh := ((φ.smooth.differentiable (by decide) (x - t • h)).hasFDerivAt).comp x
      ((hasFDerivAt_id x).sub_const (t • h))
    change fderiv ℝ (φ.fun' ∘ fun z => z - t • h) x = _
    simpa only [ContinuousLinearMap.comp_id, id_eq] using hh.fderiv
  have hexp : ∑ i : Fin (d + 1), h i • EuclideanSpace.single i 1 = h := by
    ext j
    simp [Pi.single_apply, mul_ite]
  have hD (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (∫ x, D t x ∂domainMeasure Ω) =
        ∑ i, h i * ⟪u.grad i, (hψLp t).toLp (ψ t)⟫_ℝ := by
    have hi (i : Fin (d + 1)) := u.weakDerivative i (ψ t) (hcψ t) (hψc t) (hψs t ht)
    have hform (x : Ambient d) :
        D t x = ∑ i : Fin (d + 1),
          (- h i) * (u.value x * fderiv ℝ (ψ t) x (EuclideanSpace.single i 1)) := by
      dsimp only [D]
      have hdir : fderiv ℝ (ψ t) x h = ∑ i : Fin (d + 1),
          h i * fderiv ℝ (ψ t) x (EuclideanSpace.single i 1) := by
        calc
          _ = fderiv ℝ (ψ t) x (∑ i : Fin (d + 1), h i • EuclideanSpace.single i 1) :=
            congrArg (fderiv ℝ (ψ t) x) hexp.symm
          _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]
      rw [← hdψ t, map_neg, hdir, ← Finset.sum_neg_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    simp only [hform]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i _
      rw [integral_const_mul, hi i, mo434986_test_integral]
      ring
    · intro i _
      let p : mo434986_Test Ω := ⟨ψ t, hcψ t, hψc t, hψs t ht⟩
      exact ((Lp.memLp u.value).integrable_mul (mo434986_test_deriv_memLp p i)).const_mul _
  have hLpbound (t : ℝ) :
      ‖(hψLp t).toLp (ψ t)‖ ≤ (eLpNorm φ.fun' 2 volume).toReal := by
    rw [Lp.norm_toLp]
    apply ENNReal.toReal_mono cφ.eLpNorm_ne_top
    calc
      _ ≤ eLpNorm (ψ t) 2 volume := eLpNorm_restrict_le _ _ _ _
      _ = _ := by
        have hmp := measurePreserving_add_right (volume : Measure (Ambient d)) (-(t • h))
        rw [show ψ t = φ.fun' ∘ (fun x => x + -(t • h)) from by
          funext x
          simp [ψ, sub_eq_add_neg]]
        exact eLpNorm_comp_measurePreserving cφ.aestronglyMeasurable hmp
  have hDle (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖∫ x, D t x ∂domainMeasure Ω‖ ≤
        ‖h‖ * (∑ i, ‖u.grad i‖) * (eLpNorm φ.fun' 2 volume).toReal := by
    rw [hD t ht, Finset.mul_sum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, mul_assoc]
    exact mul_le_mul (PiLp.norm_apply_le h i)
      ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hLpbound t) (norm_nonneg _)))
      (norm_nonneg _) (norm_nonneg _)
  have hM := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hdiff t).hasDerivWithinAt) hDle (convex_Icc 0 1)
    (show (0 : ℝ) ∈ Icc 0 1 by norm_num) (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
  simpa [F, ψ] using hM

private theorem mo434986_finite_measure {d : ℕ} {S : Set (Ambient d)}
    (hS : Bornology.IsBounded S) : IsFiniteMeasure (domainMeasure S) :=
  ⟨by
    rw [domainMeasure, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (measure_mono subset_closure).trans_lt hS.isCompact_closure.measure_lt_top⟩

private noncomputable def mo434986_test_value {d : ℕ} {S : Set (Ambient d)}
    (φ : mo434986_Test S) : DomainL2 S :=
  (mo434986_test_memLp φ).toLp φ.fun'

private noncomputable def mo434986_test_space {d : ℕ} (S : Set (Ambient d)) :
    Submodule ℝ (DomainL2 S) where
  carrier := Set.range mo434986_test_value
  zero_mem' := by
    refine ⟨⟨0, contDiff_const, HasCompactSupport.zero, by simp⟩, ?_⟩
    exact MemLp.toLp_zero _
  add_mem' := by
    rintro _ _ ⟨φ, rfl⟩ ⟨ψ, rfl⟩
    let χ : mo434986_Test S :=
      ⟨φ.fun' + ψ.fun', φ.smooth.add ψ.smooth, φ.compact.add ψ.compact,
        (tsupport_add _ _).trans (Set.union_subset φ.support_subset ψ.support_subset)⟩
    exact ⟨χ, (mo434986_test_memLp φ).toLp_add (mo434986_test_memLp ψ)⟩
  smul_mem' := by
    rintro c _ ⟨φ, rfl⟩
    let χ : mo434986_Test S :=
      ⟨c • φ.fun', contDiff_const.smul φ.smooth, φ.compact.smul_left,
        (tsupport_smul_subset_right (fun _ => c) φ.fun').trans φ.support_subset⟩
    exact ⟨χ, (mo434986_test_memLp φ).toLp_const_smul c⟩

private theorem mo434986_test_dense {d : ℕ} {S : Set (Ambient d)}
    (hS : IsOpen S) (hS' : Bornology.IsBounded S) :
    (mo434986_test_space S).topologicalClosure = ⊤ := by
  letI : IsFiniteMeasure (domainMeasure S) := mo434986_finite_measure hS'
  have hann : (mo434986_test_space S)ᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro a ha
    change a = 0
    have h := hS.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (((Lp.memLp a).integrable (by norm_num)).locallyIntegrable.locallyIntegrableOn S)
      (fun φ hs hc hsub => by
        let v : mo434986_Test S := ⟨φ, hs, hc, hsub⟩
        have hinner := (Submodule.mem_orthogonal' _ _).mp ha
          (mo434986_test_value v) ⟨v, rfl⟩
        rw [mo434986_test_value, mo434986_test_integral] at hinner
        change (∫ x, φ x * a x ∂domainMeasure S) = 0
        simpa only [v, mul_comm] using hinner)
    apply Lp.ext
    filter_upwards [h, ae_restrict_mem hS.measurableSet, Lp.coeFn_zero ℝ 2 (domainMeasure S)]
      with x hx hxS hx0
    exact (hx hxS).trans hx0.symm
  rw [← Submodule.orthogonal_orthogonal_eq_closure, hann]
  simp

private theorem mo434986_norm_le_of_tests {d : ℕ} {S : Set (Ambient d)}
    (hS : IsOpen S) (hS' : Bornology.IsBounded S) (a : DomainL2 S) (B : ℝ) (hB : 0 ≤ B)
    (ht : ∀ φ : mo434986_Test S,
      ‖⟪a, mo434986_test_value φ⟫_ℝ‖ ≤ B * ‖mo434986_test_value φ‖) : ‖a‖ ≤ B := by
  let C : Set (DomainL2 S) := {v | ‖⟪a, v⟫_ℝ‖ ≤ B * ‖v‖}
  have hC : IsClosed C :=
    isClosed_le (innerSL ℝ a).continuous.norm (continuous_const.mul continuous_norm)
  have hc : (mo434986_test_space S : Set (DomainL2 S)) ⊆ C := by
    rintro _ ⟨φ, rfl⟩
    exact ht φ
  have ha : a ∈ closure (mo434986_test_space S : Set (DomainL2 S)) := by
    change a ∈ (mo434986_test_space S).topologicalClosure
    rw [mo434986_test_dense hS hS']
    exact Submodule.mem_top
  have h := closure_minimal hc hC ha
  change ‖⟪a, a⟫_ℝ‖ ≤ B * ‖a‖ at h
  rw [real_inner_self_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg _)] at h
  by_contra! h'
  exact (not_lt_of_ge h) (by nlinarith [mul_pos (sub_pos.mpr h') (lt_of_le_of_lt hB h')])

private theorem mo434986_integrable_kernel_mul {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    {f : X → ℝ} {g : Y → ℝ} {q : X × Y → ℝ}
    (hf : Integrable f μ) (hg : Integrable g ν) (hq : AEStronglyMeasurable q (μ.prod ν))
    (C : ℝ) (hC : ∀ z, ‖q z‖ ≤ C) :
    Integrable (fun z : X × Y => f z.1 * g z.2 * q z) (μ.prod ν) := by
  refine ((hf.norm.mul_prod hg.norm).mul_const C).mono'
    ((hf.aestronglyMeasurable.comp_fst.mul hg.aestronglyMeasurable.comp_snd).mul hq)
    (Eventually.of_forall fun z => ?_)
  rw [norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (hC z) (by positivity)

private theorem mo434986_averaged_pairing {d : ℕ} {Ω S : Set (Ambient d)}
    (hΩ : Bornology.IsBounded Ω) (u : H1 Ω) (φ : mo434986_Test S)
    (ρ : Ambient d → ℝ) (hcρ : Continuous ρ) (hsρ : HasCompactSupport ρ)
    (hpos : ∀ h, 0 ≤ ρ h) (hρ1 : ∫ h, ρ h = 1) (R : ℝ)
    (hρ : ∀ h ∈ tsupport ρ, ‖h‖ ≤ R ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (fun x => x + t • h) '' S ⊆ Ω) :
    ‖(∫ y, (∫ x, u.value x * ρ (x - y) ∂domainMeasure Ω) * φ.fun' y) -
      (∫ x, u.value x * φ.fun' x ∂domainMeasure Ω)‖ ≤
      R * (∑ i, ‖u.grad i‖) * (eLpNorm φ.fun' 2 volume).toReal := by
  letI : IsFiniteMeasure (domainMeasure Ω) := mo434986_finite_measure hΩ
  let μ := domainMeasure Ω
  let T (h : Ambient d) := ∫ x, u.value x * φ.fun' (x - h) ∂μ
  let B := R * (∑ i, ‖u.grad i‖) * (eLpNorm φ.fun' 2 volume).toReal
  have hint : Integrable u.value μ := (Lp.memLp u.value).integrable (by norm_num)
  have hφint : Integrable φ.fun' := φ.smooth.continuous.integrable_of_hasCompactSupport φ.compact
  have hρint : Integrable ρ := hcρ.integrable_of_hasCompactSupport hsρ
  have hbdd (p : Ambient d → ℝ) (hc : Continuous p) (hs : HasCompactSupport p) :
      ∃ C : ℝ, ∀ x, ‖p x‖ ≤ C := by
    obtain ⟨C, hC⟩ := hs.isCompact.exists_bound_of_continuousOn hc.continuousOn
    refine ⟨max C 0, fun x => ?_⟩
    by_cases hx : x ∈ tsupport p
    · exact (hC x hx).trans (le_max_left _ _)
    · rw [Function.notMem_support.mp (fun h => hx (subset_tsupport _ h)), norm_zero]
      exact le_max_right _ _
  obtain ⟨Cρ, hCρ⟩ := hbdd ρ hcρ hsρ
  obtain ⟨Cφ, hCφ⟩ := hbdd φ.fun' φ.smooth.continuous φ.compact
  have h1 : Integrable (Function.uncurry fun x y => u.value x * ρ (x - y) * φ.fun' y)
      (μ.prod volume) := by
    have hh := mo434986_integrable_kernel_mul hint hφint
      ((hcρ.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable)
      Cρ (fun z => hCρ (z.1 - z.2))
    convert hh using 1
    funext z
    dsimp [Function.uncurry]
    ring
  have h2 : Integrable (Function.uncurry fun x h => ρ h * (u.value x * φ.fun' (x - h)))
      (μ.prod volume) := by
    have hh := mo434986_integrable_kernel_mul hint hρint
      ((φ.smooth.continuous.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable)
      Cφ (fun z => hCφ (z.1 - z.2))
    convert hh using 1
    funext z
    dsimp [Function.uncurry]
    ring
  have heq : (∫ y, (∫ x, u.value x * ρ (x - y) ∂μ) * φ.fun' y) = ∫ h, ρ h * T h := by
    calc
      _ = ∫ y, ∫ x, u.value x * ρ (x - y) * φ.fun' y ∂μ := by simp only [integral_mul_const]
      _ = ∫ x, (∫ y, u.value x * ρ (x - y) * φ.fun' y) ∂μ :=
        (integral_integral_swap h1).symm
      _ = ∫ x, (∫ h, ρ h * (u.value x * φ.fun' (x - h))) ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by
          have hh := integral_sub_left_eq_self
            (fun h => ρ h * (u.value x * φ.fun' (x - h))) volume x
          simpa only [sub_sub_cancel, mul_left_comm, mul_assoc] using hh
      _ = ∫ h, ∫ x, ρ h * (u.value x * φ.fun' (x - h)) ∂μ :=
        integral_integral_swap h2
      _ = _ := by simp only [integral_const_mul, T]
  have hT : Integrable (fun h => ρ h * T h) := by
    simpa only [T, Function.uncurry, integral_const_mul] using h2.integral_prod_right
  have hdiff : (∫ h, ρ h * T h) - T 0 = ∫ h, ρ h * (T h - T 0) := by
    simp only [mul_sub]
    rw [integral_sub hT (hρint.mul_const _), integral_mul_const, hρ1, one_mul]
  have hpoint (h : Ambient d) : ‖ρ h * (T h - T 0)‖ ≤ ρ h * B := by
    by_cases hh : h ∈ tsupport ρ
    · rw [norm_mul, Real.norm_of_nonneg (hpos h)]
      apply mul_le_mul_of_nonneg_left _ (hpos h)
      have hh' := mo434986_shift_pairing hΩ u φ h
        (fun t ht => (Set.image_mono φ.support_subset).trans ((hρ h hh).2 t ht))
      have hh'' : ‖T h - T 0‖ ≤ ‖h‖ * (∑ i, ‖u.grad i‖) * (eLpNorm φ.fun' 2 volume).toReal := by
        simpa only [T, sub_zero] using hh'
      exact hh''.trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hρ h hh).1 (by positivity)) (by positivity))
    · have hzero : ρ h = 0 := Function.notMem_support.mp fun hd => hh (subset_tsupport _ hd)
      simp [hzero]
  have hT0 : T 0 = ∫ x, u.value x * φ.fun' x ∂domainMeasure Ω := by
    simp [T, μ]
  rw [← hT0]
  change ‖(∫ y, (∫ x, u.value x * ρ (x - y) ∂μ) * φ.fun' y) - T 0‖ ≤ B
  rw [heq, hdiff]
  calc
    _ ≤ ∫ h, ‖ρ h * (T h - T 0)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ h, ρ h * B := integral_mono_of_nonneg
      (Eventually.of_forall fun _ => norm_nonneg _) (hρint.mul_const B)
      (Eventually.of_forall hpoint)
    _ = _ := by rw [integral_mul_const, hρ1, one_mul]

private theorem mo434986_safe_kernel {d : ℕ} {S Ω : Set (Ambient d)} (hS : S ⊆ Ω)
    (r c : ℝ) (v : Ambient d) (hr : 0 < r) (hc : 0 < c)
    (hin : ∀ t : ℝ, 0 < t → t < r → ∀ y ∈ S, Metric.ball (y + t • v) (c * t) ⊆ Ω)
    (R : ℝ) (hR : 0 < R) :
    ∃ ρ : Ambient d → ℝ, Continuous ρ ∧ HasCompactSupport ρ ∧
      (∀ h, 0 ≤ ρ h) ∧ (∫ h, ρ h = 1) ∧
      ∀ h ∈ tsupport ρ, ‖h‖ ≤ R ∧
        ∀ t ∈ Icc (0 : ℝ) 1, (fun x => x + t • h) '' S ⊆ Ω := by
  let M := ‖v‖ + c + 1
  have hM : 0 < M := by dsimp [M]; positivity
  let τ := min (r / 2) (R / M)
  have hτ : 0 < τ := lt_min (by positivity) (div_pos hR hM)
  have hτr : τ < r := (min_le_left _ _).trans_lt (by linarith)
  have hτR : τ * M ≤ R := (le_div_iff₀ hM).mp (min_le_right _ _)
  let B : ContDiffBump (τ • v) :=
    ⟨c * τ / 4, c * τ / 2, by positivity, by nlinarith⟩
  refine ⟨B.normed volume, B.continuous_normed, B.hasCompactSupport_normed,
    B.nonneg_normed, B.integral_normed, ?_⟩
  intro h hh
  have hd : ‖h - τ • v‖ ≤ c * τ / 2 := by
    rw [B.tsupport_normed_eq] at hh
    exact (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hh)
  constructor
  · have hhτ : ‖τ • v‖ = τ * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg hτ.le]
    calc
      ‖h‖ = ‖(h - τ • v) + τ • v‖ := by rw [sub_add_cancel]
      _ ≤ ‖h - τ • v‖ + ‖τ • v‖ := norm_add_le _ _
      _ ≤ τ * M := by rw [hhτ]; dsimp [M]; nlinarith
      _ ≤ _ := hτR
  · intro t ht y hy
    obtain ⟨x, hx, rfl⟩ := hy
    rcases eq_or_lt_of_le ht.1 with h0 | hp
    · simpa [← h0] using hS hx
    apply hin (t * τ) (mul_pos hp hτ) ((by nlinarith [mul_le_mul_of_nonneg_right ht.2 hτ.le]) : t * τ < r)
      x hx
    have hform : x + t • h - (x + (t * τ) • v) = t • (h - τ • v) := by
      rw [smul_sub, smul_smul]
      abel
    rw [Metric.mem_ball, dist_eq_norm, hform, norm_smul, Real.norm_of_nonneg hp.le]
    have hlt : ‖h - τ • v‖ < c * τ := hd.trans_lt (by nlinarith)
    nlinarith [mul_lt_mul_of_pos_left hlt hp]

private noncomputable def mo434986_restrict {d : ℕ} {S Ω : Set (Ambient d)}
    (hS : S ⊆ Ω) (f : DomainL2 Ω) : DomainL2 S :=
  let hf : MemLp f 2 (domainMeasure S) :=
    (Lp.memLp f).mono_measure (Measure.restrict_mono hS le_rfl)
  hf.toLp f

private theorem mo434986_restrict_ae {d : ℕ} {S Ω : Set (Ambient d)}
    (hS : S ⊆ Ω) (f : DomainL2 Ω) :
    ((mo434986_restrict hS f : DomainL2 S) : Ambient d → ℝ) =ᵐ[domainMeasure S] f := by
  exact ((Lp.memLp f).mono_measure
    (show domainMeasure S ≤ domainMeasure Ω from Measure.restrict_mono hS le_rfl)).coeFn_toLp

private theorem mo434986_averaged_l2 {d : ℕ} {Ω S : Set (Ambient d)}
    (hΩ : Bornology.IsBounded Ω) (hS : IsOpen S) (hS' : Bornology.IsBounded S)
    (hSΩ : S ⊆ Ω) (u : H1 Ω)
    (ρ : Ambient d → ℝ) (hcρ : Continuous ρ) (hsρ : HasCompactSupport ρ)
    (hpos : ∀ h, 0 ≤ ρ h) (hρ1 : ∫ h, ρ h = 1) (R : ℝ) (hR : 0 ≤ R)
    (hρ : ∀ h ∈ tsupport ρ, ‖h‖ ≤ R ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (fun x => x + t • h) '' S ⊆ Ω)
    (hK : MemLp (fun y => ∫ x, u.value x * ρ (x - y) ∂domainMeasure Ω) 2 (domainMeasure S)) :
    ‖hK.toLp _ - mo434986_restrict hSΩ u.value‖ ≤ R * ∑ i, ‖u.grad i‖ := by
  apply mo434986_norm_le_of_tests hS hS' _ _ (by positivity)
  intro φ
  have hzero (x : Ambient d) (hx : x ∉ S) : φ.fun' x = 0 :=
    Function.notMem_support.mp fun hx' => hx (φ.support_subset (subset_tsupport _ hx'))
  have hφind : S.indicator φ.fun' = φ.fun' := by
    funext x
    by_cases hx : x ∈ S <;> simp [hx, hzero]
  have hφnorm : ‖mo434986_test_value φ‖ = (eLpNorm φ.fun' 2 volume).toReal := by
    rw [mo434986_test_value, Lp.norm_toLp, domainMeasure, ← eLpNorm_indicator_eq_eLpNorm_restrict
      hS.measurableSet, hφind]
  have h1 : ⟪hK.toLp _, mo434986_test_value φ⟫_ℝ =
      ∫ y, (∫ x, u.value x * ρ (x - y) ∂domainMeasure Ω) * φ.fun' y := by
    rw [mo434986_test_value, mo434986_test_integral]
    calc
      _ = ∫ y in S, (∫ x, u.value x * ρ (x - y) ∂domainMeasure Ω) * φ.fun' y := by
        apply integral_congr_ae
        filter_upwards [hK.coeFn_toLp] with y hy
        rw [hy]
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => mul_eq_zero_of_right _ (hzero x hx))
  have h2 : ⟪mo434986_restrict hSΩ u.value, mo434986_test_value φ⟫_ℝ =
      ∫ x, u.value x * φ.fun' x ∂domainMeasure Ω := by
    rw [mo434986_test_value, mo434986_test_integral]
    calc
      _ = ∫ x in S, u.value x * φ.fun' x := by
        apply integral_congr_ae
        filter_upwards [mo434986_restrict_ae hSΩ u.value] with x hx
        rw [hx]
      _ = ∫ x, u.value x * φ.fun' x :=
        setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun x hx => mul_eq_zero_of_right _ (hzero x hx))
      _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => mul_eq_zero_of_right _ (hzero x (fun h => hx (hSΩ h))))).symm
  rw [inner_sub_left, h1, h2, hφnorm]
  exact mo434986_averaged_pairing hΩ u φ ρ hcρ hsρ hpos hρ1 R hρ

private theorem mo434986_net_of_comparison {I X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (a : I → X) (b : I → Y)
    (hb : TotallyBounded (Set.range b)) (ε δ : ℝ) (hδ : 0 < δ)
    (h : ∀ i j, dist (b i) (b j) < δ → dist (a i) (a j) < ε) :
    ∃ t : Set X, t.Finite ∧ Set.range a ⊆ ⋃ x ∈ t, Metric.ball x ε := by
  obtain ⟨t, hsub, hfin, hcov⟩ := totallyBounded_iff_subset.mp hb _
    (Metric.dist_mem_uniformity hδ)
  have he (y : t) : ∃ i, b i = y := hsub y.property
  choose i hi using he
  letI : Finite t := hfin.to_subtype
  refine ⟨Set.range (fun y => a (i y)), Set.finite_range _, ?_⟩
  rintro _ ⟨j, rfl⟩
  obtain ⟨y, hy⟩ := mem_iUnion.mp (hcov ⟨j, rfl⟩)
  obtain ⟨hyt, hdist⟩ := mem_iUnion.mp hy
  refine mem_iUnion.mpr ⟨a (i ⟨y, hyt⟩), mem_iUnion.mpr ⟨⟨⟨y, hyt⟩, rfl⟩, ?_⟩⟩
  apply h j (i ⟨y, hyt⟩)
  change dist (b j) y < δ at hdist
  simpa only [hi] using hdist

private theorem mo434986_l2_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} (hf : MemLp f 2 μ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    ‖hf.toLp f‖ ≤ C * ‖(memLp_const (1 : ℝ) : MemLp (fun _ : X => (1 : ℝ)) 2 μ).toLp _‖ := by
  let h1 : MemLp (fun _ : X => (1 : ℝ)) 2 μ := memLp_const 1
  let hc := h1.const_smul C
  have hh : ‖hf.toLp f‖ ≤ ‖hc.toLp (C • fun _ : X => (1 : ℝ))‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp]
    apply ENNReal.toReal_mono hc.eLpNorm_ne_top
    apply eLpNorm_mono_ae
    filter_upwards [h] with x hx
    simpa [Real.norm_of_nonneg hC] using hx
  rw [h1.toLp_const_smul C, norm_smul, Real.norm_of_nonneg hC] at hh
  exact hh

private theorem mo434986_l2_difference_bound {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ]
    (a b : Lp ℝ 2 μ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ᵐ x ∂μ, ‖a x - b x‖ ≤ C) :
    ‖a - b‖ ≤ C * ‖(memLp_const (1 : ℝ) : MemLp (fun _ : X => (1 : ℝ)) 2 μ).toLp _‖ := by
  have hh : ∀ᵐ x ∂μ, ‖(a - b : Lp ℝ 2 μ) x‖ ≤ C := by
    filter_upwards [h, Lp.coeFn_sub a b] with x hx hx'
    rw [hx']
    exact hx
  simpa only [Lp.toLp_coeFn] using mo434986_l2_bound (Lp.memLp (a - b)) C hC hh

private theorem mo434986_kernel_compact {d : ℕ} {S Ω : Set (Ambient d)}
    (hS : IsOpen S) (hS' : Bornology.IsBounded S) (hΩ : Bornology.IsBounded Ω)
    (ρ : Ambient d → ℝ) (hρc : Continuous ρ) (hρs : HasCompactSupport ρ)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ A : DomainL2 Ω → DomainL2 S,
      (∀ f, ((A f : DomainL2 S) : Ambient d → ℝ) =ᵐ[domainMeasure S]
        fun y => ∫ x, f x * ρ (x - y) ∂domainMeasure Ω) ∧
      TotallyBounded (A '' Metric.closedBall 0 B) := by
  letI : IsFiniteMeasure (domainMeasure Ω) := mo434986_finite_measure hΩ
  letI : IsFiniteMeasure (domainMeasure S) := mo434986_finite_measure hS'
  letI : CompactSpace (closure S) := isCompact_iff_compactSpace.mp hS'.isCompact_closure
  let m := ‖(memLp_const (1 : ℝ) :
    MemLp (fun _ : Ambient d => (1 : ℝ)) 2 (domainMeasure Ω)).toLp _‖
  let n := ‖(memLp_const (1 : ℝ) :
    MemLp (fun _ : Ambient d => (1 : ℝ)) 2 (domainMeasure S)).toLp _‖
  let K (f : DomainL2 Ω) (y : Ambient d) := ∫ x, f x * ρ (x - y) ∂domainMeasure Ω
  have hmb : 0 ≤ m := norm_nonneg _
  have hnb : 0 ≤ n := norm_nonneg _
  obtain ⟨C₀, hC₀⟩ := hρs.isCompact.exists_bound_of_continuousOn hρc.continuousOn
  let C := max C₀ 0
  have hC : ∀ x, ‖ρ x‖ ≤ C := by
    intro x
    by_cases hx : x ∈ tsupport ρ
    · exact (hC₀ _ hx).trans (le_max_left _ _)
    · rw [Function.notMem_support.mp (fun h => hx (subset_tsupport _ h)), norm_zero]
      exact le_max_right _ _
  have hCpos : 0 ≤ C := le_max_right _ _
  have hq (y : Ambient d) : MemLp (fun x => ρ (x - y)) 2 (domainMeasure Ω) :=
    MemLp.of_bound (hρc.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
      C (Eventually.of_forall fun x => hC (x - y))
  have hKbound (f : DomainL2 Ω) (y : Ambient d) : ‖K f y‖ ≤ ‖f‖ * (C * m) := by
    rw [show K f y = ⟪f, (hq y).toLp _⟫_ℝ from (mo434986_test_integral f (hq y)).symm]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (mo434986_l2_bound _ C hCpos (Eventually.of_forall fun x => hC (x - y))) (norm_nonneg _))
  have hKdiff (f : DomainL2 Ω) (y z : Ambient d) (e : ℝ) (he : 0 ≤ e)
      (heq : ∀ x, ‖ρ (x - y) - ρ (x - z)‖ ≤ e) :
      ‖K f y - K f z‖ ≤ ‖f‖ * (e * m) := by
    have hqd : MemLp (fun x => ρ (x - y) - ρ (x - z)) 2 (domainMeasure Ω) :=
      (hq y).sub (hq z)
    have hEq : K f y - K f z = ⟪f, hqd.toLp _⟫_ℝ := by
      rw [mo434986_test_integral]
      unfold K
      simp only [mul_sub]
      exact (integral_sub ((Lp.memLp f).integrable_mul (hq y))
        ((Lp.memLp f).integrable_mul (hq z))).symm
    rw [hEq]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (mo434986_l2_bound _ e he (Eventually.of_forall heq)) (norm_nonneg _))
  have hKc (f : DomainL2 Ω) : Continuous (K f) := by
    have hf := (Lp.memLp f).integrable (by norm_num)
    apply continuous_of_dominated (bound := fun x => ‖f x‖ * C)
    · intro y
      exact ((Lp.memLp f).integrable_mul (hq y)).aestronglyMeasurable
    · intro y
      exact Eventually.of_forall fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hC (x - y)) (norm_nonneg _)
    · exact hf.norm.mul_const C
    · exact Eventually.of_forall fun x =>
        continuous_const.mul (hρc.comp (continuous_const.sub continuous_id))
  have hKlp (f : DomainL2 Ω) : MemLp (K f) 2 (domainMeasure S) :=
    MemLp.of_bound (hKc f).aestronglyMeasurable _ (Eventually.of_forall (hKbound f))
  let A (f : DomainL2 Ω) := (hKlp f).toLp (K f)
  refine ⟨A, fun f => (hKlp f).coeFn_toLp, ?_⟩
  let I := Metric.closedBall (0 : DomainL2 Ω) B
  let Q (f : I) : BoundedContinuousFunction (closure S) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun y => K f y) ((hKc f).comp continuous_subtype_val)
      (‖(f : DomainL2 Ω)‖ * (C * m)) (fun y => hKbound f y)
  have hQ (f : I) (y : closure S) : Q f y = K f y := rfl
  have hfB (f : I) : ‖(f : DomainL2 Ω)‖ ≤ B := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      (show (f : DomainL2 Ω) ∈ Metric.closedBall 0 B from f.property)
  have hequi : Equicontinuous (fun f : Set.range Q => (f.val : closure S → ℝ)) := by
    intro y
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    let e := ε / (B * m + 1)
    have he : 0 < e := div_pos hε (by positivity)
    obtain ⟨δ, hδ, hδρ⟩ := Metric.uniformContinuous_iff.mp
      (hρs.uniformContinuous_of_continuous hρc) e he
    refine ⟨δ, hδ, fun z hz f => ?_⟩
    obtain ⟨g, hg⟩ := f.property
    rw [← hg, hQ, hQ, dist_eq_norm]
    have hbnd := hKdiff g y z e he.le fun x => (by
      have hh : dist (x - (y : Ambient d)) (x - (z : Ambient d)) = dist z y := by
        change dist (x - (y : Ambient d)) (x - (z : Ambient d)) =
          dist (z : Ambient d) (y : Ambient d)
        simp only [dist_eq_norm]
        congr 1
        abel
      exact (by simpa only [dist_eq_norm] using (hδρ (hh.trans_lt hz)).le))
    have hprod : e * (B * m + 1) = ε := div_mul_cancel₀ _ (by positivity)
    have hle : ‖(g : DomainL2 Ω)‖ * (e * m) ≤ B * (e * m) :=
      mul_le_mul_of_nonneg_right (hfB g) (by positivity)
    exact hbnd.trans_lt (hle.trans_lt (by nlinarith))
  have hcomp := BoundedContinuousFunction.arzela_ascoli
    (Metric.closedBall (0 : ℝ) (B * (C * m))) (isCompact_closedBall _ _) (Set.range Q)
    (by
      rintro _ y ⟨f, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, hQ]
      exact (hKbound f y).trans (mul_le_mul_of_nonneg_right (hfB f) (by positivity)))
    hequi
  rw [show A '' Metric.closedBall 0 B = Set.range (fun f : I => A f) by
    ext x; constructor
    · rintro ⟨f, hf, rfl⟩; exact ⟨⟨f, hf⟩, rfl⟩
    · rintro ⟨f, rfl⟩; exact ⟨f, f.property, rfl⟩]
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  let δ := ε / (n + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  apply mo434986_net_of_comparison (fun f : I => A f) Q
    (hcomp.totallyBounded.subset subset_closure) ε δ hδ
  intro f g hfg
  rw [dist_eq_norm]
  have hdiff : ‖A f - A g‖ ≤ δ * n := by
    apply mo434986_l2_difference_bound _ _ δ hδ.le
    filter_upwards [(hKlp f).coeFn_toLp, (hKlp g).coeFn_toLp, ae_restrict_mem hS.measurableSet]
      with y hfy hgy hy
    change A f y = K f y at hfy
    change A g y = K g y at hgy
    rw [hfy, hgy]
    let y' : closure S := ⟨y, subset_closure hy⟩
    have hq := (BoundedContinuousFunction.dist_coe_le_dist (f := Q f) (g := Q g) y').trans_lt hfg
    simpa only [hQ, dist_eq_norm] using hq.le
  have hs : δ * (n + 1) = ε := div_mul_cancel₀ _ (by positivity)
  exact hdiff.trans_lt (by nlinarith)

private theorem mo434986_patch_precompact {d : ℕ} {S Ω : Set (Ambient d)}
    (hΩ : Bornology.IsBounded Ω) (hS : IsOpen S) (hS' : Bornology.IsBounded S)
    (hSΩ : S ⊆ Ω) (r c : ℝ) (v : Ambient d) (hr : 0 < r) (hc : 0 < c)
    (hin : ∀ t : ℝ, 0 < t → t < r → ∀ y ∈ S, Metric.ball (y + t • v) (c * t) ⊆ Ω) :
    TotallyBounded (Set.range fun z : Metric.ball (0 : mo434986_graph Ω) 1 =>
      mo434986_restrict hSΩ (mo434986_inclusion Ω z)) := by
  let I := Metric.ball (0 : mo434986_graph Ω) 1
  let J := mo434986_inclusion Ω
  have hunit (z : I) (j : Option (Fin (d + 1))) : ‖z.val.val.ofLp j‖ ≤ 1 := by
    refine (PiLp.norm_apply_le z.val.val j).trans (le_of_lt ?_)
    have hz : z.val ∈ Metric.ball (0 : mo434986_graph Ω) 1 := z.property
    have hz' : ‖z.val‖ < 1 := by
      simpa only [Metric.mem_ball, dist_zero_right] using hz
    exact hz'
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  let R := ε / (4 * ((d : ℝ) + 1))
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨ρ, hρc, hρs, hρpos, hρ1, hρ⟩ := mo434986_safe_kernel hSΩ r c v hr hc hin R hR
  obtain ⟨A, hA, hAcomp⟩ := mo434986_kernel_compact hS hS' hΩ ρ hρc hρs 1 (by norm_num)
  let a (z : I) := mo434986_restrict hSΩ (J z)
  let b (z : I) := A (J z)
  have hb : TotallyBounded (Set.range b) := hAcomp.subset (by
    rintro _ ⟨z, rfl⟩
    refine ⟨J z, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖z.val.val.ofLp none‖ ≤ 1
    exact hunit z none)
  have herror (z : I) : dist (a z) (b z) ≤ ε / 4 := by
    let u := mo434986_decode z.val
    have hK := (Lp.memLp (b z)).ae_eq (hA (J z))
    have hb' : (hK.toLp _ : DomainL2 S) = b z :=
      Lp.ext (hK.coeFn_toLp.trans (hA (J z)).symm)
    have h := mo434986_averaged_l2 hΩ hS hS' hSΩ u ρ hρc hρs hρpos hρ1 R hR.le hρ hK
    change ‖hK.toLp _ - a z‖ ≤ _ at h
    rw [hb'] at h
    have hs : ∑ i, ‖u.grad i‖ ≤ (d : ℝ) + 1 := by
      calc
        _ ≤ ∑ _ : Fin (d + 1), (1 : ℝ) := Finset.sum_le_sum fun i _ => hunit z (some i)
        _ = _ := by simp
    rw [dist_comm, dist_eq_norm]
    have hR' : R * ((d : ℝ) + 1) = ε / 4 := by dsimp [R]; field_simp
    exact h.trans ((mul_le_mul_of_nonneg_left hs hR.le).trans_eq hR')
  apply mo434986_net_of_comparison a b hb ε (ε / 2) (by linarith)
  intro x y hxy
  have h₁ := dist_triangle (a x) (b x) (a y)
  have h₂ := dist_triangle (b x) (b y) (a y)
  have hx := herror x
  have hy := herror y
  rw [dist_comm (a y) (b y)] at hy
  linarith

private theorem mo434986_patch_norm {d : ℕ} {Ω : Set (Ambient d)} {I : Type*} [Fintype I]
    (S : I → Set (Ambient d)) (hS : ∀ j, S j ⊆ Ω) (hcover : Ω ⊆ ⋃ j, S j)
    (f g : DomainL2 Ω) :
    ‖f - g‖ ^ 2 ≤ ∑ j, ‖mo434986_restrict (hS j) f - mo434986_restrict (hS j) g‖ ^ 2 := by
  classical
  let μ (j : I) := domainMeasure (S j)
  have hle : domainMeasure Ω ≤ ∑ j, μ j := by
    calc
      _ ≤ volume.restrict (⋃ j, S j) := Measure.restrict_mono hcover le_rfl
      _ ≤ Measure.sum μ := Measure.restrict_iUnion_le
      _ = _ := Measure.sum_fintype _
  let w := f - g
  let F (x : Ambient d) := w x * w x
  have hμ j : μ j ≤ domainMeasure Ω := Measure.restrict_mono (hS j) le_rfl
  have hFi : Integrable F (domainMeasure Ω) := (Lp.memLp w).integrable_mul (Lp.memLp w)
  have hF (t : Finset I) : Integrable F (∑ j ∈ t, μ j) := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t hi ih =>
      rw [Finset.sum_insert hi, integrable_add_measure]
      exact ⟨hFi.mono_measure (hμ i), ih⟩
  have hSq {U : Set (Ambient d)} (a : DomainL2 U) :
      ‖a‖ ^ 2 = ∫ x, a x * a x ∂domainMeasure U :=
    (real_inner_self_eq_norm_sq a).symm.trans (mo434986_inner_integral a a)
  have hpart (j : I) :
      (∫ x, F x ∂μ j) = ‖mo434986_restrict (hS j) f - mo434986_restrict (hS j) g‖ ^ 2 := by
    rw [hSq]
    apply integral_congr_ae
    filter_upwards [(Lp.coeFn_sub f g).filter_mono (ae_mono (hμ j)),
      Lp.coeFn_sub (mo434986_restrict (hS j) f) (mo434986_restrict (hS j) g),
      mo434986_restrict_ae (hS j) f, mo434986_restrict_ae (hS j) g] with x hx h1 h2 h3
    change w x = f x - g x at hx
    change w x * w x = _
    rw [hx, h1]
    simp only [Pi.sub_apply, h2, h3]
  rw [hSq]
  change (∫ x, F x ∂domainMeasure Ω) ≤ _
  calc
    _ ≤ ∫ x, F x ∂∑ j, μ j := integral_mono_measure hle
      (Eventually.of_forall fun x => mul_self_nonneg (w x)) (hF Finset.univ)
    _ = ∑ j, ∫ x, F x ∂μ j := integral_finsetSum_measure (fun j _ => hFi.mono_measure (hμ j))
    _ = _ := Finset.sum_congr rfl fun j _ => hpart j

set_option maxHeartbeats 1500000 in
private theorem mo434986_rellich {d : ℕ} {Ω : Set (Ambient d)}
    (hΩ : IsBoundedLipschitzDomain Ω) :
    IsCompactOperator (mo434986_inclusion Ω : mo434986_graph Ω → DomainL2 Ω) := by
  classical
  obtain ⟨s, r, c, v, hcov, hin⟩ := mo434986_inward_cover hΩ
  let S (j : s) := Ω ∩ Metric.ball (j.val : Ambient d) (r j.val)
  have hS (j : s) : S j ⊆ Ω := inter_subset_left
  have hcov' : Ω ⊆ ⋃ j : s, S j := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov hx)
    obtain ⟨hjs, hball⟩ := mem_iUnion.mp hj
    exact mem_iUnion.mpr ⟨⟨j, hjs⟩, hx, hball⟩
  let I := Metric.ball (0 : mo434986_graph Ω) 1
  let a (z : I) := mo434986_inclusion Ω z
  let P (j : s) (z : I) := mo434986_restrict (hS j) (a z)
  have hlocal (j : s) : TotallyBounded (Set.range (P j)) :=
    mo434986_patch_precompact hΩ.2.2.1 (hΩ.1.inter Metric.isOpen_ball)
      (hΩ.2.2.1.subset (hS j)) (hS j) _ _ _ (hin j.val j.property).1
      (hin j.val j.property).2.1 (hin j.val j.property).2.2
  let b (z : I) : PiLp 2 (fun j : s => DomainL2 (S j)) :=
    WithLp.toLp 2 (fun j => P j z)
  let C : Set (∀ j : s, DomainL2 (S j)) := {u | ∀ j, u j ∈ closure (Set.range (P j))}
  have hC : IsCompact C := isCompact_pi_infinite fun j =>
    isCompact_iff_totallyBounded_isComplete.mpr
      ⟨(hlocal j).closure, isClosed_closure.isComplete⟩
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun j : s => DomainL2 (S j))).symm
  have hb : TotallyBounded (Set.range b) := (hC.image e.continuous).totallyBounded.subset (by
    rintro _ ⟨z, rfl⟩
    exact ⟨fun j => P j z, fun j => subset_closure ⟨z, rfl⟩, rfl⟩)
  have htb : TotallyBounded (Set.range a) := Metric.totallyBounded_iff.mpr fun ε hε => by
    apply mo434986_net_of_comparison a b hb ε ε hε
    intro x y hxy
    rw [dist_eq_norm] at hxy ⊢
    have h := mo434986_patch_norm S hS hcov' (a x) (a y)
    have hinner : ‖b x - b y‖ ^ 2 = ∑ j, ‖P j x - P j y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      apply Finset.sum_congr rfl
      intro j _
      exact real_inner_self_eq_norm_sq (P j x - P j y)
    have hh : ‖a x - a y‖ ^ 2 ≤ ‖b x - b y‖ ^ 2 := h.trans_eq hinner.symm
    exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh).trans_lt hxy
  apply (isCompactOperator_iff_isCompact_closure_image_ball
    (mo434986_inclusion Ω).toLinearMap (show (0 : ℝ) < 1 by norm_num)).mpr
  apply isCompact_iff_totallyBounded_isComplete.mpr
  refine ⟨?_, isClosed_closure.isComplete⟩
  convert htb.closure using 1
  congr 1
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, hz⟩, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z, z.property, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_434986.main := by
  intro d Ω hΩ f μ hμ
  constructor
  · rintro ⟨u, hu⟩ v ⟨_, hv⟩
    have h₁ := (mo434986_equation.mp hu) v
    have h₂ := (mo434986_equation.mp hv) u
    rw [inner_zero_left, add_zero, real_inner_comm u.value v.value] at h₂
    simp only [real_inner_comm (u.grad _) (v.grad _)] at h₂
    linarith
  · intro hf
    exact mo434986_sufficient_of_compact (mo434986_rellich hΩ) hf
