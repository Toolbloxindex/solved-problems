import OMAStatements.S_mo_209608

open OMA.S_mo_209608 Filter
open scoped Topology BigOperators

namespace OMA

theorem cubeWeak209608_eval (L : CubeFunctions →L[ℝ] ℝ) :
    Continuous (fun f : WeakSpace ℝ CubeFunctions => L f) := by
  exact WeakBilin.eval_continuous (topDualPairing ℝ CubeFunctions).flip L

theorem cubeFiniteFiber209608 {A I R : Type*} [TopologicalSpace R]
    (ev : A → I → R) {a : A} {s : Set A}
    (hs : s ∈ @nhds A (TopologicalSpace.induced ev inferInstance) a) :
    ∃ t : Finset I, ∀ b : A, (∀ i ∈ t, ev b i = ev a i) → b ∈ s := by
  let : TopologicalSpace A := TopologicalSpace.induced ev inferInstance
  change s ∈ 𝓝 a at hs
  rw [nhds_induced, nhds_pi, Filter.pi, Filter.comap_iInf] at hs
  obtain ⟨t, ht⟩ := (mem_iInf_finite s).mp hs
  obtain ⟨p, hp, rfl⟩ := mem_iInf_finset.mp ht
  refine ⟨t, fun b hb => Set.mem_iInter₂.mpr fun i hi => ?_⟩
  have hpi := hp i hi
  rw [comap_comap] at hpi
  obtain ⟨v, hv, hvp⟩ := mem_comap.mp hpi
  apply hvp
  change ev b i ∈ v
  rw [hb i hi]
  exact mem_of_mem_nhds hv

theorem cubePointEval209608 (x : HilbertCube) :
    @Continuous CubeFunctions ℝ pointwiseTopology inferInstance (fun g => g x) :=
  @Continuous.comp _ _ _ pointwiseTopology _ _ (fun g : CubeFunctions =>
    (g : HilbertCube → ℝ)) _ (continuous_apply x) continuous_induced_dom

theorem cubeFiniteControl209608 {s : Set CubeFunctions}
    (hs : s ∈ @nhds CubeFunctions pointwiseTopology 0) :
    ∃ (n : ℕ) (t : Fin n → HilbertCube) (δ : ℝ), 0 < δ ∧
      ∀ g : CubeFunctions, (∀ i, |g (t i)| < δ) → g ∈ s := by
  classical
  let : TopologicalSpace CubeFunctions := pointwiseTopology
  rw [nhds_induced, nhds_pi, Filter.pi, Filter.comap_iInf] at hs
  obtain ⟨t, ht⟩ := (mem_iInf_finite s).mp hs
  obtain ⟨p, hp, rfl⟩ := mem_iInf_finset.mp ht
  have hb (x : t) : ∃ ε : ℝ, 0 < ε ∧ ∀ g : CubeFunctions, |g x| < ε → g ∈ p x := by
    have hpx := hp x x.2
    rw [comap_comap] at hpx
    obtain ⟨v, hv, hsub⟩ := mem_comap.mp hpx
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hv
    refine ⟨ε, hε, fun g hg => hsub (hball ?_)⟩
    simpa [Metric.mem_ball, Real.dist_eq] using hg
  choose ε hε hsub using hb
  have hlower : ∃ δ > 0, ∀ x : t, δ ≤ ε x := by
    by_cases h : Finset.univ.Nonempty (α := ↥t)
    · obtain ⟨x, _, hx⟩ := Finset.exists_min_image Finset.univ ε h
      exact ⟨ε x, hε x, fun y => hx y (Finset.mem_univ y)⟩
    · exact ⟨1, one_pos, fun x => (h ⟨x, Finset.mem_univ x⟩).elim⟩
  obtain ⟨δ, hδ, hle⟩ := hlower
  refine ⟨t.card, fun i => (t.equivFin.symm i).1, δ, hδ, fun g hg => ?_⟩
  apply Set.mem_iInter₂.mpr
  intro x hx
  have hxg : |g x| < δ := by simpa using hg (t.equivFin ⟨x, hx⟩)
  exact hsub ⟨x, hx⟩ g (hxg.trans_le (hle ⟨x, hx⟩))

theorem cubeDualSmulLe209608 (a : ℝ) (L : CubeFunctions →L[ℝ] ℝ) :
    ‖a • L‖ ≤ |a| * ‖L‖ := by
  apply ContinuousLinearMap.opNorm_le_bound (a • L)
    (mul_nonneg (abs_nonneg a) (ContinuousLinearMap.opNorm_nonneg L))
  intro x
  change ‖a * L x‖ ≤ _
  rw [norm_mul, Real.norm_eq_abs a, mul_assoc]
  exact mul_le_mul_of_nonneg_left (L.le_opNorm x) (abs_nonneg a)

theorem cubeUniform209608
    (F : CubeFunctions → CubeFunctions)
    (hF : ∀ L : CubeFunctions →L[ℝ] ℝ,
      @Continuous CubeFunctions ℝ pointwiseTopology inferInstance (fun g => L (F g))) :
    ∃ (k : ℕ) (δ C : ℝ), 0 < δ ∧ 0 < C ∧
      ∀ (L : CubeFunctions →L[ℝ] ℝ), ‖L‖ ≤ 1 →
        ∃ t : Fin k → HilbertCube, ∀ g : CubeFunctions,
          (∀ i, |g (t i)| < δ) → |L (F g - F 0)| ≤ C := by
  let D := CubeFunctions →L[ℝ] ℝ
  let : UniformSpace D := PseudoMetricSpace.toUniformSpace
  let : TopologicalSpace D := UniformSpace.toTopologicalSpace
  let : CompleteSpace D := (inferInstance : @CompleteSpace D ContinuousLinearMap.uniformSpace)
  let : BaireSpace D := inferInstance
  -- Compactness of the tuple space makes each class of functionals closed.
  let P (p : ℕ × ℕ) : Set (D × (Fin p.1 → HilbertCube)) :=
    {q | ∀ g : CubeFunctions, (∀ i, |g (q.2 i)| < 1 / ((p.2 : ℝ) + 1)) →
      |q.1 (F g - F 0)| ≤ 1}
  let S (p : ℕ × ℕ) : Set D := Prod.fst '' P p
  have hclosed (p : ℕ × ℕ) : IsClosed (S p) := by
    have hp : IsClosed (P p) := by
      have hset : P p = ⋂ g : CubeFunctions,
          ({q : D × (Fin p.1 → HilbertCube) | |q.1 (F g - F 0)| ≤ 1} ∪
          ⋃ i : Fin p.1, {q | 1 / ((p.2 : ℝ) + 1) ≤ |g (q.2 i)|}) := by
        ext q
        simp only [P, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_iUnion]
        apply forall_congr'
        intro g
        constructor
        · intro h
          by_cases hall : ∀ i, |g (q.2 i)| < 1 / ((p.2 : ℝ) + 1)
          · exact Or.inl (h hall)
          · push Not at hall
            exact Or.inr hall
        · rintro (hb | ⟨i, hi⟩) hall
          · exact hb
          · exact (not_lt_of_ge hi (hall i)).elim
      rw [hset]
      refine isClosed_iInter fun g => (isClosed_le ?_ continuous_const).union
        (isClosed_iUnion_of_finite fun i => isClosed_le continuous_const ?_)
      · exact ((ContinuousLinearMap.apply ℝ ℝ (F g - F 0)).continuous.comp continuous_fst).abs
      · exact (g.continuous.comp ((continuous_apply i).comp continuous_snd)).abs
    exact isClosedMap_fst_of_compactSpace _ hp
  have hcover : ⋃ p, S p = Set.univ := by
    apply Set.eq_univ_of_forall
    intro L
    have ht := @Continuous.tendsto _ _ pointwiseTopology _ _ (hF L) 0
    have hs : {g : CubeFunctions | |L (F g - F 0)| < 1} ∈
        @nhds CubeFunctions pointwiseTopology 0 := by
      have hb : (fun g : CubeFunctions => L (F g)) ⁻¹' Metric.ball (L (F 0)) 1 ∈
          @nhds CubeFunctions pointwiseTopology 0 :=
        ht (Metric.ball_mem_nhds (L (F 0)) one_pos)
      simpa only [Metric.ball, Real.dist_eq, map_sub, Set.preimage_ofPred_eq] using hb
    obtain ⟨n, t, δ, hδ, h⟩ := cubeFiniteControl209608 hs
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
    have hsmall : 1 / ((m : ℝ) + 1) ≤ δ := by
      apply (div_le_iff₀ (by positivity)).mpr
      have hh := (div_lt_iff₀ hδ).mp hm
      nlinarith
    exact Set.mem_iUnion.mpr ⟨(n, m), ⟨(L, t), fun g hg =>
      le_of_lt (h g fun i => (hg i).trans_le hsmall), rfl⟩⟩
  obtain ⟨⟨n, m⟩, L₀, hL₀⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hL₀)
  let a := r / 2
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨⟨Lbase, t₀⟩, ht₀, he₀⟩ := (show L₀ ∈ S (n, m) from interior_subset hL₀)
  change Lbase = L₀ at he₀
  subst Lbase
  refine ⟨n + n, 1 / ((m : ℝ) + 1), 2 / a, by positivity, by positivity, ?_⟩
  intro L hL
  have hmem : L₀ + a • L ∈ S (n, m) := hball (by
    rw [Metric.mem_ball]
    have hdist : dist (L₀ + a • L) L₀ = ‖(L₀ + a • L) - L₀‖ :=
      dist_eq_norm (L₀ + a • L) L₀
    rw [hdist, add_sub_cancel_left]
    have hnorm := cubeDualSmulLe209608 a L
    rw [abs_of_pos ha] at hnorm
    have hmul := hnorm.trans (mul_le_mul_of_nonneg_left hL ha.le)
    dsimp [a] at *
    linarith)
  obtain ⟨⟨Lpert, t₁⟩, ht₁, he₁⟩ := hmem
  change Lpert = L₀ + a • L at he₁
  subst Lpert
  refine ⟨Fin.addCases t₀ t₁, fun g hg => ?_⟩
  have h₀ := ht₀ g (fun i => by simpa using hg (Fin.castAdd n i))
  have h₁ := ht₁ g (fun i => by
    simpa only [Fin.addCases_right] using hg (Fin.natAdd n i))
  change |L₀ (F g - F 0)| ≤ 1 at h₀
  change |L₀ (F g - F 0) + a * L (F g - F 0)| ≤ 1 at h₁
  have hdiff := abs_sub ( (L₀ + a • L) (F g - F 0)) (L₀ (F g - F 0))
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    add_sub_cancel_left, abs_mul, abs_of_pos ha] at hdiff
  apply (le_div_iff₀ ha).mpr
  linarith

theorem cubeIndependent209608 : ¬ FiniteDimensional ℝ CubeFunctions := by
  classical
  intro hfd
  let : FiniteDimensional ℝ CubeFunctions := hfd
  let q (i : ℕ) : CubeFunctions :=
    ⟨fun x => (x i : ℝ), continuous_subtype_val.comp (continuous_apply i)⟩
  let x (i : ℕ) : HilbertCube := fun j => if i = j then 1 else 0
  have he (i j : ℕ) : q j (x i) = if i = j then 1 else 0 := by
    by_cases h : i = j <;> simp [q, x, h]
  have hi : LinearIndependent ℝ q := by
    apply linearIndependent_iff.mpr
    intro l hl
    ext i
    have hh := congrArg (fun f : CubeFunctions => f (x i)) hl
    change (Finsupp.linearCombination ℝ q l) (x i) = 0 at hh
    by_cases hi : i ∈ l.support
    · rw [Finsupp.linearCombination_apply, Finsupp.sum] at hh
      simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, he, smul_eq_mul,
        mul_ite, mul_one, mul_zero] at hh
      simpa [Finset.sum_ite_eq, hi] using hh
    · exact Finsupp.notMem_support_iff.mp hi
  let : Finite ℕ := hi.finite
  exact not_finite ℕ

theorem cubeWeakUnbounded209608 {y : WeakSpace ℝ CubeFunctions}
    {s : Set (WeakSpace ℝ CubeFunctions)} (hs : s ∈ 𝓝 y) (B : ℝ) :
    ∃ z ∈ s, B < ‖(toWeakSpace ℝ CubeFunctions).symm z -
      (toWeakSpace ℝ CubeFunctions).symm y‖ := by
  classical
  obtain ⟨t, ht⟩ := cubeFiniteFiber209608
    (fun z : WeakSpace ℝ CubeFunctions => fun L : CubeFunctions →L[ℝ] ℝ => L z) hs
  let A : CubeFunctions →ₗ[ℝ] (t → ℝ) :=
    LinearMap.pi fun L => L.1.toLinearMap
  have hA : ¬ Function.Injective A := by
    intro h
    exact cubeIndependent209608 (FiniteDimensional.of_injective A h)
  obtain ⟨v, w, hvw, hne⟩ := Function.not_injective_iff.mp hA
  let u := v - w
  have hu : 0 < ‖u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have huA : A u = 0 := by simp [u, hvw]
  let r := (|B| + 1) / ‖u‖
  have hr : 0 < r := by dsimp [r]; positivity
  let z := y + toWeakSpace ℝ CubeFunctions (r • u)
  refine ⟨z, ht z ?_, ?_⟩
  · intro L hL
    have h := congrFun huA ⟨L, hL⟩
    change L u = 0 at h
    change L ((toWeakSpace ℝ CubeFunctions).symm y + r • u) =
      L ((toWeakSpace ℝ CubeFunctions).symm y)
    simp [h]
  · change B < ‖(toWeakSpace ℝ CubeFunctions).symm y + r • u -
      (toWeakSpace ℝ CubeFunctions).symm y‖
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    dsimp [r]
    rw [div_mul_cancel₀ _ hu.ne']
    linarith [le_abs_self B]

theorem cubeSimultaneous209608 (n : ℕ) (v : Fin n → CubeFunctions) :
    ∃ L : CubeFunctions →L[ℝ] ℝ, ‖L‖ ≤ 1 ∧
      ∀ i, (1 / 4 : ℝ)^n * ‖v i‖ ≤ |L (v i)| := by
  induction n with
  | zero =>
    have hzero : ‖(0 : CubeFunctions →L[ℝ] ℝ)‖ = 0 := ContinuousLinearMap.opNorm_zero
    exact ⟨0, hzero.le.trans zero_le_one, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨L, hL, hLv⟩ := ih (fun i => v i.succ)
    have hex : ∃ M : CubeFunctions →L[ℝ] ℝ, ‖M‖ = 1 ∧ M (v 0) = ‖v 0‖ :=
      exists_dual_vector' ℝ (v 0)
    obtain ⟨M, hM, hMv⟩ := hex
    let d : ℝ := (1 / 4)^n
    let s : ℝ := d / 4
    have hd : 0 ≤ d := by dsimp [d]; positivity
    have hd1 : d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hs : 0 ≤ s := div_nonneg hd (by norm_num)
    let c : ℝ := if 0 ≤ L (v 0) then s else -s
    have hc : |c| = s := by
      dsimp [c]
      split <;> simp [abs_of_nonneg hs]
    have hpow : (1 / 4 : ℝ)^(n + 1) = s := by simp [pow_succ, s, d, div_eq_mul_inv]
    refine ⟨(1 / 2 : ℝ) • L + c • M, ?_, ?_⟩
    · refine (ContinuousLinearMap.opNorm_add_le ((1 / 2 : ℝ) • L) (c • M)).trans ?_
      refine (add_le_add (cubeDualSmulLe209608 (1 / 2) L) (cubeDualSmulLe209608 c M)).trans ?_
      rw [hc, hM]
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have hh := mul_le_mul_of_nonneg_left hL (by norm_num : (0 : ℝ) ≤ 1 / 2)
      dsimp [s]
      linarith
    · intro i
      rw [hpow]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
      refine Fin.cases ?_ (fun j => ?_) i
      · change s * ‖v 0‖ ≤ |1 / 2 * L (v 0) + c * M (v 0)|
        change M (v 0) = ‖v 0‖ at hMv
        rw [hMv]
        dsimp [c]
        split
        · apply le_trans _ (le_abs_self _)
          linarith
        · apply le_trans _ (neg_le_abs _)
          linarith
      · have hb : |M (v j.succ)| ≤ ‖v j.succ‖ := by
          simpa [Real.norm_eq_abs, hM] using M.le_opNorm (v j.succ)
        have hterm := mul_le_mul_of_nonneg_left hb hs
        have htri := abs_sub (1 / 2 * L (v j.succ) + c * M (v j.succ))
          (c * M (v j.succ))
        rw [add_sub_cancel_right, abs_mul, abs_mul, hc,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at htri
        have hprev : d * ‖v j.succ‖ ≤ |L (v j.succ)| := hLv j
        have heq : d * ‖v j.succ‖ = 4 * (s * ‖v j.succ‖) := by dsimp [s]; ring
        rw [heq] at hprev
        linarith

theorem cubeSamples209608
    (F : CubeFunctions → CubeFunctions)
    (hF : ∀ L : CubeFunctions →L[ℝ] ℝ,
      @Continuous CubeFunctions ℝ pointwiseTopology inferInstance (fun g => L (F g)))
    (δ B : ℝ) (hB : 0 ≤ B)
    (hCyl : ∀ t : Finset HilbertCube, ∃ g : CubeFunctions,
      (∀ x ∈ t, |g x| < δ) ∧ B < ‖F g - F 0‖) :
    ∀ n : ℕ, ∃ (g : Fin n → CubeFunctions) (t : Fin n → Finset HilbertCube),
      (∀ i h, (∀ x ∈ t i, h x = g i x) → B < ‖F h - F 0‖) ∧
      Pairwise (fun i j => Disjoint
        {x | x ∈ t i ∧ δ ≤ |g i x|} {x | x ∈ t j ∧ δ ≤ |g j x|}) := by
  classical
  have hw (g : CubeFunctions) (hg : B < ‖F g - F 0‖) :
      ∃ s : Finset HilbertCube,
        ∀ h : CubeFunctions, (∀ x ∈ s, h x = g x) → B < ‖F h - F 0‖ := by
    obtain ⟨L, hL, hLg⟩ := exists_dual_vector ℝ (F g - F 0) (hB.trans_lt hg).ne'
    change L (F g - F 0) = ‖F g - F 0‖ at hLg
    have hui : @Continuous CubeFunctions ℝ pointwiseTopology inferInstance
        (fun h => L (F h - F 0)) := by
      let : TopologicalSpace CubeFunctions := pointwiseTopology
      simpa only [map_sub] using (hF L).fun_sub continuous_const
    have hs : {h : CubeFunctions | B < L (F h - F 0)} ∈
        @nhds CubeFunctions pointwiseTopology g :=
      (@Continuous.tendsto _ _ pointwiseTopology _ _ hui g) (Ioi_mem_nhds (hLg ▸ hg))
    obtain ⟨t, ht⟩ := cubeFiniteFiber209608 (fun f : CubeFunctions => (f : HilbertCube → ℝ)) hs
    refine ⟨t, fun h hh => (show B < L (F h - F 0) from ht h hh).trans_le ?_⟩
    have hhL := L.le_opNorm (F h - F 0)
    rw [hL, one_mul, Real.norm_eq_abs] at hhL
    exact (le_abs_self _).trans hhL
  intro n
  induction n with
  | zero => exact ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨g, t, hgt, hd⟩ := ih
    obtain ⟨f, hf, hfB⟩ := hCyl (Finset.univ.biUnion t)
    obtain ⟨s, hs⟩ := hw f hfB
    refine ⟨Fin.cons f g, Fin.cons s t, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hs
      · simpa using hgt i
    · have hnew (j : Fin n) : Disjoint {x | x ∈ s ∧ δ ≤ |f x|}
          {x | x ∈ t j ∧ δ ≤ |g j x|} := by
        apply Set.disjoint_left.mpr
        intro x hx hxj
        exact (not_lt_of_ge hx.2) (hf x (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hxj.1⟩))
      intro i j
      refine Fin.cases ?_ (fun i => ?_) i
      · refine Fin.cases ?_ (fun j => ?_) j
        · exact fun h => (h rfl).elim
        · intro _
          simpa using hnew j
      · refine Fin.cases ?_ (fun j => ?_) j
        · intro _
          simpa using (hnew i).symm
        · intro hij
          simpa using hd (fun h => hij (congrArg Fin.succ h))

theorem cubeRealize209608 {n : ℕ} (g : Fin n → CubeFunctions)
    (t : Fin n → Finset HilbertCube) {δ : ℝ} (hδ : 0 < δ)
    (hd : Pairwise (fun i j => Disjoint
      {x | x ∈ t i ∧ δ ≤ |g i x|} {x | x ∈ t j ∧ δ ≤ |g j x|})) :
    ∃ h : Fin n → CubeFunctions, (∀ i x, x ∈ t i → h i x = g i x) ∧
      Pairwise (fun i j => Disjoint {x | δ < |h i x|} {x | δ < |h j x|}) := by
  classical
  let T (i : Fin n) : Set HilbertCube := {x | x ∈ t i ∧ δ ≤ |g i x|}
  have hclosed (i : Fin n) : IsClosed (T i) :=
    ((t i).finite_toSet.subset (fun _ hx => hx.1)).isClosed
  have hex (i : Fin n) : ∃ b : CubeFunctions, Set.EqOn b 0 (⋃ j ∈ ({i} : Set (Fin n))ᶜ, T j) ∧
      Set.EqOn b 1 (T i) ∧ ∀ x, b x ∈ Set.Icc 0 1 := by
    apply exists_continuous_zero_one_of_isClosed _ (hclosed i) _
    · have hU : (⋃ j ∈ ({i} : Set (Fin n))ᶜ, T j) =
          ⋃ j : ↥(({i} : Set (Fin n))ᶜ), T j.1 := by
        ext x
        constructor
        · intro hx
          obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp hx
          exact Set.mem_iUnion.mpr ⟨⟨j, hj⟩, hxj⟩
        · intro hx
          obtain ⟨⟨j, hj⟩, hxj⟩ := Set.mem_iUnion.mp hx
          exact Set.mem_iUnion₂.mpr ⟨j, hj, hxj⟩
      rw [hU]
      exact isClosed_iUnion_of_finite fun j => hclosed j.1
    · apply Set.disjoint_left.mpr
      intro x hx hxi
      obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp hx
      exact Set.disjoint_left.mp (hd (by simpa using hj : j ≠ i)) hxj hxi
  choose b hb0 hb1 hb using hex
  -- The weights equal one at the prescribed large values and have disjoint nonzero sets.
  let w (i : Fin n) : CubeFunctions :=
    ⟨fun x => max (2 * b i x - ∑ j : Fin n, b j x) 0,
      ((continuous_const.mul (b i).continuous).sub
        (continuous_finsetSum _ fun j _ => (b j).continuous)).max continuous_const⟩
  have hw (i : Fin n) {x : HilbertCube} (hx : x ∈ T i) : w i x = 1 := by
    have hi : b i x = 1 := hb1 i hx
    have hsum : ∑ j : Fin n, b j x = 1 := by
      rw [Finset.sum_eq_single i (fun j _ hj => hb0 j (Set.mem_iUnion₂.mpr
        ⟨i, by simpa [ne_comm] using hj, hx⟩)) (fun hi => (hi (Finset.mem_univ i)).elim), hi]
    change max (2 * b i x - ∑ j : Fin n, b j x) 0 = 1
    rw [hsum, hi]
    norm_num
  have hwdisj (i j : Fin n) (hij : i ≠ j) (x : HilbertCube) :
      w i x = 0 ∨ w j x = 0 := by
    have hsum : b i x + b j x ≤ ∑ k : Fin n, b k x := by
      have hh := Finset.sum_le_sum_of_subset_of_nonneg
        (show ({i, j} : Finset (Fin n)) ⊆ Finset.univ from Finset.subset_univ _)
        (f := fun k => b k x) (fun k _ _ => (hb k x).1)
      simpa [hij] using hh
    change max (2 * b i x - _) 0 = 0 ∨ max (2 * b j x - _) 0 = 0
    by_cases h : 2 * b i x ≤ ∑ k : Fin n, b k x
    · exact Or.inl (max_eq_right (sub_nonpos.mpr h))
    · exact Or.inr (max_eq_right (sub_nonpos.mpr (by linarith)))
  let c (i : Fin n) : CubeFunctions :=
    ⟨fun x => min (max (g i x) (-δ)) (δ),
      ((g i).continuous.max continuous_const).min continuous_const⟩
  have hc (i : Fin n) (x : HilbertCube) : |c i x| ≤ δ := by
    change |min (max (g i x) (-δ)) (δ)| ≤ δ
    exact abs_le.mpr ⟨le_min (by simpa using le_max_right (g i x) (-δ))
      (by linarith), min_le_right _ _⟩
  let h (i : Fin n) : CubeFunctions := c i + w i * (g i - c i)
  refine ⟨h, ?_, ?_⟩
  · intro i x hx
    by_cases hlarge : δ ≤ |g i x|
    · simp [h, ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.sub_apply,
        hw i (show x ∈ T i from ⟨hx, hlarge⟩)]
    · have hsmall := abs_lt.mp (lt_of_not_ge hlarge)
      have hcx : c i x = g i x := by
        change min (max (g i x) (-δ)) δ = g i x
        rw [max_eq_left hsmall.1.le, min_eq_left hsmall.2.le]
      simp [h, ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.sub_apply, hcx]
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    rcases hwdisj i j hij x with hi | hj
    · have hh : h i x = c i x := by simp [h, ContinuousMap.add_apply, ContinuousMap.mul_apply, hi]
      exact (not_lt_of_ge ((hh ▸ hc i x) : |h i x| ≤ δ)) hxi
    · have hh : h j x = c j x := by simp [h, ContinuousMap.add_apply, ContinuousMap.mul_apply, hj]
      exact (not_lt_of_ge ((hh ▸ hc j x) : |h j x| ≤ δ)) hxj

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_209608.main) := by
  classical
  rintro ⟨e⟩
  let F : CubeFunctions → CubeFunctions := fun g =>
    (toWeakSpace ℝ CubeFunctions).symm (e g)
  have hF (L : CubeFunctions →L[ℝ] ℝ) :
      @Continuous CubeFunctions ℝ pointwiseTopology inferInstance (fun g => L (F g)) := by
    change @Continuous CubeFunctions ℝ pointwiseTopology _ (fun g => L (e g))
    exact @Continuous.comp CubeFunctions (WeakSpace ℝ CubeFunctions) ℝ pointwiseTopology
      _ _ _ _ (OMA.cubeWeak209608_eval L) (@Homeomorph.continuous _ _ pointwiseTopology _ e)
  obtain ⟨k, δ, C, hδ, hC, hbound⟩ := OMA.cubeUniform209608 F hF
  let a : ℝ := (1 / 4) ^ (k + 1)
  have ha : 0 < a := by dsimp [a]; positivity
  let B : ℝ := C / a
  have hB : 0 ≤ B := div_nonneg hC.le ha.le
  have hhalf : 0 < δ / 2 := by positivity
  have hCyl (t : Finset HilbertCube) : ∃ g : CubeFunctions,
      (∀ x ∈ t, |g x| < δ / 2) ∧ B < ‖F g - F 0‖ := by
    let : TopologicalSpace CubeFunctions := pointwiseTopology
    have hmem : {g : CubeFunctions | ∀ x ∈ t, |g x| < δ / 2} ∈ 𝓝 (0 : CubeFunctions) := by
      induction t using Finset.induction_on with
      | empty => simp
      | insert x t _ ih =>
        have hx : {g : CubeFunctions | |g x| < δ / 2} ∈ 𝓝 (0 : CubeFunctions) :=
          (OMA.cubePointEval209608 x).abs.tendsto 0 (Iio_mem_nhds (by simpa using hhalf : |(0 : CubeFunctions) x| < δ / 2))
        simpa [Set.ofPred_and, Finset.forall_mem_insert] using inter_mem hx ih
    have hpre := (@Homeomorph.continuous_symm _ _ pointwiseTopology _ e).tendsto (e 0)
    have hs : {y : WeakSpace ℝ CubeFunctions | ∀ x ∈ t, |e.symm y x| < δ / 2} ∈ 𝓝 (e 0) :=
      hpre (by simpa only [Homeomorph.symm_apply_apply] using hmem)
    obtain ⟨z, hz, hzB⟩ := OMA.cubeWeakUnbounded209608 hs B
    refine ⟨e.symm z, hz, ?_⟩
    simpa only [F, Homeomorph.apply_symm_apply] using hzB
  obtain ⟨g, t, hg, hd⟩ := OMA.cubeSamples209608 F hF (δ / 2) B hB hCyl (k + 1)
  obtain ⟨h, hht, hdisj⟩ := OMA.cubeRealize209608 g t hhalf hd
  obtain ⟨L, hL, hLv⟩ := OMA.cubeSimultaneous209608 (k + 1) (fun i => F (h i) - F 0)
  obtain ⟨s, hs⟩ := hbound L hL
  have hex (i : Fin (k + 1)) : ∃ j : Fin k, δ ≤ |h i (s j)| := by
    by_contra! hsmall
    have hh := hs (h i) hsmall
    have hi : C < |L (F (h i) - F 0)| := by
      have hnorm := (div_lt_iff₀ ha).mp (hg i (h i) (hht i))
      exact (by simpa [mul_comm] using hnorm : C < a * ‖F (h i) - F 0‖).trans_le (hLv i)
    exact hi.not_ge hh
  choose j hj using hex
  have hinj : Function.Injective j := by
    intro i i' heq
    by_contra hne
    have hi : δ / 2 < |h i (s (j i))| := (by linarith : δ / 2 < δ).trans_le (hj i)
    have hi' : δ / 2 < |h i' (s (j i))| := by
      rw [heq]
      exact (by linarith : δ / 2 < δ).trans_le (hj i')
    exact Set.disjoint_left.mp (hdisj hne) hi hi'
  have hcard := Fintype.card_le_of_injective j hinj
  simp at hcard
