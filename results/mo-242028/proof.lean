import OMAStatements.S_mo_242028

open OMA.S_mo_242028
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

noncomputable section

abbrev mo242028Plane := E 2

def mo242028Axis (i : Fin 2) : mo242028Plane := EuclideanSpace.single i 1

-- The rotation is orthogonal to its input and has trace zero.
def mo242028Rot : mo242028Plane →L[ℝ] mo242028Plane :=
  ((innerSL ℝ) (mo242028Axis 0)).smulRight (mo242028Axis 1) -
    ((innerSL ℝ) (mo242028Axis 1)).smulRight (mo242028Axis 0)

def mo242028Bump : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

def mo242028Field (x : mo242028Plane) : mo242028Plane :=
  mo242028Bump (‖x‖ ^ 2) • mo242028Rot x

theorem mo242028Axis_norm (i : Fin 2) : ‖mo242028Axis i‖ = 1 := by
  simp [mo242028Axis]

theorem mo242028Axis_inner (i j : Fin 2) :
    ⟪mo242028Axis i, mo242028Axis j⟫ = if i = j then 1 else 0 := by
  simp [mo242028Axis, EuclideanSpace.inner_single_left]

theorem mo242028Field_smooth : ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) mo242028Field := by
  exact (mo242028Bump.contDiff.comp (contDiff_id.norm_sq (𝕜 := ℝ))).smul mo242028Rot.contDiff

theorem mo242028Field_tsupport : tsupport mo242028Field ⊆ Metric.closedBall 0 2 := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  have hb : (‖x‖ ^ 2 : ℝ) ∈ Function.support mo242028Bump := by
    change mo242028Bump (‖x‖ ^ 2) ≠ 0
    intro hz
    exact hx (by simp [mo242028Field, hz])
  rw [mo242028Bump.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hb
  rw [Metric.mem_closedBall, dist_zero_right]
  change ‖x‖ ^ 2 < 2 at hb
  nlinarith [norm_nonneg x]

theorem mo242028Field_compact : HasCompactSupport mo242028Field :=
  (isCompact_closedBall (0 : mo242028Plane) 2).of_isClosed_subset isClosed_closure mo242028Field_tsupport

theorem mo242028Field_ne : mo242028Field (mo242028Axis 0) ≠ 0 := by
  have hb : mo242028Bump (‖mo242028Axis 0‖ ^ 2) = 1 := by
    apply mo242028Bump.one_of_mem_closedBall
    rw [mo242028Axis_norm]
    norm_num [Metric.mem_closedBall, mo242028Bump, Real.dist_eq]
  have hi : (0 : Fin 2) ≠ 1 := by decide
  have haxis : mo242028Axis 1 ≠ 0 := norm_ne_zero_iff.mp (by rw [mo242028Axis_norm]; norm_num)
  simpa only [mo242028Field, hb, one_smul, mo242028Rot, sub_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, mo242028Axis_inner,
    eq_self, if_true, if_neg (Ne.symm hi), zero_smul, sub_zero] using haxis

theorem mo242028Field_trace (x : mo242028Plane) :
    LinearMap.trace ℝ mo242028Plane (fderiv ℝ mo242028Field x).toLinearMap = 0 := by
  have hnorm := (hasFDerivAt_id x).norm_sq
  have hb := (mo242028Bump.contDiff (n := ⊤)).differentiable (by simp)
  have hd := (hb _).hasFDerivAt.comp x hnorm
  have h := hd.smul (mo242028Rot.hasFDerivAt (x := x))
  rw [show fderiv ℝ mo242028Field x = _ from h.fderiv]
  simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
    map_add, map_smul]
  rw [show ∀ (l : mo242028Plane →L[ℝ] ℝ) (v : mo242028Plane),
    (l.smulRight v).toLinearMap = l.toLinearMap.smulRight v from fun _ _ => rfl,
    LinearMap.trace_smulRight]
  have hr : LinearMap.trace ℝ mo242028Plane mo242028Rot.toLinearMap = 0 := by
    have hi : (0 : Fin 2) ≠ 1 := by decide
    simp [mo242028Rot, LinearMap.trace_smulRight, mo242028Axis_inner, hi, Ne.symm hi]
  have hx : ⟪x, mo242028Rot x⟫ = 0 := by
    simp only [mo242028Rot, sub_apply, ContinuousLinearMap.smulRight_apply,
      inner_sub_right, real_inner_smul_right, innerSL_apply_apply]
    rw [real_inner_comm x (mo242028Axis 1), real_inner_comm x (mo242028Axis 0)]
    ring
  simp [hr, hx]

def mo242028Center (m : ℕ) : mo242028Plane := (5 * (m : ℝ)) • mo242028Axis 0

def mo242028Translate (m : ℕ) (x : mo242028Plane) : mo242028Plane :=
  mo242028Field (x - mo242028Center m)

theorem mo242028Translate_deriv (m : ℕ) (x : mo242028Plane) :
    fderiv ℝ (mo242028Translate m) x = fderiv ℝ mo242028Field (x - mo242028Center m) := by
  have hf := (mo242028Field_smooth.differentiable (by simp) (x - mo242028Center m)).hasFDerivAt
  have ht := (hasFDerivAt_id (𝕜 := ℝ) x).sub_const (mo242028Center m)
  unfold mo242028Translate
  simpa [Function.comp_def] using (hf.comp x ht).fderiv

theorem mo242028Translate_support (m : ℕ) :
    tsupport (mo242028Translate m) ⊆ Metric.closedBall (mo242028Center m) 2 := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  have h := mo242028Field_tsupport (subset_closure (show x - mo242028Center m ∈
    Function.support mo242028Field from hx))
  simpa only [Metric.mem_closedBall, dist_zero_right, dist_eq_norm x (mo242028Center m)] using h

theorem mo242028Translate_test (m : ℕ) :
    IsTestField (Set.univ : Set mo242028Plane) (mo242028Translate m) := by
  refine ⟨mo242028Field_smooth.comp (contDiff_id.sub contDiff_const), ?_, Set.subset_univ _, ?_⟩
  · exact (isCompact_closedBall (mo242028Center m) 2).of_isClosed_subset isClosed_closure
      (mo242028Translate_support m)
  · intro x
    rw [mo242028Translate_deriv]
    exact mo242028Field_trace _

theorem mo242028Center_far {i j : ℕ} (h : i ≠ j) :
    4 < dist (mo242028Center i) (mo242028Center j) := by
  rw [dist_eq_norm, mo242028Center, mo242028Center, ← sub_smul, norm_smul,
    mo242028Axis_norm, mul_one, Real.norm_eq_abs]
  rcases lt_or_gt_of_ne h with hij | hij
  · have hh : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hh : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hij
    rw [abs_of_nonneg (by linarith)]
    linarith

theorem mo242028Ball_disjoint {i j : ℕ} (h : i ≠ j) {x : mo242028Plane}
    (hi : x ∈ Metric.closedBall (mo242028Center i) 2)
    (hj : x ∈ Metric.closedBall (mo242028Center j) 2) : False := by
  have hdist := dist_triangle_left (mo242028Center i) (mo242028Center j) x
  have hsum : dist x (mo242028Center i) + dist x (mo242028Center j) ≤ 2 + 2 :=
    add_le_add (Metric.mem_closedBall.mp hi) (Metric.mem_closedBall.mp hj)
  exact (not_le_of_gt (mo242028Center_far h)) (hdist.trans (by norm_num at hsum ⊢; exact hsum))
theorem mo242028AeSum {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} (s : Finset ℕ) {f : ℕ → X → F} {u : ℕ → Lp F 2 μ}
    (hu : ∀ i, (u i : X → F) =ᵐ[μ] f i) :
    ((∑ i ∈ s, u i : Lp F 2 μ) : X → F) =ᵐ[μ] fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero F 2 μ
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (u i) (∑ j ∈ s, u j), hu i, ih] with x h₁ h₂ h₃
    simpa only [Pi.add_apply, h₂, h₃] using h₁

-- Use real-valued pointwise norms to apply orthogonality also to the derivative component.
theorem mo242028SumSq {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} (s : Finset ℕ) {f : ℕ → X → F} (hf : ∀ i, MemLp (f i) 2 μ)
    (hdisj : ∀ i j, i ≠ j → ∀ x, f i x = 0 ∨ f j x = 0) :
    ‖∑ i ∈ s, (hf i).toLp (f i)‖ ^ 2 ≤ ∑ i ∈ s, ‖(hf i).toLp (f i)‖ ^ 2 := by
  classical
  let u (i : ℕ) : Lp F 2 μ := (hf i).toLp (f i)
  let v (i : ℕ) : Lp ℝ 2 μ := (hf i).norm.toLp (fun x => ‖f i x‖)
  have hu (i : ℕ) : (u i : X → F) =ᵐ[μ] f i := (hf i).coeFn_toLp
  have hv (i : ℕ) : (v i : X → ℝ) =ᵐ[μ] fun x => ‖f i x‖ := (hf i).norm.coeFn_toLp
  have hnorm (i : ℕ) : ‖v i‖ = ‖u i‖ := by
    have heq : ∀ᵐ x ∂μ, ‖v i x‖ = ‖u i x‖ := by
      filter_upwards [hu i, hv i] with x hx hy
      simp [hx, hy]
    exact le_antisymm (Lp.norm_le_norm_of_ae_le (heq.mono fun _ h => h.le))
      (Lp.norm_le_norm_of_ae_le (heq.mono fun _ h => h.ge))
  have horth (i j : ℕ) (hij : i ≠ j) : ⟪v i, v j⟫ = 0 := by
    rw [L2.inner_def]
    calc
      _ = ∫ _ : X, (0 : ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hv i, hv j] with x hx hy
        rcases hdisj i j hij x with h | h <;> simp [hx, hy, h]
      _ = 0 := integral_zero _ _
  have hsum : ‖∑ i ∈ s, u i‖ ≤ ‖∑ i ∈ s, v i‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [mo242028AeSum s hu, mo242028AeSum s hv] with x hx hy
    rw [hx, hy, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    exact norm_sum_le _ _
  calc
    ‖∑ i ∈ s, u i‖ ^ 2 ≤ ‖∑ i ∈ s, v i‖ ^ 2 := by gcongr
    _ = ⟪∑ i ∈ s, v i, ∑ i ∈ s, v i⟫ := (real_inner_self_eq_norm_sq _).symm
    _ = ∑ i ∈ s, ‖u i‖ ^ 2 := by
      rw [sum_inner]
      apply Finset.sum_congr rfl
      intro i hi
      rw [inner_sum, Finset.sum_eq_single i, real_inner_self_eq_norm_sq, hnorm]
      · intro j _ hj
        exact horth i j (Ne.symm hj)
      · exact fun h => (h hi).elim

-- A functional bounded below on too many terms would grow linearly on their sum.
theorem mo242028WeakUpper {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : ℕ → F) (C : ℝ) (hC : 0 ≤ C)
    (hu : ∀ s : Finset ℕ, ‖∑ i ∈ s, u i‖ ^ 2 ≤ (s.card : ℝ) * C)
    (l : F →L[ℝ] ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, l (u i) < ε := by
  let B : Set ℕ := {i | ε ≤ l (u i)}
  have hfin : B.Finite := by
    by_contra hb
    obtain ⟨N, hN⟩ := exists_nat_gt (‖l‖ ^ 2 * C / ε ^ 2)
    obtain ⟨s, hs, hcard⟩ := (show B.Infinite from hb).exists_subset_card_eq N
    have hsum : (N : ℝ) * ε ≤ l (∑ i ∈ s, u i) := by
      rw [map_sum, ← hcard]
      calc
        (s.card : ℝ) * ε = ∑ _ ∈ s, ε := by simp
        _ ≤ ∑ i ∈ s, l (u i) := Finset.sum_le_sum fun i hi => hs hi
    have hop : (N : ℝ) * ε ≤ ‖l‖ * ‖∑ i ∈ s, u i‖ := by
      apply hsum.trans
      exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using l.le_opNorm (∑ i ∈ s, u i))
    have hquad : (N : ℝ) * ((N : ℝ) * ε ^ 2) ≤ (N : ℝ) * (‖l‖ ^ 2 * C) := calc
      _ = ((N : ℝ) * ε) ^ 2 := by ring
      _ ≤ (‖l‖ * ‖∑ i ∈ s, u i‖) ^ 2 := by gcongr
      _ = ‖l‖ ^ 2 * ‖∑ i ∈ s, u i‖ ^ 2 := by ring
      _ ≤ ‖l‖ ^ 2 * ((N : ℝ) * C) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        simpa only [hcard] using hu s
      _ = _ := by ring
    have hnpos : 0 < (N : ℝ) := (div_nonneg (mul_nonneg (sq_nonneg _) hC) (sq_nonneg _)).trans_lt hN
    have hlt : ‖l‖ ^ 2 * C < (N : ℝ) * ε ^ 2 := (div_lt_iff₀ (by positivity)).mp hN
    exact (not_lt_of_ge hquad) (mul_lt_mul_of_pos_left hlt hnpos)
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine eventually_atTop.2 ⟨N + 1, fun i hi => lt_of_not_ge ?_⟩
  intro hi'
  have hle : i ≤ N := hN hi'
  omega

theorem mo242028Weak {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : ℕ → F) (C : ℝ) (hC : 0 ≤ C)
    (hu : ∀ s : Finset ℕ, ‖∑ i ∈ s, u i‖ ^ 2 ≤ (s.card : ℝ) * C)
    (l : F →L[ℝ] ℝ) : Tendsto (fun i => l (u i)) atTop (𝓝 (l 0)) := by
  rw [map_zero, Metric.tendsto_atTop]
  intro ε hε
  have hp := mo242028WeakUpper u C hC hu l hε
  have hm := mo242028WeakUpper u C hC hu (-l) hε
  apply eventually_atTop.mp
  filter_upwards [hp, hm] with i hi hj
  rw [Real.dist_eq, sub_zero, abs_lt]
  exact ⟨neg_lt.mp hj, hi⟩

abbrev mo242028Omega : Set mo242028Plane := Set.univ

theorem mo242028Field_mem (m : ℕ) :
    MemLp (mo242028Translate m) 2 (volume.restrict mo242028Omega) :=
  (mo242028Translate_test m).1.continuous.memLp_of_hasCompactSupport
    (mo242028Translate_test m).2.1

theorem mo242028Deriv_mem (m : ℕ) :
    MemLp (fderiv ℝ (mo242028Translate m)) 2 (volume.restrict mo242028Omega) :=
  ((mo242028Translate_test m).1.continuous_fderiv (by simp)).memLp_of_hasCompactSupport
    ((mo242028Translate_test m).2.1.fderiv ℝ)

def mo242028FieldLp (m : ℕ) : FieldL2 mo242028Omega :=
  (mo242028Field_mem m).toLp _

def mo242028DerivLp (m : ℕ) : DerivativeL2 mo242028Omega :=
  (mo242028Deriv_mem m).toLp _

theorem mo242028Graph (m : ℕ) :
    (mo242028FieldLp m, mo242028DerivLp m) ∈ testGraphs mo242028Omega :=
  ⟨_, mo242028Translate_test m, (mo242028Field_mem m).coeFn_toLp, (mo242028Deriv_mem m).coeFn_toLp⟩

def mo242028Seq (m : ℕ) : V mo242028Omega := by
  have hH : mo242028FieldLp m ∈ H mo242028Omega :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span
      ⟨(mo242028FieldLp m, mo242028DerivLp m), mo242028Graph m, rfl⟩)
  refine ⟨(⟨mo242028FieldLp m, hH⟩, mo242028DerivLp m), ?_⟩
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span (mo242028Graph m))

theorem mo242028Translate_norm {F : Type*} [NormedAddCommGroup F] {f : mo242028Plane → F}
    (hf : Continuous f) (m : ℕ) :
    eLpNorm (fun x => f (x - mo242028Center m)) 2 (volume.restrict mo242028Omega) =
      eLpNorm f 2 (volume.restrict mo242028Omega) := by
  simpa only [Function.comp_def, Measure.restrict_univ] using
    (eLpNorm_comp_measurePreserving (p := 2) hf.aestronglyMeasurable
      (measurePreserving_sub_right volume (mo242028Center m)))

theorem mo242028FieldLp_norm (m : ℕ) : ‖mo242028FieldLp m‖ = ‖mo242028FieldLp 0‖ := by
  simp only [mo242028FieldLp, Lp.norm_toLp]
  unfold mo242028Translate
  rw [mo242028Translate_norm mo242028Field_smooth.continuous m,
    mo242028Translate_norm mo242028Field_smooth.continuous 0]

theorem mo242028DerivLp_norm (m : ℕ) : ‖mo242028DerivLp m‖ = ‖mo242028DerivLp 0‖ := by
  simp only [mo242028DerivLp, Lp.norm_toLp]
  simp_rw [show ∀ m, fderiv ℝ (mo242028Translate m) =
    (fun x => fderiv ℝ mo242028Field (x - mo242028Center m)) from
    fun m => funext (mo242028Translate_deriv m)]
  have h := mo242028Field_smooth.continuous_fderiv (by simp)
  rw [mo242028Translate_norm h m, mo242028Translate_norm h 0]

theorem mo242028Norm_pos : 0 < ‖mo242028FieldLp 0‖ := by
  apply norm_pos_iff.mpr
  intro hz
  have h := (mo242028Field_mem 0).coeFn_toLp
  change (mo242028FieldLp 0 : mo242028Plane → mo242028Plane) =ᵐ[_] mo242028Translate 0 at h
  rw [hz] at h
  have hzero := (Lp.coeFn_zero mo242028Plane 2 (volume.restrict mo242028Omega)).symm.trans h
  rw [Measure.restrict_univ] at hzero
  have heq := Measure.eq_of_ae_eq hzero continuous_zero (mo242028Translate_test 0).1.continuous
  have he := congrFun heq (mo242028Axis 0)
  exact mo242028Field_ne (by simpa [mo242028Translate, mo242028Center] using he.symm)

theorem mo242028Disjoint (i j : ℕ) (hij : i ≠ j) (x : mo242028Plane) :
    x ∉ Metric.closedBall (mo242028Center i) 2 ∨
      x ∉ Metric.closedBall (mo242028Center j) 2 := by
  by_cases hx : x ∈ Metric.closedBall (mo242028Center i) 2
  · exact Or.inr fun hy => mo242028Ball_disjoint hij hx hy
  · exact Or.inl hx

theorem mo242028Field_sum (s : Finset ℕ) :
    ‖∑ i ∈ s, mo242028FieldLp i‖ ^ 2 ≤ (s.card : ℝ) * ‖mo242028FieldLp 0‖ ^ 2 := by
  have h := mo242028SumSq s mo242028Field_mem (fun i j hij x =>
    (mo242028Disjoint i j hij x).imp
      (fun hi => by
        by_contra hn
        exact hi (mo242028Translate_support i (subset_closure hn)))
      (fun hj => by
        by_contra hn
        exact hj (mo242028Translate_support j (subset_closure hn))))
  change ‖∑ i ∈ s, mo242028FieldLp i‖ ^ 2 ≤ ∑ i ∈ s, ‖mo242028FieldLp i‖ ^ 2 at h
  simpa only [mo242028FieldLp_norm, Finset.sum_const, nsmul_eq_mul] using h

theorem mo242028Deriv_sum (s : Finset ℕ) :
    ‖∑ i ∈ s, mo242028DerivLp i‖ ^ 2 ≤ (s.card : ℝ) * ‖mo242028DerivLp 0‖ ^ 2 := by
  have h := mo242028SumSq s mo242028Deriv_mem (fun i j hij x =>
    (mo242028Disjoint i j hij x).imp
      (fun hi => fderiv_of_notMem_tsupport ℝ fun hn => hi (mo242028Translate_support i hn))
      (fun hj => fderiv_of_notMem_tsupport ℝ fun hn => hj (mo242028Translate_support j hn)))
  change ‖∑ i ∈ s, mo242028DerivLp i‖ ^ 2 ≤ ∑ i ∈ s, ‖mo242028DerivLp i‖ ^ 2 at h
  simpa only [mo242028DerivLp_norm, Finset.sum_const, nsmul_eq_mul] using h

def mo242028Fst : V mo242028Omega →ₗ[ℝ] FieldL2 mo242028Omega :=
  (H mo242028Omega).subtype.comp ((LinearMap.fst ℝ (H mo242028Omega) (DerivativeL2 mo242028Omega)).comp
    (V mo242028Omega).subtype)

def mo242028Snd : V mo242028Omega →ₗ[ℝ] DerivativeL2 mo242028Omega :=
  (LinearMap.snd ℝ (H mo242028Omega) (DerivativeL2 mo242028Omega)).comp (V mo242028Omega).subtype

set_option maxHeartbeats 600000 in
theorem mo242028Seq_bound (s : Finset ℕ) :
    ‖∑ i ∈ s, mo242028Seq i‖ ^ 2 ≤
      (s.card : ℝ) * (‖mo242028FieldLp 0‖ ^ 2 + ‖mo242028DerivLp 0‖ ^ 2) := by
  have h : ‖∑ i ∈ s, mo242028Seq i‖ =
      max ‖∑ i ∈ s, mo242028FieldLp i‖ ‖∑ i ∈ s, mo242028DerivLp i‖ := by
    calc
      _ = max ‖mo242028Fst (∑ i ∈ s, mo242028Seq i)‖ ‖mo242028Snd (∑ i ∈ s, mo242028Seq i)‖ := rfl
      _ = max ‖∑ i ∈ s, mo242028Fst (mo242028Seq i)‖ ‖∑ i ∈ s, mo242028Snd (mo242028Seq i)‖ :=
        congrArg₂ (fun a b => max ‖a‖ ‖b‖)
          (map_sum mo242028Fst mo242028Seq s) (map_sum mo242028Snd mo242028Seq s)
      _ = _ := rfl
  rw [h, max_def, mul_add]
  split
  · exact (mo242028Deriv_sum s).trans (le_add_of_nonneg_left (by positivity))
  · exact (mo242028Field_sum s).trans (le_add_of_nonneg_right (by positivity))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_242028.main) := by
  intro h
  have hfront : HasContDiffFrontier mo242028Omega 2 := by
    intro x hx
    simp [mo242028Omega] at hx
  have hweak (l : V mo242028Omega →L[ℝ] ℝ) :
      Tendsto (fun m => l (mo242028Seq m)) atTop (𝓝 (l 0)) :=
    @mo242028Weak (V mo242028Omega) inferInstance (V mo242028Omega).normedSpace
      mo242028Seq _ (by positivity) mo242028Seq_bound l
  obtain ⟨s, _, hs⟩ := h 2 mo242028Omega 2 isOpen_univ (le_refl 2) hfront mo242028Seq 0 hweak
  change Tendsto (fun m => (mo242028Seq (s m)).1.1) atTop (𝓝 (0 : H mo242028Omega)) at hs
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hs ‖mo242028FieldLp 0‖ mo242028Norm_pos
  have hlt := hN N le_rfl
  rw [dist_zero_right] at hlt
  change ‖mo242028FieldLp (s N)‖ < ‖mo242028FieldLp 0‖ at hlt
  rw [mo242028FieldLp_norm] at hlt
  exact (lt_irrefl _) hlt
