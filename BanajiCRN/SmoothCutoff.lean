module

public import BanajiCRN.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Topology.Order.Compact

/-!
# Smooth Boundary-Compatible Cutoffs and General Kinetics Constructors

This module builds smooth cutoff primitives (`theta0`, `boxBump`, `cubicBump`) and verifies
`IsSmoothGeneralRate` for all reaction rate families used in the four-species realization
(Table 2 of `paper.tex`) and the inductive continuation (`n → n + 1`):

* Constant inflows (`isSmoothGeneralRate_const`)
* Linear unary rates (`isSmoothGeneralRate_linear`)
* Mass-action binary rates (`isSmoothGeneralRate_massAction_binary`)
* Saturating outflows `θ₀(xᵢ) (M + e xᵢ)` (`isSmoothGeneralRate_outflow`)
* Boundary-vanishing mixed sinks `θ₀(xᵢ) θ₀(xⱼ) (M + g(xᵢ - L) + c xⱼ)`
  (`isSmoothGeneralRate_mixedSink`)
-/

@[expose] public section

namespace BanajiCRN

open scoped BigOperators

/-! ### Smooth Transition and Cutoff Functions -/

/-- Smooth nondecreasing transition `θ₀ : ℝ → ℝ` vanishing on `(-∞, 0]`, strictly positive on
`(0, ∞)`, and identically `1` on `[1, ∞)`. -/
noncomputable def theta0 (x : ℝ) : ℝ := Real.smoothTransition x

theorem theta0_contDiff : ContDiff ℝ (⊤ : ℕ∞) theta0 :=
  Real.smoothTransition.contDiff

theorem theta0_differentiable : Differentiable ℝ theta0 :=
  theta0_contDiff.differentiable (by decide)

theorem theta0_zero_of_nonpos {x : ℝ} (hx : x ≤ 0) : theta0 x = 0 :=
  Real.smoothTransition.zero_of_nonpos hx

theorem theta0_zero_iff_nonpos {x : ℝ} : theta0 x = 0 ↔ x ≤ 0 :=
  Real.smoothTransition.zero_iff_nonpos

theorem theta0_one_of_one_le {x : ℝ} (hx : 1 ≤ x) : theta0 x = 1 :=
  Real.smoothTransition.one_of_one_le hx

theorem theta0_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < theta0 x :=
  Real.smoothTransition.pos_of_pos hx

theorem theta0_nonneg (x : ℝ) : 0 ≤ theta0 x :=
  Real.smoothTransition.nonneg x

theorem theta0_monotone : Monotone theta0 :=
  Real.smoothTransition.monotone

theorem deriv_theta0_nonneg (x : ℝ) : 0 ≤ deriv theta0 x :=
  theta0_monotone.deriv_nonneg

/-- Smooth compactly supported bump `χ(s)` equal to `1` on `[-4, 4]` and `0` outside `(-5, 5)`. -/
noncomputable def boxBump (s : ℝ) : ℝ :=
  Real.smoothTransition (s + 5) * Real.smoothTransition (5 - s)

theorem boxBump_contDiff : ContDiff ℝ (⊤ : ℕ∞) boxBump :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

theorem boxBump_eq_one {s : ℝ} (hs1 : -4 ≤ s) (hs2 : s ≤ 4) : boxBump s = 1 := by
  simp only [boxBump, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ s + 5),
    Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 5 - s), mul_one]

theorem boxBump_eq_zero_of_abs_ge {s : ℝ} (hs : 5 ≤ |s|) : boxBump s = 0 := by
  rcases le_or_gt 0 s with h0 | h0
  · rw [abs_of_nonneg h0] at hs
    simp only [boxBump, Real.smoothTransition.zero_of_nonpos (by linarith : 5 - s ≤ 0), mul_zero]
  · rw [abs_of_neg h0] at hs
    simp only [boxBump, Real.smoothTransition.zero_of_nonpos (by linarith : s + 5 ≤ 0), zero_mul]

/-- Smooth compactly supported cubic modulation `h(s) = boxBump(s) * s^3`: equals `s^3` on
`[-4, 4]` and `0` outside `(-5, 5)`. -/
noncomputable def cubicBump (s : ℝ) : ℝ := boxBump s * s ^ 3

theorem cubicBump_contDiff : ContDiff ℝ (⊤ : ℕ∞) cubicBump :=
  boxBump_contDiff.mul (contDiff_id.pow 3)

theorem cubicBump_eq_cube {s : ℝ} (hs1 : -4 ≤ s) (hs2 : s ≤ 4) : cubicBump s = s ^ 3 := by
  simp [cubicBump, boxBump_eq_one hs1 hs2]

theorem cubicBump_eq_zero_of_abs_ge {s : ℝ} (hs : 5 ≤ |s|) : cubicBump s = 0 := by
  simp [cubicBump, boxBump_eq_zero_of_abs_ge hs]

theorem deriv_cubicBump_eq_zero_of_abs_gt {s : ℝ} (hs : 5 < |s|) : deriv cubicBump s = 0 := by
  have hev : cubicBump =ᶠ[nhds s] fun _ => (0 : ℝ) := by
    have hopen : IsOpen {t : ℝ | 5 < |t|} := isOpen_lt continuous_const continuous_abs
    filter_upwards [hopen.mem_nhds hs] with t ht
    exact cubicBump_eq_zero_of_abs_ge (le_of_lt ht)
  exact hev.deriv_eq.trans (by simp)

/-- Uniform bound on `|deriv cubicBump s|` over all `s : ℝ`. -/
theorem exists_deriv_cubicBump_bound :
    ∃ M₁ : ℝ, 0 < M₁ ∧ ∀ s : ℝ, |deriv cubicBump s| ≤ M₁ := by
  have hcont : Continuous (deriv cubicBump) :=
    cubicBump_contDiff.continuous_deriv (by decide)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-6 : ℝ) 6) hcont.continuousOn
  refine ⟨max C 1, by positivity, fun s => ?_⟩
  by_cases hs : |s| ≤ 6
  · have hmem : s ∈ Set.Icc (-6 : ℝ) 6 := abs_le.mp hs
    have hle : |deriv cubicBump s| ≤ C := by simpa [Real.norm_eq_abs] using hC s hmem
    exact le_trans hle (le_max_left C 1)
  · push Not at hs
    rw [deriv_cubicBump_eq_zero_of_abs_gt (by linarith), abs_zero]
    positivity

/-! ### Helper Lemma for Coordinate Partial Derivatives -/

/-- Coordinate projection `x ↦ x k` as a continuous linear functional `Vec n →L[ℝ] ℝ`. -/
abbrev projCoord {n : ℕ} (k : Fin n) : Vec n →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k

private theorem hasFDerivAt_comp_proj {n : ℕ} (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (k : Fin n) (x : Vec n) :
    HasFDerivAt (fun y : Vec n => f (y k)) ((deriv f (x k)) • projCoord k) x := by
  have h := (hf (x k)).hasDerivAt.hasFDerivAt.comp x (projCoord k).hasFDerivAt
  have heq : (ContinuousLinearMap.toSpanSingleton ℝ (deriv f (x k))).comp (projCoord k) =
      (deriv f (x k)) • projCoord k := by
    ext v
    simp [mul_comm]
  rw [heq] at h
  exact h

private theorem fderiv_comp_proj_apply {n : ℕ} (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (k : Fin n) (x : Vec n) (j : Fin n) :
    fderiv ℝ (fun y : Vec n => f (y k)) x (Pi.single j 1) =
      if j = k then deriv f (x k) else 0 := by
  rw [(hasFDerivAt_comp_proj f hf k x).fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, Pi.single_apply]
  by_cases h : j = k
  · subst h; simp
  · simp [h, Ne.symm h]

/-! ### `IsSmoothGeneralRate` Constructors -/

/-- Constant positive rate for an inflow reaction (`S = ∅`). -/
theorem isSmoothGeneralRate_const {n : ℕ} (c : ℝ) (hc : 0 < c) :
    IsSmoothGeneralRate (n := n) ∅ (fun _ => c) where
  contDiffOn := contDiffOn_const
  pos _ _ := hc
  dependsOnly _ _ _ _ _ := rfl
  partialPos _ _ _ hj := absurd hj (Finset.notMem_empty _)
  smooth := contDiff_const
  vanishIff _ _ := by simp [hc.ne']
  nonnegOnClosed _ _ := le_of_lt hc

/-- Linear positive rate `c * x k` for a unary reaction (`S = {k}`). -/
theorem isSmoothGeneralRate_linear {n : ℕ} (k : Fin n) (c : ℝ) (hc : 0 < c) :
    IsSmoothGeneralRate (n := n) {k} (fun x => c * x k) where
  contDiffOn := (contDiff_const.mul (projCoord k).contDiff).contDiffOn
  pos x hx := mul_pos hc (hx k)
  dependsOnly x _ y _ hxy := by rw [hxy k (Finset.mem_singleton_self k)]
  partialPos x _ j hj := by
    have hjk : j = k := Finset.mem_singleton.mp hj
    subst hjk
    have hf : HasFDerivAt (fun y : Vec n => c * y j) (c • projCoord j) x :=
      (projCoord j).hasFDerivAt.const_mul c
    rw [hf.fderiv]
    simp [hc]
  smooth := contDiff_const.mul (projCoord k).contDiff
  vanishIff x _ := by simp [hc.ne']
  nonnegOnClosed x hx := mul_nonneg (le_of_lt hc) (hx k)

/-- Mass-action binary rate `c * x i * x j` for distinct reactants `S = {i, j}`. -/
theorem isSmoothGeneralRate_massAction_binary {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (c : ℝ) (hc : 0 < c) :
    IsSmoothGeneralRate (n := n) {i, j} (fun x => c * x i * x j) where
  contDiffOn :=
    ((contDiff_const.mul (projCoord i).contDiff).mul (projCoord j).contDiff).contDiffOn
  pos x hx := mul_pos (mul_pos hc (hx i)) (hx j)
  dependsOnly x _ y _ hxy := by
    rw [hxy i (by simp), hxy j (by simp)]
  partialPos x hx m hm := by
    have h1 : HasFDerivAt (fun y : Vec n => c * y i) (c • projCoord i) x :=
      (projCoord i).hasFDerivAt.const_mul c
    have h2 : HasFDerivAt (fun y : Vec n => y j) (projCoord j) x :=
      (projCoord j).hasFDerivAt
    have hprod : HasFDerivAt (fun y : Vec n => c * y i * y j)
        ((c * x i) • projCoord j + x j • (c • projCoord i)) x :=
      h1.fun_mul h2
    rw [hprod.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    rcases Finset.mem_insert.mp hm with rfl | hm'
    · simp only [Pi.single_eq_same, Pi.single_eq_of_ne hij.symm, mul_zero, mul_one, zero_add]
      exact mul_pos (hx j) hc
    · have hmj : m = j := Finset.mem_singleton.mp hm'
      subst hmj
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne hij, mul_zero, mul_one, add_zero]
      exact mul_pos hc (hx i)
  smooth :=
    (contDiff_const.mul (projCoord i).contDiff).mul (projCoord j).contDiff
  vanishIff x _ := by
    simp only [Finset.mem_insert, Finset.mem_singleton, mul_eq_zero, hc.ne', false_or,
      exists_eq_or_imp, exists_eq_left]
  nonnegOnClosed x hx := mul_nonneg (mul_nonneg (le_of_lt hc) (hx i)) (hx j)

/-- Saturating outflow rate `θ₀(x k) * (M + e * x k)` for `S = {k}` with `M > 0`, `e > 0`. -/
theorem isSmoothGeneralRate_outflow {n : ℕ} (k : Fin n) (M e : ℝ) (hM : 0 < M) (he : 0 < e) :
    IsSmoothGeneralRate (n := n) {k} (fun x => theta0 (x k) * (M + e * x k)) := by
  let f : ℝ → ℝ := fun t => theta0 t * (M + e * t)
  have hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f :=
    theta0_contDiff.mul (contDiff_const.add (contDiff_const.mul contDiff_id))
  have hf_diff : Differentiable ℝ f := hf_smooth.differentiable (by decide)
  have hcomp_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec n => f (x k)) :=
    hf_smooth.comp (projCoord k).contDiff
  refine
    { contDiffOn := (hcomp_smooth.of_le (by simp)).contDiffOn
      pos := fun x hx =>
        mul_pos (theta0_pos_of_pos (hx k)) (by nlinarith [hx k])
      dependsOnly := fun x _ y _ hxy => by
        simp [hxy k (Finset.mem_singleton_self k)]
      partialPos := fun x hx j hj => by
        have hjk : j = k := Finset.mem_singleton.mp hj
        subst hjk
        change 0 < fderiv ℝ (fun y : Vec n => f (y j)) x (Pi.single j 1)
        rw [fderiv_comp_proj_apply f hf_diff j x j, ite_eq_left rfl]
        have hfd : HasDerivAt f
            (deriv theta0 (x j) * (M + e * x j) + theta0 (x j) * e) (x j) := by
          have h1 := (theta0_differentiable (x j)).hasDerivAt
          have h2 : HasDerivAt (fun t : ℝ => M + e * t) e (x j) := by
            simpa using ((hasDerivAt_id (x j)).const_mul e).const_add M
          exact h1.fun_mul h2
        rw [hfd.deriv]
        have h1 : 0 ≤ deriv theta0 (x j) * (M + e * x j) :=
          mul_nonneg (deriv_theta0_nonneg (x j)) (by nlinarith [hx j])
        have h2 : 0 < theta0 (x j) * e := mul_pos (theta0_pos_of_pos (hx j)) he
        linarith
      smooth := hcomp_smooth
      vanishIff := fun x hx => by
        have hbr : 0 < M + e * x k := by nlinarith [hx k]
        simp only [mul_eq_zero, hbr.ne', or_false, theta0_zero_iff_nonpos,
          Finset.mem_singleton, exists_eq_left]
        exact ⟨fun h => le_antisymm h (hx k), fun h => h.le⟩
      nonnegOnClosed := fun x hx =>
        mul_nonneg (theta0_nonneg (x k)) (by nlinarith [hx k]) }

/-- Boundary-vanishing mixed sink rate `θ₀(x i) * θ₀(x j) * (M + g(x i) + c * x j)`
for distinct reactants `S = {i, j}`, assuming `g` is smooth with `g' > 0` everywhere, `c > 0`,
and `M + g(t) > 0` for all `t ≥ 0`. -/
theorem isSmoothGeneralRate_mixedSink {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (M c : ℝ) (hc : 0 < c) (g : ℝ → ℝ)
    (hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g)
    (hg_deriv : ∀ t : ℝ, 0 < deriv g t)
    (hbr_pos : ∀ t : ℝ, 0 ≤ t → 0 < M + g t) :
    IsSmoothGeneralRate (n := n) {i, j}
      (fun x => theta0 (x i) * theta0 (x j) * (M + g (x i) + c * x j)) := by
  have hg_diff : Differentiable ℝ g := hg_smooth.differentiable (by decide)
  have hpi : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec n => x i) := (projCoord i).contDiff
  have hpj : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec n => x j) := (projCoord j).contDiff
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : Vec n => theta0 (x i) * theta0 (x j) * (M + g (x i) + c * x j)) :=
    ((theta0_contDiff.comp hpi).mul (theta0_contDiff.comp hpj)).mul
      ((contDiff_const.add (hg_smooth.comp hpi)).add (contDiff_const.mul hpj))
  have hpos_br : ∀ x ∈ NonnegOrthant n, 0 < M + g (x i) + c * x j := fun x hx => by
    have h1 := hbr_pos (x i) (hx i)
    have h2 : 0 ≤ c * x j := mul_nonneg (le_of_lt hc) (hx j)
    linarith
  refine
    { contDiffOn := (hsmooth.of_le (by simp)).contDiffOn
      pos := fun x hx =>
        mul_pos (mul_pos (theta0_pos_of_pos (hx i)) (theta0_pos_of_pos (hx j)))
          (hpos_br x (posOrthant_subset_nonnegOrthant n hx))
      dependsOnly := fun x _ y _ hxy => by
        rw [hxy i (by simp), hxy j (by simp)]
      partialPos := fun x hx m hm => by
        have hti := hasFDerivAt_comp_proj theta0 theta0_differentiable i x
        have htj := hasFDerivAt_comp_proj theta0 theta0_differentiable j x
        have hgi := hasFDerivAt_comp_proj g hg_diff i x
        have hbr : HasFDerivAt (fun y : Vec n => M + g (y i) + c * y j)
            ((deriv g (x i)) • projCoord i + c • projCoord j) x :=
          (hgi.const_add M).fun_add ((projCoord j).hasFDerivAt.const_mul c)
        have hfull := (hti.fun_mul htj).fun_mul hbr
        rw [hfull.fderiv]
        have hbrx : 0 < M + g (x i) + c * x j :=
          hpos_br x (posOrthant_subset_nonnegOrthant n hx)
        rcases Finset.mem_insert.mp hm with rfl | hm'
        · simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply,
            Pi.single_eq_same, Pi.single_eq_of_ne hij.symm, smul_eq_mul, mul_zero, mul_one,
            add_zero, zero_add]
          have h1 : 0 ≤ deriv theta0 (x m) * theta0 (x j) * (M + g (x m) + c * x j) :=
            mul_nonneg (mul_nonneg (deriv_theta0_nonneg _) (theta0_nonneg _)) (le_of_lt hbrx)
          have h2 : 0 < theta0 (x m) * theta0 (x j) * deriv g (x m) :=
            mul_pos (mul_pos (theta0_pos_of_pos (hx m)) (theta0_pos_of_pos (hx j)))
              (hg_deriv (x m))
          linarith
        · have hmj : m = j := Finset.mem_singleton.mp hm'
          subst hmj
          simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply,
            Pi.single_eq_same, Pi.single_eq_of_ne hij, smul_eq_mul, mul_zero, mul_one,
            add_zero, zero_add]
          have h1 : 0 ≤ theta0 (x i) * deriv theta0 (x m) * (M + g (x i) + c * x m) :=
            mul_nonneg (mul_nonneg (theta0_nonneg _) (deriv_theta0_nonneg _)) (le_of_lt hbrx)
          have h2 : 0 < theta0 (x i) * theta0 (x m) * c :=
            mul_pos (mul_pos (theta0_pos_of_pos (hx i)) (theta0_pos_of_pos (hx m))) hc
          linarith
      smooth := hsmooth
      vanishIff := fun x hx => by
        have hbrx := hpos_br x hx
        simp only [mul_eq_zero, hbrx.ne', or_false, theta0_zero_iff_nonpos,
          Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
        constructor
        · rintro (hi | hj)
          · exact Or.inl (le_antisymm hi (hx i))
          · exact Or.inr (le_antisymm hj (hx j))
        · rintro (hi | hj)
          · exact Or.inl hi.le
          · exact Or.inr hj.le
      nonnegOnClosed := fun x hx =>
        mul_nonneg (mul_nonneg (theta0_nonneg _) (theta0_nonneg _)) (le_of_lt (hpos_br x hx)) }

end BanajiCRN
