module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import BanajiCRN.Basic
public import BanajiCRN.TridiagHurwitz
public import BanajiCRN.SmoothCutoff
public import BanajiCRN.HyperbolicMatrix
public import BanajiCRN.PeriodicMonodromy
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Topology.Order.Compact

/-!
# Concrete Non-Vacuity and Fidelity Controls

This module proves five concrete control theorems ruling out vacuous or degenerate definitions
in `BanajiCRN`:

1. `control1_massAction_pathNetwork4`: Concrete unit-rate mass-action kinetics on `pathNetwork 4`
   satisfies `IsSmoothGeneralKinetics`, has Hurwitz Jacobian at `x = (1, 1, 1, 1)`, and has exact
   nonzero off-diagonal Jacobian entries `J_{0,1} = 1` and `J_{1,0} = -1`.
2. `control2_nonHurwitz_witnesses`: The skew rotation matrix `[[0, 1], [-1, 0]]` and the identity
   `1 : Mat 2` are explicitly NOT Hurwitz, while `-(1 : Mat 2)` IS Hurwitz.
3. `control3_nonHyperbolic_controls`: Constant orbits are impossible for any `n ≥ 1`, and the
   positive shifted 2D harmonic oscillator `F(x) = (x₁ - 2, -(x₀ - 2))` along the positive
   `2π`-periodic orbit `γ(t) = (2 + cos t, 2 - sin t)` satisfies all five non-hyperbolic
   requirements (`periodPos`, `isSol`, `periodic`, `positive`, `allSpeciesNonconstant`) yet
   strictly fails `IsPositiveHyperbolicPeriodicOrbit` because its monodromy `Φ(2π) = I₂` is not
   hyperbolic.
4. `control4_oneSpecies_path_impossible`: Sharp dimension bound at `n = 1`: no positive general
   kinetics on `pathNetwork 1` admits any positive periodic orbit.
5. `control5_boundary_vanishing_strict`: Constant positive rates fail `IsSmoothGeneralRate {0}`,
   while every binary `IsSmoothGeneralRate {0, 1}` vanishes on both coordinate axes `![0, 5]`,
   `![5, 0]` and is strictly positive at `![5, 5]`, witnessed concretely by `x ↦ x 0 * x 1`.
-/

@[expose] public section

namespace BanajiCRN

open scoped BigOperators Matrix

/-! ### Control 1: Concrete Mass-Action Witness on `pathNetwork 4` -/

/-- Unit-rate pure mass-action kinetics on `pathNetwork 4`. -/
def massActionPath4 : PathRxn 4 → Vec 4 → ℝ
  | .inflow _ => fun _ => 1
  | .outflow i => fun x => x i
  | .catProd k => fun x => x (pathHi k)
  | .mixedSink k => fun x => x (pathLo k) * x (pathHi k)

theorem control1_massAction_pathNetwork4 :
    IsSmoothGeneralKinetics (pathNetwork 4) massActionPath4 ∧
    IsHurwitz (jacobian (networkODE (pathNetwork 4) massActionPath4) (fun _ => 1)) ∧
    jacobian (networkODE (pathNetwork 4) massActionPath4) (fun _ => 1) 0 1 = 1 ∧
    jacobian (networkODE (pathNetwork 4) massActionPath4) (fun _ => 1) 1 0 = -1 := by
  have hsmooth : IsSmoothGeneralKinetics (pathNetwork 4) massActionPath4 := by
    intro r
    cases r with
    | inflow i =>
      exact isSmoothGeneralRate_const 1 zero_lt_one
    | outflow i =>
      simpa [massActionPath4, pathNetwork] using isSmoothGeneralRate_linear i 1 zero_lt_one
    | catProd k =>
      simpa [massActionPath4, pathNetwork] using isSmoothGeneralRate_linear (pathHi k) 1 zero_lt_one
    | mixedSink k =>
      simpa [massActionPath4, pathNetwork] using
        isSmoothGeneralRate_massAction_binary (pathLo_ne_pathHi k) 1 zero_lt_one
  have h1mem : (fun _ : Fin 4 => (1 : ℝ)) ∈ PosOrthant 4 := fun _ => zero_lt_one
  have hHurw : IsHurwitz (jacobian (networkODE (pathNetwork 4) massActionPath4) (fun _ => 1)) :=
    pathNetwork_jacobian_isHurwitz 4 massActionPath4 hsmooth.toPositive _ h1mem
  have hF_diff : DifferentiableAt ℝ (networkODE (pathNetwork 4) massActionPath4) (fun _ => 1) := by
    have hcd : ContDiff ℝ (⊤ : ℕ∞) (networkODE (pathNetwork 4) massActionPath4) := by
      rw [contDiff_pi]
      intro i
      have hfun : (fun x : Vec 4 => networkODE (pathNetwork 4) massActionPath4 x i) =
          fun x => ∑ r : PathRxn 4, massActionPath4 r x * (pathNetwork 4).stoich r i := by
        funext x; simp [networkODE, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; rfl
      rw [hfun]
      exact ContDiff.sum fun r _ => (hsmooth r).smooth.mul contDiff_const
    exact hcd.differentiable (by decide) _
  have hF0 : (fun x : Vec 4 => networkODE (pathNetwork 4) massActionPath4 x 0) =
      fun x => 1 - x 0 + x 1 := by
    funext x
    rw [networkODE_pathNetwork_apply]
    simp [massActionPath4, pathLo, pathHi]
  have hF1 : (fun x : Vec 4 => networkODE (pathNetwork 4) massActionPath4 x 1) =
      fun x => 1 - x 1 + x 2 - x 0 * x 1 := by
    funext x
    rw [networkODE_pathNetwork_apply]
    simp [Fin.sum_univ_three, massActionPath4, pathLo, pathHi]
  have hJ01 : jacobian (networkODE (pathNetwork 4) massActionPath4) (fun _ => 1) 0 1 = 1 := by
    rw [jacobian_apply]
    have hcomp : HasFDerivAt (fun x : Vec 4 => networkODE (pathNetwork 4) massActionPath4 x 0)
        ((projCoord (0 : Fin 4)).comp
          (fderiv ℝ (networkODE (pathNetwork 4) massActionPath4) (fun _ => 1))) (fun _ => 1) :=
      (projCoord (0 : Fin 4)).hasFDerivAt.comp (fun _ => 1) hF_diff.hasFDerivAt
    have hdirect : HasFDerivAt (fun x : Vec 4 => 1 - x 0 + x 1)
        ((0 - projCoord (0 : Fin 4)) + projCoord (1 : Fin 4)) (fun _ => 1) :=
      ((hasFDerivAt_const (1 : ℝ) _).sub (projCoord (0 : Fin 4)).hasFDerivAt).add
        (projCoord (1 : Fin 4)).hasFDerivAt
    rw [hF0] at hcomp
    have huniq := congrArg (fun L => L (Pi.single 1 1)) (hcomp.unique hdirect)
    simpa [ContinuousLinearMap.comp_apply, projCoord] using huniq
  have hJ10 : jacobian (networkODE (pathNetwork 4) massActionPath4) (fun _ => 1) 1 0 = -1 := by
    rw [jacobian_apply]
    have hcomp : HasFDerivAt (fun x : Vec 4 => networkODE (pathNetwork 4) massActionPath4 x 1)
        ((projCoord (1 : Fin 4)).comp
          (fderiv ℝ (networkODE (pathNetwork 4) massActionPath4) (fun _ => 1))) (fun _ => 1) :=
      (projCoord (1 : Fin 4)).hasFDerivAt.comp (fun _ => 1) hF_diff.hasFDerivAt
    have h0 : HasFDerivAt (fun x : Vec 4 => x 0) (projCoord (0 : Fin 4)) (fun _ => 1) :=
      (projCoord (0 : Fin 4)).hasFDerivAt
    have h1 : HasFDerivAt (fun x : Vec 4 => x 1) (projCoord (1 : Fin 4)) (fun _ => 1) :=
      (projCoord (1 : Fin 4)).hasFDerivAt
    have hprod : HasFDerivAt (fun x : Vec 4 => x 0 * x 1)
        ((1 : ℝ) • projCoord (1 : Fin 4) + (1 : ℝ) • projCoord (0 : Fin 4)) (fun _ => 1) :=
      h0.fun_mul h1
    have hdirect : HasFDerivAt (fun x : Vec 4 => 1 - x 1 + x 2 - x 0 * x 1)
        (((0 - projCoord (1 : Fin 4)) + projCoord (2 : Fin 4)) -
          ((1 : ℝ) • projCoord (1 : Fin 4) + (1 : ℝ) • projCoord (0 : Fin 4))) (fun _ => 1) :=
      (((hasFDerivAt_const (1 : ℝ) _).sub (projCoord (1 : Fin 4)).hasFDerivAt).add
        (projCoord (2 : Fin 4)).hasFDerivAt).sub hprod
    rw [hF1] at hcomp
    have huniq := congrArg (fun L => L (Pi.single 0 1)) (hcomp.unique hdirect)
    simpa [ContinuousLinearMap.comp_apply, projCoord] using huniq
  exact ⟨hsmooth, hHurw, hJ01, hJ10⟩

/-! ### Control 2: Non-Hurwitz and Hurwitz Matrix Witnesses -/

theorem control2_nonHurwitz_witnesses :
    ¬ IsHurwitz ![![(0 : ℝ), 1], ![-1, 0]] ∧
    ¬ IsHurwitz (1 : Mat 2) ∧
    IsHurwitz (-(1 : Mat 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hH
    let A : Mat 2 := ![![(0 : ℝ), 1], ![-1, 0]]
    let w : Fin 2 → ℂ := ![1, Complex.I]
    have hw : w ≠ 0 := by
      intro h0
      have := congrFun h0 0
      simp [w] at this
    have hmul : (A.map (algebraMap ℝ ℂ)).mulVec w = Complex.I • w := by
      funext i
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp only [Matrix.map_apply]
      fin_cases i <;> simp [A, w]
    have hlt := hH Complex.I w hw hmul
    simp at hlt
  · intro hH
    let w : Fin 2 → ℂ := ![1, 0]
    have hw : w ≠ 0 := by
      intro h0
      have := congrFun h0 0
      simp [w] at this
    have hmul : ((1 : Mat 2).map (algebraMap ℝ ℂ)).mulVec w = (1 : ℂ) • w := by
      funext i
      fin_cases i <;> simp [w, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hlt := hH 1 w hw hmul
    norm_num at hlt
  · intro μ w hw hmul
    have hneg : ((-(1 : Mat 2)).map (algebraMap ℝ ℂ)).mulVec w = -w := by
      funext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hneg] at hmul
    have hex : ∃ i : Fin 2, w i ≠ 0 := by
      by_contra h
      push Not at h
      exact hw (funext h)
    obtain ⟨i, hi⟩ := hex
    have hwi := congrFun hmul i
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hwi
    have hμ : μ = -1 := by
      have : (μ + 1) * w i = 0 := by linear_combination -hwi
      have h0 : μ + 1 = 0 := (mul_eq_zero.mp this).resolve_right hi
      linear_combination h0
    rw [hμ]
    norm_num

/-! ### Control 3: Constant Orbits and Non-Hyperbolic 2D Harmonic Center -/

/-- Shifted 2D linear harmonic oscillator vector field centered at `(2, 2)`. -/
def harmField (x : Vec 2) : Vec 2 :=
  ![x 1 - 2, -(x 0 - 2)]

/-- Positive `2π`-periodic circular orbit `t ↦ (2 + cos t, 2 - sin t)` of `harmField`. -/
noncomputable def harmOrbit (t : ℝ) : Vec 2 :=
  ![2 + Real.cos t, 2 - Real.sin t]

theorem control3_nonHyperbolic_controls :
    (∀ (n : ℕ), 1 ≤ n → ∀ (F : Vec n → Vec n) (c : Vec n) (T : ℝ),
      ¬ IsPositiveHyperbolicPeriodicOrbit F (fun _ => c) T) ∧
    (0 < 2 * Real.pi ∧
      (∀ t : ℝ, HasDerivAt harmOrbit (harmField (harmOrbit t)) t) ∧
      (∀ t : ℝ, harmOrbit (t + 2 * Real.pi) = harmOrbit t) ∧
      (∀ t : ℝ, harmOrbit t ∈ PosOrthant 2) ∧
      (∀ i : Fin 2, ∃ t₁ t₂ : ℝ, harmOrbit t₁ i ≠ harmOrbit t₂ i) ∧
      ¬ IsPositiveHyperbolicPeriodicOrbit harmField harmOrbit (2 * Real.pi)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn F c T horb
    obtain ⟨t₁, t₂, hne⟩ := horb.allSpeciesNonconstant ⟨0, by omega⟩
    exact hne rfl
  · positivity
  · intro t
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · change HasDerivAt (fun s => 2 + Real.cos s) (2 - Real.sin t - 2) t
      have hd : HasDerivAt (fun s => 2 + Real.cos s) (-Real.sin t) t := by
        simpa using (Real.hasDerivAt_cos t).const_add (2 : ℝ)
      simpa [sub_eq_add_neg] using hd
    · change HasDerivAt (fun s => 2 - Real.sin s) (-(2 + Real.cos t - 2)) t
      have hd : HasDerivAt (fun s => 2 - Real.sin s) (-Real.cos t) t := by
        simpa using (hasDerivAt_const t (2 : ℝ)).fun_sub (Real.hasDerivAt_sin t)
      have hval : -(2 + Real.cos t - 2) = -Real.cos t := by ring
      rwa [hval]
  · intro t
    funext i
    fin_cases i <;> simp [harmOrbit, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · intro t i
    fin_cases i
    · change 0 < 2 + Real.cos t
      linarith [Real.neg_one_le_cos t]
    · change 0 < 2 - Real.sin t
      linarith [Real.sin_le_one t]
  · intro i
    fin_cases i
    · refine ⟨0, Real.pi, ?_⟩
      change (2 + Real.cos 0 : ℝ) ≠ 2 + Real.cos Real.pi
      simp; norm_num
    · refine ⟨0, Real.pi / 2, ?_⟩
      change (2 - Real.sin 0 : ℝ) ≠ 2 - Real.sin (Real.pi / 2)
      simp; norm_num
  · intro horb
    obtain ⟨Φ, q, hΦ0, hΦd, hchar, hq⟩ := horb.hyperbolic
    let J0 : Mat 2 := ![![(0 : ℝ), 1], ![-1, 0]]
    have hJ : ∀ x : Vec 2, jacobian harmField x = J0 := fun x => by
      have hlin : harmField = fun y => J0.mulVec y + ![-2, 2] := by
        funext y i
        fin_cases i <;> simp [harmField, J0, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
      have hfd : HasFDerivAt harmField (matToCLM J0) x := by
        rw [hlin]
        exact (matToCLM J0).hasFDerivAt.add_const ![-2, 2]
      ext i j
      rw [jacobian_apply, hfd.fderiv, matToCLM_apply]
      fin_cases i <;> fin_cases j <;> simp [J0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    let Φ_rot : ℝ → Mat 2 := fun t => ![![Real.cos t, Real.sin t], ![-Real.sin t, Real.cos t]]
    have hΦ_rot0 : Φ_rot 0 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Φ_rot]
    have hΦ_rotd : ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∀ i j : Fin 2,
        HasDerivAt (fun s => Φ_rot s i j) ((jacobian harmField (harmOrbit t) * Φ_rot t) i j) t := by
      intro t _ i j
      rw [hJ]
      fin_cases i <;> fin_cases j
      · have hval : (J0 * Φ_rot t) 0 0 = -Real.sin t := by
          rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [J0, Φ_rot]
        change HasDerivAt Real.cos ((J0 * Φ_rot t) 0 0) t
        rw [hval]; exact Real.hasDerivAt_cos t
      · have hval : (J0 * Φ_rot t) 0 1 = Real.cos t := by
          rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [J0, Φ_rot]
        change HasDerivAt Real.sin ((J0 * Φ_rot t) 0 1) t
        rw [hval]; exact Real.hasDerivAt_sin t
      · have hval : (J0 * Φ_rot t) 1 0 = -Real.cos t := by
          rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [J0, Φ_rot]
        change HasDerivAt (fun s => -Real.sin s) ((J0 * Φ_rot t) 1 0) t
        rw [hval]; exact (Real.hasDerivAt_sin t).neg
      · have hval : (J0 * Φ_rot t) 1 1 = -Real.sin t := by
          rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [J0, Φ_rot]
        change HasDerivAt Real.cos ((J0 * Φ_rot t) 1 1) t
        rw [hval]; exact Real.hasDerivAt_cos t
    have hA_cont : ∀ i j : Fin 2, Continuous (fun t => jacobian harmField (harmOrbit t) i j) :=
      fun i j => by simp only [hJ]; exact continuous_const
    have huniq := fundamental_unique_on_Icc (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      (fun t => jacobian harmField (harmOrbit t)) hA_cont Φ Φ_rot hΦ0 hΦ_rot0
      (fun t _ i j => hΦd t i j) hΦ_rotd (2 * Real.pi) ⟨by positivity, le_rfl⟩
    have hΦ2pi : Φ (2 * Real.pi) = 1 := by
      rw [huniq]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Φ_rot]
    have hchar1 : ((Φ (2 * Real.pi)).map (algebraMap ℝ ℂ)).charpoly =
        (Polynomial.X - 1 : Polynomial ℂ) * (Polynomial.X - 1) := by
      rw [hΦ2pi, Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _)]
      rw [Matrix.charpoly, Matrix.det_fin_two]
      simp [Matrix.charmatrix]
    rw [hchar1] at hchar
    have hX1_ne : (Polynomial.X - 1 : Polynomial ℂ) ≠ 0 := by
      intro h; have := congrArg (Polynomial.eval (0 : ℂ)) h; norm_num at this
    have hq_eq : q = Polynomial.X - 1 := (mul_left_cancel₀ hX1_ne hchar).symm
    have hne := hq 1 (by simp)
    rw [hq_eq] at hne
    simp at hne

/-! ### Control 4: Sharp Dimension Bound (`n = 1` Admits No Positive Periodic Orbit) -/

theorem control4_oneSpecies_path_impossible (v : PathRxn 1 → Vec 1 → ℝ)
    (hv : IsPositiveGeneralKinetics (pathNetwork 1) v) :
    ¬ ∃ (γ : ℝ → Vec 1) (T : ℝ),
      IsPositiveHyperbolicPeriodicOrbit (networkODE (pathNetwork 1) v) γ T := by
  rintro ⟨γ, T, horb⟩
  -- For `n = 1`, `networkODE` is scalar: `g(r) = v_in(r) - v_out(r)`
  let embed : ℝ → Vec 1 := fun r _ => r
  let g : ℝ → ℝ := fun r => networkODE (pathNetwork 1) v (embed r) 0
  have hg_eq : ∀ r : ℝ, g r = v (.inflow 0) (embed r) - v (.outflow 0) (embed r) := fun r => by
    simp only [g, networkODE_pathNetwork_apply]
    simp
  -- `v (.inflow 0)` is constant on `PosOrthant 1`
  have hin_const : ∀ r > (0 : ℝ), v (.inflow 0) (embed r) = v (.inflow 0) (embed 1) := fun r hr =>
    (hv (.inflow 0)).dependsOnly (embed r) (fun _ => hr) (embed 1) (fun _ => zero_lt_one)
      (fun _ h => by simp [pathNetwork] at h)
  -- `g` has strictly negative derivative on `(0, ∞)`, hence is strictly antitone on `(0, ∞)`
  let embedCLM : ℝ →L[ℝ] Vec 1 :=
    LinearMap.toContinuousLinearMap
      { toFun := embed
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have hembed_one : embedCLM 1 = Pi.single (0 : Fin 1) (1 : ℝ) := by
    funext i; fin_cases i; simp [embedCLM, embed]
  have hg_deriv : ∀ r ∈ Set.Ioi (0 : ℝ),
      HasDerivAt g (-(fderiv ℝ (v (.outflow 0)) (embed r) (Pi.single 0 1))) r := fun r hr => by
    have hr_pos : 0 < r := hr
    have hmem : embed r ∈ PosOrthant 1 := fun _ => hr_pos
    have hout_diff : DifferentiableAt ℝ (v (.outflow 0)) (embed r) :=
      ((hv (.outflow 0)).contDiffOn.differentiableOn (by decide)).differentiableAt
        ((isOpen_posOrthant 1).mem_nhds hmem)
    have hout_d : HasDerivAt (fun s => v (.outflow 0) (embed s))
        (fderiv ℝ (v (.outflow 0)) (embed r) (Pi.single 0 1)) r := by
      have hc := hout_diff.hasFDerivAt.comp_hasDerivAt r
        (embedCLM.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_id r))
      simpa only [Function.comp_def, embedCLM, ContinuousLinearMap.coe_mk',
        LinearMap.coe_mk, AddHom.coe_mk, one_smul, hembed_one] using hc
    have hin_d : HasDerivAt (fun s => v (.inflow 0) (embed s)) 0 r := by
      have hev : (fun s => v (.inflow 0) (embed s)) =ᶠ[nhds r] fun _ => v (.inflow 0) (embed 1) := by
        filter_upwards [Ioi_mem_nhds hr_pos] with s hs
        exact hin_const s hs
      exact (hasDerivAt_const r (v (.inflow 0) (embed 1))).congr_of_eventuallyEq hev
    have hsub := hin_d.fun_sub hout_d
    have hfn : (fun s => v (.inflow 0) (embed s) - v (.outflow 0) (embed s)) = g :=
      (funext hg_eq).symm
    rw [hfn, zero_sub] at hsub
    exact hsub
  have hg_anti : StrictAntiOn g (Set.Ioi 0) :=
    strictAntiOn_of_deriv_neg (convex_Ioi 0)
      (fun r hr => (hg_deriv r hr).continuousAt.continuousWithinAt)
      (fun r hr => by
        rw [interior_Ioi] at hr
        rw [(hg_deriv r hr).deriv]
        have hpos := (hv (.outflow 0)).partialPos (embed r) (fun _ => hr) 0
          (by simp [pathNetwork])
        linarith)
  -- Global min and max of `t ↦ γ t 0` via compactness of `[0, T]` and `T`-periodicity
  have hγ0_deriv : ∀ t : ℝ, HasDerivAt (fun s => γ s 0) (g (γ t 0)) t := fun t => by
    have h1 := (projCoord (0 : Fin 1)).hasFDerivAt.comp_hasDerivAt t (horb.isSol t)
    have heq : γ t = embed (γ t 0) := by funext i; fin_cases i; rfl
    simpa only [Function.comp_def, projCoord, ContinuousLinearMap.proj_apply, g, ← heq] using h1
  have hγ0_cont : Continuous (fun s => γ s 0) :=
    continuous_iff_continuousAt.mpr fun t => (hγ0_deriv t).continuousAt
  obtain ⟨tmin, _, htmin⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr horb.periodPos.le) hγ0_cont.continuousOn
  obtain ⟨tmax, _, htmax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr horb.periodPos.le) hγ0_cont.continuousOn
  have hper_shift : ∀ (k : ℤ) (t : ℝ), γ (t + (k : ℝ) * T) = γ t := fun k => by
    induction k using Int.induction_on with
    | zero => intro t; simp
    | succ m ih =>
      intro t
      have h1 : t + ((m + 1 : ℤ) : ℝ) * T = (t + ((m : ℤ) : ℝ) * T) + T := by push_cast; ring
      rw [h1, horb.periodic, ih]
    | pred m ih =>
      intro t
      have h1 : (t + ((-(m : ℤ) - 1 : ℤ) : ℝ) * T) + T = t + ((-(m : ℤ) : ℤ) : ℝ) * T := by
        push_cast; ring
      rw [← horb.periodic (t + ((-(m : ℤ) - 1 : ℤ) : ℝ) * T), h1, ih]
  have hglobal_min : ∀ t : ℝ, γ tmin 0 ≤ γ t 0 := fun t => by
    let r := periodRem horb.periodPos t
    have hγr : γ r.1 = γ t := by
      have h1 : r.1 = t + ((-(⌊t / T⌋) : ℤ) : ℝ) * T := by
        change t - (⌊t / T⌋ : ℝ) * T = _; push_cast; ring
      rw [h1]; exact hper_shift (-(⌊t / T⌋)) t
    rw [← hγr]
    exact htmin r.2
  have hglobal_max : ∀ t : ℝ, γ t 0 ≤ γ tmax 0 := fun t => by
    let r := periodRem horb.periodPos t
    have hγr : γ r.1 = γ t := by
      have h1 : r.1 = t + ((-(⌊t / T⌋) : ℤ) : ℝ) * T := by
        change t - (⌊t / T⌋ : ℝ) * T = _; push_cast; ring
      rw [h1]; exact hper_shift (-(⌊t / T⌋)) t
    rw [← hγr]
    exact htmax r.2
  have hg_min0 : g (γ tmin 0) = 0 :=
    IsLocalMin.hasDerivAt_eq_zero (Filter.Eventually.of_forall hglobal_min) (hγ0_deriv tmin)
  have hg_max0 : g (γ tmax 0) = 0 :=
    IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall hglobal_max) (hγ0_deriv tmax)
  have heq_ext : γ tmin 0 = γ tmax 0 :=
    hg_anti.injOn (horb.positive tmin 0) (horb.positive tmax 0) (hg_min0.trans hg_max0.symm)
  obtain ⟨t₁, t₂, hne⟩ := horb.allSpeciesNonconstant 0
  have ht₁ : γ t₁ 0 = γ tmin 0 := le_antisymm (heq_ext ▸ hglobal_max t₁) (hglobal_min t₁)
  have ht₂ : γ t₂ 0 = γ tmin 0 := le_antisymm (heq_ext ▸ hglobal_max t₂) (hglobal_min t₂)
  exact hne (ht₁.trans ht₂.symm)

/-! ### Control 5: Strictness of Boundary Vanishing in `IsSmoothGeneralRate` -/

theorem control5_boundary_vanishing_strict :
    ¬ IsSmoothGeneralRate (n := 2) ({0} : Finset (Fin 2)) (fun _ => 1) ∧
    IsSmoothGeneralRate (n := 2) ({0, 1} : Finset (Fin 2)) (fun x => x 0 * x 1) ∧
    ∀ v : Vec 2 → ℝ, IsSmoothGeneralRate ({0, 1} : Finset (Fin 2)) v →
      v ![0, 5] = 0 ∧ v ![5, 0] = 0 ∧ 0 < v ![5, 5] := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hmem : (![0, 1] : Vec 2) ∈ NonnegOrthant 2 := fun i => by fin_cases i <;> norm_num
    have h0 : (1 : ℝ) = 0 := (h.vanishIff ![0, 1] hmem).mpr ⟨0, by simp, rfl⟩
    norm_num at h0
  · simpa using isSmoothGeneralRate_massAction_binary (n := 2) (i := 0) (j := 1) (by decide) 1
      zero_lt_one
  · intro v hv
    have h05 : (![0, 5] : Vec 2) ∈ NonnegOrthant 2 := fun i => by fin_cases i <;> norm_num
    have h50 : (![5, 0] : Vec 2) ∈ NonnegOrthant 2 := fun i => by fin_cases i <;> norm_num
    have h55 : (![5, 5] : Vec 2) ∈ PosOrthant 2 := fun i => by fin_cases i <;> norm_num
    exact ⟨(hv.vanishIff ![0, 5] h05).mpr ⟨0, by simp, rfl⟩,
           (hv.vanishIff ![5, 0] h50).mpr ⟨1, by simp, rfl⟩,
           hv.pos ![5, 5] h55⟩

end BanajiCRN
