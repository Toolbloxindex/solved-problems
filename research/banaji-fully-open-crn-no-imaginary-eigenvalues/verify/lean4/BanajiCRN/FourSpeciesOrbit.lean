import BanajiCRN.Basic
import BanajiCRN.SmoothCutoff
import BanajiCRN.HyperbolicMatrix
import BanajiCRN.VolterraIFT
import BanajiCRN.PeriodicMonodromy
import BanajiCRN.ResonantAveraging
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Basic

/-!
# Four-Species Hyperbolic Periodic Orbit (`n = 4` Base Case of Theorem 1(b))

This module proves the `n = 4` base case of Theorem 1(b) of Correia (2026):
there exists a complete smooth general kinetics `v` on the 4-species fully open reaction path
`pathNetwork 4` whose induced ODE admits a positive hyperbolic periodic orbit with all four
species nonconstant (`four_species_hyperbolic_orbit`).
-/

namespace BanajiCRN

open scoped BigOperators Matrix Topology
open Set Filter MeasureTheory

/-! ### Part 1: 14-Reaction Smooth General Kinetics Realization on `pathNetwork 4` -/

/-- Center shift `6•1 ∈ PosOrthant 4`. -/
def center4 : Vec 4 := fun _ => 6

/-- Nonlinearity `g₁(t) = (2 + 9ε/8)(t - 6) - ε * cubicBump(t - 6)` for `mixedSink 1`. -/
noncomputable def mixedSinkNonlin (ε t : ℝ) : ℝ :=
  (2 + (9 / 8) * ε) * (t - 6) - ε * cubicBump (t - 6)

/-- Concrete 14-reaction rate vector on `pathNetwork 4` realizing `oscField ε` on `(2, 10)^4`
(Table 2 of `paper.tex` with `L = 6`, `M = 100`). -/
noncomputable def pathRates4 (ε : ℝ) : PathRxn 4 → Vec 4 → ℝ
  | .inflow i =>
      let a := Real.sqrt 3
      let b := 2 + (9 / 8) * ε
      let d := (3 / 32) * ε
      match i with
      | ⟨0, _⟩ => fun _ => 100 + 6 * d - 6 * a
      | ⟨1, _⟩ => fun _ => 200 + 6 * d - 6 * b
      | ⟨2, _⟩ => fun _ => 200 + 6 * d - 6 * a
      | ⟨3, _⟩ => fun _ => 200 + 6 * d
  | .outflow i =>
      let d := (3 / 32) * ε
      match i with
      | ⟨0, _⟩ => fun x => theta0 (x 0) * (100 + d * x 0)
      | ⟨1, _⟩ => fun x => theta0 (x 1) * (100 + (d / 2) * x 1)
      | ⟨2, _⟩ => fun x => theta0 (x 2) * (100 + (d / 2) * x 2)
      | ⟨3, _⟩ => fun x => theta0 (x 3) * (100 + (d / 2) * x 3)
  | .catProd k =>
      let a := Real.sqrt 3
      let b := 2 + (9 / 8) * ε
      match k with
      | ⟨0, _⟩ => fun x => a * x 1
      | ⟨1, _⟩ => fun x => b * x 2
      | ⟨2, _⟩ => fun x => a * x 3
  | .mixedSink k =>
      let a := Real.sqrt 3
      let d := (3 / 32) * ε
      match k with
      | ⟨0, _⟩ => fun x => theta0 (x 0) * theta0 (x 1) * (100 + a * (x 0 - 6) + (d / 2) * x 1)
      | ⟨1, _⟩ => fun x => theta0 (x 1) * theta0 (x 2) * (100 + mixedSinkNonlin ε (x 1) + (d / 2) * x 2)
      | ⟨2, _⟩ => fun x => theta0 (x 2) * theta0 (x 3) * (100 + a * (x 2 - 6) + (d / 2) * x 3)

/-- For sufficiently small `ε > 0`, `pathRates4 ε` is a complete smooth general kinetics on
`pathNetwork 4`. -/
theorem pathRates4_isSmoothGeneral :
    ∃ ε_max : ℝ, 0 < ε_max ∧
      ∀ ε : ℝ, 0 < ε → ε < ε_max → IsSmoothGeneralKinetics (pathNetwork 4) (pathRates4 ε) := by
  obtain ⟨M₁, hM₁_pos, hM₁⟩ := exists_deriv_cubicBump_bound
  refine ⟨min 1 (1 / M₁), lt_min zero_lt_one (div_pos zero_lt_one hM₁_pos), fun ε hε_pos hε_lt => ?_⟩
  have hε1 : ε < 1 := lt_of_lt_of_le hε_lt (min_le_left _ _)
  have hεM : ε * M₁ < 1 := by
    have hlt : ε < 1 / M₁ := lt_of_lt_of_le hε_lt (min_le_right _ _)
    exact (lt_div_iff₀ hM₁_pos).mp hlt
  have ha_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have ha_lt2 : Real.sqrt 3 < 2 := by
    have h1 : Real.sqrt 3 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hb_pos : 0 < 2 + (9 / 8) * ε := by linarith
  have hd_pos : 0 < (3 / 32) * ε := by linarith
  have hd2_pos : 0 < (3 / 32) * ε / 2 := by linarith
  intro r
  cases r with
  | inflow i =>
    fin_cases i
    · dsimp only [pathRates4]; exact isSmoothGeneralRate_const _ (by linarith)
    · dsimp only [pathRates4]; exact isSmoothGeneralRate_const _ (by linarith)
    · dsimp only [pathRates4]; exact isSmoothGeneralRate_const _ (by linarith)
    · dsimp only [pathRates4]; exact isSmoothGeneralRate_const _ (by linarith)
  | outflow i =>
    fin_cases i
    · exact isSmoothGeneralRate_outflow (0 : Fin 4) 100 ((3 / 32) * ε) (by norm_num) hd_pos
    · exact isSmoothGeneralRate_outflow (1 : Fin 4) 100 (((3 / 32) * ε) / 2) (by norm_num) hd2_pos
    · exact isSmoothGeneralRate_outflow (2 : Fin 4) 100 (((3 / 32) * ε) / 2) (by norm_num) hd2_pos
    · exact isSmoothGeneralRate_outflow (3 : Fin 4) 100 (((3 / 32) * ε) / 2) (by norm_num) hd2_pos
  | catProd k =>
    fin_cases k
    · exact isSmoothGeneralRate_linear (1 : Fin 4) (Real.sqrt 3) ha_pos
    · exact isSmoothGeneralRate_linear (2 : Fin 4) (2 + (9 / 8) * ε) hb_pos
    · exact isSmoothGeneralRate_linear (3 : Fin 4) (Real.sqrt 3) ha_pos
  | mixedSink k =>
    have hg_lin_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => Real.sqrt 3 * (t - 6)) :=
      contDiff_const.mul (contDiff_id.sub contDiff_const)
    have hg_lin_deriv : ∀ t : ℝ, 0 < deriv (fun s : ℝ => Real.sqrt 3 * (s - 6)) t := fun t => by
      have hd : HasDerivAt (fun s : ℝ => Real.sqrt 3 * (s - 6)) (Real.sqrt 3) t := by
        simpa using ((hasDerivAt_id t).sub_const 6).const_mul (Real.sqrt 3)
      rw [hd.deriv]; exact ha_pos
    have hg_lin_pos : ∀ t : ℝ, 0 ≤ t → 0 < 100 + Real.sqrt 3 * (t - 6) := fun t ht => by
      nlinarith
    fin_cases k
    · exact isSmoothGeneralRate_mixedSink (by decide : (0 : Fin 4) ≠ 1)
        100 (((3 / 32) * ε) / 2) hd2_pos (fun t => Real.sqrt 3 * (t - 6))
        hg_lin_smooth hg_lin_deriv hg_lin_pos
    · have hg1_smooth : ContDiff ℝ (⊤ : ℕ∞) (mixedSinkNonlin ε) :=
        (contDiff_const.mul (contDiff_id.sub contDiff_const)).sub
          (contDiff_const.mul (cubicBump_contDiff.comp (contDiff_id.sub contDiff_const)))
      have hg1_deriv : ∀ t : ℝ, 0 < deriv (mixedSinkNonlin ε) t := fun t => by
        have h1 : HasDerivAt (fun s : ℝ => (2 + (9 / 8) * ε) * (s - 6)) (2 + (9 / 8) * ε) t := by
          simpa using ((hasDerivAt_id t).sub_const 6).const_mul (2 + (9 / 8) * ε)
        have hsub : HasDerivAt (fun s : ℝ => s - 6) 1 t := (hasDerivAt_id t).sub_const 6
        have hcb : HasDerivAt (fun s : ℝ => cubicBump (s - 6)) (deriv cubicBump (t - 6)) t := by
          have hc := ((cubicBump_contDiff.differentiable (by decide) (t - 6)).hasDerivAt).comp t hsub
          simpa only [Function.comp_def, mul_one] using hc
        have h2 : HasDerivAt (fun s : ℝ => ε * cubicBump (s - 6))
            (ε * deriv cubicBump (t - 6)) t := hcb.const_mul ε
        have htot : HasDerivAt (mixedSinkNonlin ε)
            ((2 + (9 / 8) * ε) - ε * deriv cubicBump (t - 6)) t := h1.sub h2
        rw [htot.deriv]
        have hbd : ε * deriv cubicBump (t - 6) ≤ ε * M₁ :=
          mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (hM₁ (t - 6))) hε_pos.le
        linarith
      have hg1_mono : StrictMono (mixedSinkNonlin ε) :=
        strictMono_of_deriv_pos hg1_deriv
      have hg1_pos : ∀ t : ℝ, 0 ≤ t → 0 < 100 + mixedSinkNonlin ε t := fun t ht => by
        have hle : mixedSinkNonlin ε 0 ≤ mixedSinkNonlin ε t := hg1_mono.monotone ht
        have h0 : mixedSinkNonlin ε 0 = -(6 * (2 + (9 / 8) * ε)) := by
          have hcb0 : cubicBump (0 - 6) = 0 :=
            cubicBump_eq_zero_of_abs_ge (by norm_num)
          simp only [mixedSinkNonlin, hcb0, mul_zero, sub_zero]
          ring
        linarith
      exact isSmoothGeneralRate_mixedSink (by decide : (1 : Fin 4) ≠ 2)
        100 (((3 / 32) * ε) / 2) hd2_pos (mixedSinkNonlin ε)
        hg1_smooth hg1_deriv hg1_pos
    · exact isSmoothGeneralRate_mixedSink (by decide : (2 : Fin 4) ≠ 3)
        100 (((3 / 32) * ε) / 2) hd2_pos (fun t => Real.sqrt 3 * (t - 6))
        hg_lin_smooth hg_lin_deriv hg_lin_pos

/-- On the open cube `center4 + (-4, 4)^4`, `networkODE (pathNetwork 4) (pathRates4 ε)` matches
`oscField ε` verbatim. -/
theorem networkODE_pathRates4_eq_oscField (ε : ℝ) (z : Vec 4) (hz : ∀ i : Fin 4, |z i| < 4) :
    networkODE (pathNetwork 4) (pathRates4 ε) (center4 + z) = oscField ε z := by
  have hx1 : ∀ i : Fin 4, 1 ≤ 6 + z i := fun i => by
    have hlt := abs_lt.mp (hz i)
    linarith
  have hth : ∀ i : Fin 4, theta0 (6 + z i) = 1 := fun i =>
    theta0_one_of_one_le (hx1 i)
  have hcb : cubicBump (z 1) = (z 1) ^ 3 := by
    have hlt := abs_lt.mp (hz 1)
    exact cubicBump_eq_cube (by linarith) (by linarith)
  have hlo0 : pathLo (n := 4) 0 = 0 := rfl
  have hlo1 : pathLo (n := 4) 1 = 1 := rfl
  have hlo2 : pathLo (n := 4) 2 = 2 := rfl
  have hhi0 : pathHi (n := 4) 0 = 1 := rfl
  have hhi1 : pathHi (n := 4) 1 = 2 := rfl
  have hhi2 : pathHi (n := 4) 2 = 3 := rfl
  funext i
  rw [networkODE_pathNetwork_apply, Fin.sum_univ_three, Fin.sum_univ_three,
    hlo0, hlo1, hlo2, hhi0, hhi1, hhi2]
  fin_cases i
  · simp [pathRates4, oscField, Kmat, oscPert, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, hth, center4]; ring
  · simp [pathRates4, oscField, Kmat, oscPert, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, hth, center4]; ring
  · simp [pathRates4, mixedSinkNonlin, oscField, Kmat, oscPert, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, hth, hcb, center4]; ring
  · simp [pathRates4, oscField, Kmat, oscPert, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, hth, center4]; ring

/-- The Jacobian of `networkODE (pathNetwork 4) (pathRates4 ε)` at `center4 + z` equals the
Jacobian of `oscField ε` at `z` whenever `|z i| < 4` for all `i`. -/
theorem jacobian_pathRates4_eq_oscField (ε : ℝ) (z : Vec 4) (hz : ∀ i : Fin 4, |z i| < 4) :
    jacobian (networkODE (pathNetwork 4) (pathRates4 ε)) (center4 + z) =
      jacobian (oscField ε) z := by
  let B : Set (Vec 4) := {x | ∀ i : Fin 4, |x i - 6| < 4}
  have hB_open : IsOpen B := by
    have heq : B = ⋂ i : Fin 4, {x : Vec 4 | |x i - 6| < 4} := by ext x; simp [B]
    rw [heq]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt (((continuous_apply i).sub continuous_const).abs) continuous_const
  have hmem : center4 + z ∈ B := fun i => by
    simp only [Pi.add_apply, center4, add_sub_cancel_left]
    exact hz i
  have hev : networkODE (pathNetwork 4) (pathRates4 ε) =ᶠ[nhds (center4 + z)]
      fun x => oscField ε (x - center4) := by
    filter_upwards [hB_open.mem_nhds hmem] with x hx
    have hsub : x = center4 + (x - center4) := by abel
    conv_lhs => rw [hsub]
    exact networkODE_pathRates4_eq_oscField ε (x - center4) fun i => hx i
  have hfd_eq : fderiv ℝ (networkODE (pathNetwork 4) (pathRates4 ε)) (center4 + z) =
      fderiv ℝ (fun x => oscField ε (x - center4)) (center4 + z) := hev.fderiv_eq
  have hshift : fderiv ℝ (fun x => oscField ε (x - center4)) (center4 + z) =
      fderiv ℝ (oscField ε) z := by
    have hcomp := fderiv_comp_sub (𝕜 := ℝ) (f := oscField ε) (a := center4) (x := center4 + z)
    simpa [add_sub_cancel_left] using hcomp
  ext i j
  rw [jacobian_apply, jacobian_apply, hfd_eq, hshift]

/-! ### Part 2: `C¹` Regularity and Modal Conjugation Helpers -/

private theorem contDiff1_matMulVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (M : E → Mat m) (v : E → Vec m)
    (hM : ∀ i j : Fin m, ContDiff ℝ 1 fun x => M x i j)
    (hv : ∀ j : Fin m, ContDiff ℝ 1 fun x => v x j) :
    ∀ i : Fin m, ContDiff ℝ 1 fun x => (M x).mulVec (v x) i := fun i => by
  simp only [Matrix.mulVec, dotProduct]
  exact ContDiff.sum fun j _ => (hM i j).mul (hv j)

private theorem contDiff1_rotMat (i j : Fin 4) : ContDiff ℝ 1 fun s => rotMat s i j := by
  fin_cases i <;> fin_cases j <;> dsimp only <;> simp [rotMat]
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin.neg
  · exact contDiff_const
  · exact contDiff_const
  · exact Real.contDiff_sin
  · exact Real.contDiff_cos
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  · exact (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).neg
  · exact contDiff_const
  · exact contDiff_const
  · exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  · exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)

private theorem contDiff1_oscPert : ContDiff ℝ 1 oscPert := by
  rw [contDiff_pi]
  intro i
  have hp : ∀ k : Fin 4, ContDiff ℝ 1 (fun z : Vec 4 => z k) := fun k => (projCoord k).contDiff
  fin_cases i
  · change ContDiff ℝ 1 (fun z : Vec 4 => -(3 / 32) * z 0)
    exact contDiff_const.mul (hp 0)
  · change ContDiff ℝ 1 (fun z : Vec 4 => -(3 / 32) * z 1 + (9 / 8) * z 2)
    exact (contDiff_const.mul (hp 1)).add (contDiff_const.mul (hp 2))
  · change ContDiff ℝ 1 (fun z : Vec 4 => -(3 / 32) * z 2 - (9 / 8) * z 1 + (z 1) ^ 3)
    exact ((contDiff_const.mul (hp 2)).sub (contDiff_const.mul (hp 1))).add ((hp 1).pow 3)
  · change ContDiff ℝ 1 (fun z : Vec 4 => -(3 / 32) * z 3)
    exact contDiff_const.mul (hp 3)

private theorem contDiff1_uPert : ContDiff ℝ 1 uPert := by
  rw [contDiff_pi]
  have hU : ContDiff ℝ 1 (fun u : Vec 4 => Umat.mulVec u) := (matToCLM Umat).contDiff
  have hP : ∀ j : Fin 4, ContDiff ℝ 1 (fun u : Vec 4 => oscPert (Umat.mulVec u) j) :=
    contDiff_pi.mp (contDiff1_oscPert.comp hU)
  exact contDiff1_matMulVec (fun _ => Umat.transpose) _ (fun _ _ => contDiff_const) hP

private theorem contDiff1_oscField (ε : ℝ) : ContDiff ℝ 1 (oscField ε) := by
  rw [contDiff_pi]
  intro i
  have h1 : ContDiff ℝ 1 (fun z : Vec 4 => Kmat.mulVec z i) :=
    (contDiff_pi.mp (matToCLM Kmat).contDiff) i
  have h2 : ContDiff ℝ 1 (fun z : Vec 4 => ε * oscPert z i) :=
    contDiff_const.mul ((contDiff_pi.mp contDiff1_oscPert) i)
  exact h1.add h2

private theorem contDiff1_uField (ε : ℝ) : ContDiff ℝ 1 (uField ε) := by
  rw [contDiff_pi]
  intro i
  have h1 : ContDiff ℝ 1 (fun u : Vec 4 => KuMat.mulVec u i) :=
    (contDiff_pi.mp (matToCLM KuMat).contDiff) i
  have h2 : ContDiff ℝ 1 (fun u : Vec 4 => ε * uPert u i) :=
    contDiff_const.mul ((contDiff_pi.mp contDiff1_uPert) i)
  exact h1.add h2

/-- Conjugation identity between Jacobians of `oscField ε` and `uField ε`:
`jacobian (oscField ε) (Umat *ᵥ u) = Umat * jacobian (uField ε) u * Umatᵀ`. -/
theorem jacobian_oscField_eq_conj (ε : ℝ) (u : Vec 4) :
    jacobian (oscField ε) (Umat.mulVec u) = Umat * jacobian (uField ε) u * Umat.transpose := by
  have hU_clm : HasFDerivAt (fun x : Vec 4 => Umat.mulVec x) (matToCLM Umat) u :=
    (matToCLM Umat).hasFDerivAt
  have hUt_clm : HasFDerivAt (fun x : Vec 4 => Umat.transpose.mulVec x) (matToCLM Umat.transpose)
      (oscField ε (Umat.mulVec u)) := (matToCLM Umat.transpose).hasFDerivAt
  have hF_fd : HasFDerivAt (oscField ε) (fderiv ℝ (oscField ε) (Umat.mulVec u)) (Umat.mulVec u) :=
    ((contDiff1_oscField ε).differentiable (by decide) _).hasFDerivAt
  have hcomp : HasFDerivAt (fun x : Vec 4 => Umat.transpose.mulVec (oscField ε (Umat.mulVec x)))
      ((matToCLM Umat.transpose).comp ((fderiv ℝ (oscField ε) (Umat.mulVec u)).comp (matToCLM Umat))) u := by
    simpa only [Function.comp_def] using hUt_clm.comp u (hF_fd.comp u hU_clm)
  have hfun_eq : (fun x : Vec 4 => Umat.transpose.mulVec (oscField ε (Umat.mulVec x))) = uField ε := by
    funext x
    rw [← uField_conj, Matrix.mulVec_mulVec, Umat_transpose_mul_self, Matrix.one_mulVec]
  rw [hfun_eq] at hcomp
  have hJu : jacobian (uField ε) u = Umat.transpose * jacobian (oscField ε) (Umat.mulVec u) * Umat := by
    ext i j
    rw [jacobian_apply, hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, matToCLM_apply, ← jacobian_mulVec,
      Matrix.mulVec_mulVec]
    have hmul : (Umat.transpose * jacobian (oscField ε) (Umat.mulVec u) * Umat).mulVec
        (Pi.single j 1) i = (Umat.transpose * jacobian (oscField ε) (Umat.mulVec u) * Umat) i j := by
      simp [Matrix.mulVec_single]
    rw [← hmul, Matrix.mul_assoc]
  rw [hJu]
  calc jacobian (oscField ε) (Umat.mulVec u)
      = (Umat * Umat.transpose) * jacobian (oscField ε) (Umat.mulVec u) * (Umat * Umat.transpose) := by
          rw [Umat_mul_transpose, Matrix.one_mul, Matrix.mul_one]
    _ = Umat * (Umat.transpose * jacobian (oscField ε) (Umat.mulVec u) * Umat) * Umat.transpose := by
          simp [Matrix.mul_assoc]

/-! ### Part 3: Variation-of-Constants Kernel and Modular IFT Lemmas -/

/-- Parameter space `P = ℝ × ℝ × Vec 4` carrying `(ε, τ, u₀)`. -/
private abbrev Param4 := ℝ × ℝ × Vec 4

private theorem two_pi_nonneg : (0 : ℝ) ≤ 2 * Real.pi := by positivity

private theorem continuous_uncurry_comp {α β γ δ : Type*}
    [TopologicalSpace α] [TopologicalSpace β] [TopologicalSpace γ] [TopologicalSpace δ]
    {f : α → β → γ} (hf : Continuous (Function.uncurry f))
    {g : δ → α} {h : δ → β} (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun x => f (g x) (h x)) :=
  hf.comp (hg.prodMk hh)

/-- Variation-of-constants RHS kernel on `[0, 2π]`. -/
private noncomputable def vocKernel (s : ℝ) (z : Param4 × Vec 4) : Vec 4 :=
  let ε := z.1.1
  let τ := z.1.2.1
  let u₀ := z.1.2.2
  let w := z.2
  let urot := (rotMat s).mulVec (u₀ + ε • w)
  (rotMat (-s)).mulVec (τ • KuMat.mulVec urot + (1 + ε * τ) • uPert urot)

private theorem contDiff1_vocKernel : ContDiff ℝ 1 (Function.uncurry vocKernel) := by
  rw [contDiff_pi]
  let Q := ℝ × (Param4 × Vec 4)
  have hs : ContDiff ℝ 1 (fun q : Q => q.1) := contDiff_fst
  have hε : ContDiff ℝ 1 (fun q : Q => q.2.1.1) :=
    contDiff_fst.comp (contDiff_fst.comp contDiff_snd)
  have hτ : ContDiff ℝ 1 (fun q : Q => q.2.1.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp (contDiff_fst.comp contDiff_snd))
  have hu₀ : ∀ j : Fin 4, ContDiff ℝ 1 (fun q : Q => q.2.1.2.2 j) := fun j =>
    (projCoord j).contDiff.comp (contDiff_snd.comp (contDiff_snd.comp (contDiff_fst.comp contDiff_snd)))
  have hw : ∀ j : Fin 4, ContDiff ℝ 1 (fun q : Q => q.2.2 j) := fun j =>
    (projCoord j).contDiff.comp (contDiff_snd.comp contDiff_snd)
  have harg : ∀ j : Fin 4, ContDiff ℝ 1 (fun q : Q => (q.2.1.2.2 + q.2.1.1 • q.2.2) j) := fun j =>
    (hu₀ j).add (hε.mul (hw j))
  have hurot_c : ∀ j : Fin 4, ContDiff ℝ 1 (fun q : Q =>
      ((rotMat q.1).mulVec (q.2.1.2.2 + q.2.1.1 • q.2.2)) j) :=
    contDiff1_matMulVec (fun q : Q => rotMat q.1) _
      (fun a b => (contDiff1_rotMat a b).comp hs) harg
  have hurot : ContDiff ℝ 1 (fun q : Q => (rotMat q.1).mulVec (q.2.1.2.2 + q.2.1.1 • q.2.2)) :=
    contDiff_pi.mpr hurot_c
  have hKu_c : ∀ j : Fin 4, ContDiff ℝ 1 (fun q : Q =>
      (KuMat.mulVec ((rotMat q.1).mulVec (q.2.1.2.2 + q.2.1.1 • q.2.2))) j) :=
    contDiff1_matMulVec (fun _ => KuMat) _ (fun _ _ => contDiff_const) hurot_c
  have huP_c : ∀ j : Fin 4, ContDiff ℝ 1 (fun q : Q =>
      uPert ((rotMat q.1).mulVec (q.2.1.2.2 + q.2.1.1 • q.2.2)) j) :=
    contDiff_pi.mp (contDiff1_uPert.comp hurot)
  have hinner_c : ∀ j : Fin 4, ContDiff ℝ 1 (fun q : Q =>
      (q.2.1.2.1 • KuMat.mulVec ((rotMat q.1).mulVec (q.2.1.2.2 + q.2.1.1 • q.2.2)) +
        (1 + q.2.1.1 * q.2.1.2.1) • uPert ((rotMat q.1).mulVec (q.2.1.2.2 + q.2.1.1 • q.2.2))) j) :=
    fun j => (hτ.mul (hKu_c j)).add ((contDiff_const.add (hε.mul hτ)).mul (huP_c j))
  exact contDiff1_matMulVec (fun q : Q => rotMat (-q.1)) _
    (fun a b => (contDiff1_rotMat a b).comp hs.neg) hinner_c

private noncomputable def vocKernelDeriv (s : ℝ) (z : Param4 × Vec 4) :
    (Param4 × Vec 4) →L[ℝ] Vec 4 :=
  (fderiv ℝ (Function.uncurry vocKernel) (s, z)).comp
    (ContinuousLinearMap.inr ℝ ℝ (Param4 × Vec 4))

private theorem vocKernel_hasFDerivAt (s : ℝ) (z : Param4 × Vec 4) :
    HasFDerivAt (vocKernel s) (vocKernelDeriv s z) z := by
  have hfd : HasFDerivAt (Function.uncurry vocKernel)
      (fderiv ℝ (Function.uncurry vocKernel) (s, z)) (s, z) :=
    (contDiff1_vocKernel.differentiable (by decide) (s, z)).hasFDerivAt
  have hin : HasFDerivAt (fun z' : Param4 × Vec 4 => (s, z'))
      (ContinuousLinearMap.inr ℝ ℝ (Param4 × Vec 4)) z :=
    (hasFDerivAt_const s z).prodMk (hasFDerivAt_id z)
  simpa [vocKernelDeriv] using hfd.comp z hin

private theorem continuous_vocKernelDeriv : Continuous (Function.uncurry vocKernelDeriv) := by
  have hfd_cont : Continuous (fderiv ℝ (Function.uncurry vocKernel)) :=
    contDiff1_vocKernel.continuous_fderiv (by decide)
  exact ((ContinuousLinearMap.compL ℝ (Param4 × Vec 4) (ℝ × (Param4 × Vec 4)) (Vec 4)).flip
    (ContinuousLinearMap.inr ℝ ℝ (Param4 × Vec 4))).continuous.comp hfd_cont

/-- Derivative of `vocKernel s` in direction `((0, 0, du₀), dw)` (holding `ε, τ` fixed). -/
private theorem vocKernelDeriv_u_dir (s : ℝ) (ε τ : ℝ) (u₀ w du₀ dw : Vec 4) :
    vocKernelDeriv s ((ε, τ, u₀), w) ((0, 0, du₀), dw) =
      (rotMat (-s)).mulVec
        (τ • KuMat.mulVec ((rotMat s).mulVec (du₀ + ε • dw)) +
          (1 + ε * τ) • fderiv ℝ uPert ((rotMat s).mulVec (u₀ + ε • w))
            ((rotMat s).mulVec (du₀ + ε • dw))) := by
  let φ : ℝ → Param4 × Vec 4 := fun t => ((ε, τ, u₀ + t • du₀), w + t • dw)
  have hφ0 : φ 0 = ((ε, τ, u₀), w) := by simp [φ]
  have h1 : HasDerivAt (fun t : ℝ => u₀ + t • du₀) du₀ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const du₀).const_add u₀
  have h2 : HasDerivAt (fun t : ℝ => w + t • dw) dw 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const dw).const_add w
  have hφ : HasDerivAt φ ((0, 0, du₀), dw) 0 :=
    ((hasDerivAt_const (0 : ℝ) ε).prodMk ((hasDerivAt_const (0 : ℝ) τ).prodMk h1)).prodMk h2
  have hlhs : HasDerivAt (fun t => vocKernel s (φ t))
      (vocKernelDeriv s ((ε, τ, u₀), w) ((0, 0, du₀), dw)) 0 := by
    have hfd := vocKernel_hasFDerivAt s ((ε, τ, u₀), w)
    rw [← hφ0] at hfd
    have h := hfd.comp_hasDerivAt 0 hφ
    simpa only [Function.comp_def, hφ0] using h
  let urot : ℝ → Vec 4 := fun t => (rotMat s).mulVec ((u₀ + t • du₀) + ε • (w + t • dw))
  have h2s : HasDerivAt (fun t : ℝ => ε • (w + t • dw)) (ε • dw) 0 := h2.const_smul ε
  have hlin : HasDerivAt (fun t : ℝ => (u₀ + t • du₀) + ε • (w + t • dw)) (du₀ + ε • dw) 0 :=
    h1.add h2s
  have hurot_d : HasDerivAt urot ((rotMat s).mulVec (du₀ + ε • dw)) 0 :=
    (matToCLM (rotMat s)).hasFDerivAt.comp_hasDerivAt 0 hlin
  have hurot0 : urot 0 = (rotMat s).mulVec (u₀ + ε • w) := by simp [urot]
  have hKu_d : HasDerivAt (fun t => τ • KuMat.mulVec (urot t))
      (τ • KuMat.mulVec ((rotMat s).mulVec (du₀ + ε • dw))) 0 :=
    ((matToCLM KuMat).hasFDerivAt.comp_hasDerivAt 0 hurot_d).const_smul τ
  have huP_d : HasDerivAt (fun t => (1 + ε * τ) • uPert (urot t))
      ((1 + ε * τ) • fderiv ℝ uPert ((rotMat s).mulVec (u₀ + ε • w))
        ((rotMat s).mulVec (du₀ + ε • dw))) 0 := by
    have hf : HasFDerivAt uPert (fderiv ℝ uPert (urot 0)) (urot 0) :=
      (contDiff1_uPert.differentiable (by decide) _).hasFDerivAt
    have hc := (hf.comp_hasDerivAt 0 hurot_d).const_smul (1 + ε * τ)
    rwa [hurot0] at hc
  have hrhs : HasDerivAt (fun t => vocKernel s (φ t))
      ((rotMat (-s)).mulVec (τ • KuMat.mulVec ((rotMat s).mulVec (du₀ + ε • dw)) +
        (1 + ε * τ) • fderiv ℝ uPert ((rotMat s).mulVec (u₀ + ε • w))
          ((rotMat s).mulVec (du₀ + ε • dw)))) 0 :=
    (matToCLM (rotMat (-s))).hasFDerivAt.comp_hasDerivAt 0 (hKu_d.add huP_d)
  exact hlhs.unique hrhs

/-- Continuous linear map embedding `(dτ, dy) : ℝ × Vec 3` into `Param4` at `ε = 0`. -/
private noncomputable def sectionParamCLM : (ℝ × Vec 3) →L[ℝ] Param4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => (0, q.1, (1 : Fin 4).insertNth (α := fun _ => ℝ) 0 q.2)
      map_add' := fun x y => by
        apply Prod.ext
        · simp
        · apply Prod.ext
          · rfl
          · funext i
            refine (1 : Fin 4).succAboveCases ?_ ?_ i
            · simp
            · intro a; simp
      map_smul' := fun c x => by
        apply Prod.ext
        · simp
        · apply Prod.ext
          · simp
          · funext i
            refine (1 : Fin 4).succAboveCases ?_ ?_ i
            · simp
            · intro a; simp }

/-- Continuous linear map embedding `(ε, (τ, y))` into `Param4`. -/
private noncomputable def embedParamCLM : (ℝ × (ℝ × Vec 3)) →L[ℝ] Param4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => (z.1, z.2.1, (1 : Fin 4).insertNth (α := fun _ => ℝ) 0 z.2.2)
      map_add' := fun x y => by
        apply Prod.ext
        · rfl
        · apply Prod.ext
          · rfl
          · funext i
            refine (1 : Fin 4).succAboveCases ?_ ?_ i
            · simp
            · intro a; simp
      map_smul' := fun c x => by
        apply Prod.ext
        · simp
        · apply Prod.ext
          · simp
          · funext i
            refine (1 : Fin 4).succAboveCases ?_ ?_ i
            · simp
            · intro a; simp }

/-- Lemma A1: Apply `volterra_implicit_flow` and finite-dimensional section IFT to obtain a
continuous curve `p_sol ε = (ε, τ(ε), u₀(ε)) → (0, 0, uStar)` solving `U(p_sol ε)(2π) = 0`. -/
private theorem exists_voc_section_curve :
    ∃ (U : Param4 → PathSpace (2 * Real.pi) 4)
      (L : Param4 → (Param4 →L[ℝ] PathSpace (2 * Real.pi) 4))
      (p_sol : ℝ → Param4),
      (∀ᶠ ε in nhds (0 : ℝ),
        (p_sol ε).1 = ε ∧
        (∀ t : Set.Icc (0 : ℝ) (2 * Real.pi),
          U (p_sol ε) t = ∫ s in (0 : ℝ)..(t : ℝ),
            vocKernel s (p_sol ε, U (p_sol ε) (Set.projIcc 0 (2 * Real.pi) two_pi_nonneg s))) ∧
        (∀ (dp : Param4) (t : Set.Icc (0 : ℝ) (2 * Real.pi)),
          L (p_sol ε) dp t = ∫ s in (0 : ℝ)..(t : ℝ),
            vocKernelDeriv s (p_sol ε, U (p_sol ε) (Set.projIcc 0 (2 * Real.pi) two_pi_nonneg s))
              (dp, L (p_sol ε) dp (Set.projIcc 0 (2 * Real.pi) two_pi_nonneg s))) ∧
        U (p_sol ε) ⟨2 * Real.pi, ⟨two_pi_nonneg, le_rfl⟩⟩ = 0) ∧
      Tendsto p_sol (nhds 0) (nhds (0, 0, uStar)) ∧
      Tendsto (fun ε => U (p_sol ε)) (nhds 0) (nhds (U (0, 0, uStar))) ∧
      Tendsto (fun ε => (evalPathCLM (T := 2 * Real.pi) (n := 4) ⟨2 * Real.pi, ⟨two_pi_nonneg, le_rfl⟩⟩).comp (L (p_sol ε)))
        (nhds 0) (nhds ((evalPathCLM (T := 2 * Real.pi) (n := 4) ⟨2 * Real.pi, ⟨two_pi_nonneg, le_rfl⟩⟩).comp (L (0, 0, uStar)))) ∧
      ((evalPathCLM (T := 2 * Real.pi) (n := 4) ⟨2 * Real.pi, ⟨two_pi_nonneg, le_rfl⟩⟩).comp (L (0, 0, uStar))).comp
        sectionParamCLM = FavgSectionDerivCLM := by
  have hg_cont : Continuous (Function.uncurry vocKernel) := contDiff1_vocKernel.continuous
  have hw₀_int_cont : Continuous (fun σ : ℝ => vocKernel σ ((0, 0, uStar), 0)) :=
    continuous_uncurry_comp hg_cont continuous_id continuous_const
  let w₀ : PathSpace (2 * Real.pi) 4 :=
    mkPath (fun t : Set.Icc (0 : ℝ) (2 * Real.pi) => ∫ σ in (0 : ℝ)..t.1, vocKernel σ ((0, 0, uStar), 0))
      ((continuous_primitive_of_continuous hw₀_int_cont).comp continuous_subtype_val)
  have hw₀_sol : ∀ t : Set.Icc (0 : ℝ) (2 * Real.pi),
      w₀ t = (0 : Vec 4) +
        ∫ s in (0 : ℝ)..(t : ℝ), vocKernel s ((0, 0, uStar), w₀ (Set.projIcc 0 (2 * Real.pi) two_pi_nonneg s)) :=
    fun t => by
      rw [zero_add]
      change (∫ s in (0 : ℝ)..t.1, vocKernel s ((0, 0, uStar), 0)) = _
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp [vocKernel]
  obtain ⟨U, L, hU₀, hflow⟩ := volterra_implicit_flow two_pi_nonneg
    vocKernel vocKernelDeriv hg_cont continuous_vocKernelDeriv vocKernel_hasFDerivAt
    (fun _ => (0 : Vec 4)) (fun _ => 0) continuous_const
    (fun p => hasStrictFDerivAt_const (0 : Vec 4) p) (0, 0, uStar) w₀ hw₀_sol
  let evalEnd : PathSpace (2 * Real.pi) 4 →L[ℝ] Vec 4 :=
    evalPathCLM (T := 2 * Real.pi) (n := 4) ⟨2 * Real.pi, ⟨two_pi_nonneg, le_rfl⟩⟩
  let W : Param4 → Vec 4 := fun p => evalEnd (U p)
  let DW : Param4 → (Param4 →L[ℝ] Vec 4) := fun p => evalEnd.comp (L p)
  have hval_sec₀ : sectionParamCLM (0, yStar) = (0, 0, uStar) := by
    change (0, 0, (1 : Fin 4).insertNth (α := fun _ => ℝ) 0 yStar) = (0, 0, uStar)
    rw [insertNth_yStar]
  have hW_zero_eq : ∀ᶠ q : ℝ × Vec 3 in nhds (0, yStar),
      W (sectionParamCLM q) = Favg q.1 ((1 : Fin 4).insertNth (α := fun _ => ℝ) 0 q.2) := by
    have htend : Tendsto sectionParamCLM (nhds (0, yStar)) (nhds (0, 0, uStar)) := by
      rw [← hval_sec₀]; exact sectionParamCLM.continuous.continuousAt
    filter_upwards [htend.eventually hflow] with q hq
    have hsol := hq.1 ⟨2 * Real.pi, ⟨two_pi_nonneg, le_rfl⟩⟩
    change U (sectionParamCLM q) ⟨2 * Real.pi, ⟨two_pi_nonneg, le_rfl⟩⟩ = _
    rw [hsol, zero_add]
    have hcongr : (∫ s in (0 : ℝ)..(2 * Real.pi),
        vocKernel s (sectionParamCLM q, U (sectionParamCLM q) (Set.projIcc 0 (2 * Real.pi) two_pi_nonneg s))) =
        ∫ s in (0 : ℝ)..(2 * Real.pi),
          (rotMat (-s)).mulVec (q.1 • KuMat.mulVec ((rotMat s).mulVec
            ((1 : Fin 4).insertNth (α := fun _ => ℝ) 0 q.2)) +
            uPert ((rotMat s).mulVec ((1 : Fin 4).insertNth (α := fun _ => ℝ) 0 q.2))) := by
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp [vocKernel, sectionParamCLM]
    rw [hcongr, integral_avg_eq]
  have hflow_at₀ := hflow.self_of_nhds
  have hW_deriv₀ : HasStrictFDerivAt W (DW (0, 0, uStar)) (0, 0, uStar) :=
    evalEnd.hasStrictFDerivAt.comp (0, 0, uStar) hflow_at₀.2.1
  have hDW_sec_eq : (DW (0, 0, uStar)).comp sectionParamCLM = FavgSectionDerivCLM := by
    have hW_at : HasStrictFDerivAt W (DW (0, 0, uStar)) (sectionParamCLM (0, yStar)) := by
      rw [hval_sec₀]; exact hW_deriv₀
    have h1 : HasStrictFDerivAt (fun q : ℝ × Vec 3 => W (sectionParamCLM q))
        ((DW (0, 0, uStar)).comp sectionParamCLM) (0, yStar) :=
      hW_at.comp (0, yStar) sectionParamCLM.hasStrictFDerivAt
    have h2 : HasStrictFDerivAt (fun q : ℝ × Vec 3 => W (sectionParamCLM q))
        FavgSectionDerivCLM (0, yStar) :=
      hasStrictFDerivAt_Favg_section.congr_of_eventuallyEq (hW_zero_eq.mono fun _ h => h.symm)
    exact h1.hasFDerivAt.unique h2.hasFDerivAt
  let Ψ_sec : ℝ × (ℝ × Vec 3) → ℝ × Vec 4 := fun z => (z.1, W (embedParamCLM z))
  let B_eps : ℝ →L[ℝ] Vec 4 :=
    (DW (0, 0, uStar)).comp (embedParamCLM.comp (ContinuousLinearMap.inl ℝ ℝ (ℝ × Vec 3)))
  let DΨ_cle : (ℝ × (ℝ × Vec 3)) ≃L[ℝ] (ℝ × Vec 4) :=
    (LinearEquiv.toContinuousLinearEquiv
      { toFun := fun z => (z.1, B_eps z.1 + FavgSectionDerivCLE z.2)
        invFun := fun z => (z.1, FavgSectionDerivCLE.symm (z.2 - B_eps z.1))
        left_inv := fun z => by
          apply Prod.ext
          · rfl
          · simp
        right_inv := fun z => by
          apply Prod.ext
          · rfl
          · simp
        map_add' := fun x y => by
          apply Prod.ext
          · rfl
          · simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
        map_smul' := fun c x => by
          apply Prod.ext
          · simp
          · simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, map_smul, smul_add] })
  have hembed₀ : embedParamCLM (0, (0, yStar)) = (0, 0, uStar) := by
    change (0, 0, (1 : Fin 4).insertNth (α := fun _ => ℝ) 0 yStar) = (0, 0, uStar)
    rw [insertNth_yStar]
  have hΨ_deriv : HasStrictFDerivAt Ψ_sec (DΨ_cle : (ℝ × (ℝ × Vec 3)) →L[ℝ] (ℝ × Vec 4))
      (0, (0, yStar)) := by
    have h1 : HasStrictFDerivAt (fun z : ℝ × (ℝ × Vec 3) => z.1)
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × Vec 3)) (0, (0, yStar)) := hasStrictFDerivAt_fst
    have hW_at2 : HasStrictFDerivAt W (DW (0, 0, uStar)) (embedParamCLM (0, (0, yStar))) := by
      rw [hembed₀]; exact hW_deriv₀
    have h2 : HasStrictFDerivAt (fun z : ℝ × (ℝ × Vec 3) => W (embedParamCLM z))
        ((DW (0, 0, uStar)).comp embedParamCLM) (0, (0, yStar)) :=
      hW_at2.comp (0, (0, yStar)) embedParamCLM.hasStrictFDerivAt
    have hprod := h1.prodMk h2
    have hclm_eq : (ContinuousLinearMap.fst ℝ ℝ (ℝ × Vec 3)).prod ((DW (0, 0, uStar)).comp embedParamCLM) =
        (DΨ_cle : (ℝ × (ℝ × Vec 3)) →L[ℝ] (ℝ × Vec 4)) := by
      apply ContinuousLinearMap.ext
      rintro ⟨dε, dq⟩
      apply Prod.ext
      · rfl
      · change DW (0, 0, uStar) (embedParamCLM (dε, dq)) = B_eps dε + FavgSectionDerivCLM dq
        rw [← hDW_sec_eq]
        have hsplit : embedParamCLM (dε, dq) = embedParamCLM (dε, 0) + sectionParamCLM dq := by
          apply Prod.ext
          · simp [embedParamCLM, sectionParamCLM]
          · apply Prod.ext
            · simp [embedParamCLM, sectionParamCLM]
            · funext i
              refine (1 : Fin 4).succAboveCases ?_ ?_ i
              · simp [embedParamCLM, sectionParamCLM]
              · intro a; simp [embedParamCLM, sectionParamCLM]
        rw [hsplit, map_add]; rfl
    rwa [hclm_eq] at hprod
  have hΨ₀ : Ψ_sec (0, (0, yStar)) = (0, 0) := by
    apply Prod.ext
    · rfl
    · change W (embedParamCLM (0, (0, yStar))) = 0
      rw [hembed₀, ← hval_sec₀]
      have h0 := hW_zero_eq.self_of_nhds
      rw [insertNth_yStar] at h0
      exact h0.trans Favg_uStar
  let e_sec := hΨ_deriv.toOpenPartialHomeomorph Ψ_sec
  let q_sol : ℝ → ℝ × Vec 3 := fun ε => (e_sec.symm (ε, 0)).2
  let p_sol : ℝ → Param4 := fun ε => embedParamCLM (ε, q_sol ε)
  have hmem_tgt : ((0 : ℝ), (0 : Vec 4)) ∈ e_sec.target := by
    rw [← hΨ₀]; exact hΨ_deriv.image_mem_toOpenPartialHomeomorph_target
  have hq₀ : q_sol 0 = (0, yStar) := by
    have hinv : e_sec.symm (0, 0) = (0, (0, yStar)) := by
      rw [← hΨ₀]; exact hΨ_deriv.localInverse_apply_image
    exact congrArg Prod.snd hinv
  have hp₀_eq : p_sol 0 = (0, 0, uStar) := by simp only [p_sol, hq₀, hembed₀]
  have hpair_cont : ContinuousAt (fun ε : ℝ => (ε, (0 : Vec 4))) 0 :=
    continuousAt_id.prodMk continuousAt_const
  have he_cont : ContinuousAt e_sec.symm ((fun ε : ℝ => (ε, (0 : Vec 4))) 0) :=
    e_sec.continuousOn_symm.continuousAt (e_sec.open_target.mem_nhds hmem_tgt)
  have hq_cont : ContinuousAt q_sol 0 :=
    continuous_snd.continuousAt.comp
      (ContinuousAt.comp (g := e_sec.symm) (f := fun ε : ℝ => (ε, (0 : Vec 4))) he_cont hpair_cont)
  have hp_tendsto : Tendsto p_sol (nhds 0) (nhds (0, 0, uStar)) := by
    rw [← hp₀_eq]
    exact embedParamCLM.continuous.continuousAt.comp (continuousAt_id.prodMk hq_cont)
  have hW_zero_eps : ∀ᶠ ε in nhds (0 : ℝ), W (p_sol ε) = 0 := by
    have hopen : IsOpen {ε : ℝ | (ε, (0 : Vec 4)) ∈ e_sec.target} :=
      e_sec.open_target.preimage (continuous_id.prodMk continuous_const)
    filter_upwards [hopen.mem_nhds hmem_tgt] with ε hε
    have hright : Ψ_sec (e_sec.symm (ε, 0)) = (ε, 0) := e_sec.right_inv hε
    have hfst : (e_sec.symm (ε, 0)).1 = ε := congrArg Prod.fst hright
    have heq : e_sec.symm (ε, 0) = (ε, q_sol ε) := Prod.ext hfst rfl
    rw [heq] at hright
    exact congrArg Prod.snd hright
  have hDW_cont₀ : ContinuousAt DW (0, 0, uStar) :=
    ((ContinuousLinearMap.compL ℝ Param4 (PathSpace (2 * Real.pi) 4) (Vec 4)) evalEnd).continuous.continuousAt.comp
      hflow_at₀.2.2.1
  have hU_tendsto : Tendsto (fun ε => U (p_sol ε)) (nhds 0) (nhds (U (0, 0, uStar))) :=
    hflow_at₀.2.1.continuousAt.tendsto.comp hp_tendsto
  have hDW_tendsto : Tendsto (fun ε => DW (p_sol ε)) (nhds 0) (nhds (DW (0, 0, uStar))) :=
    hDW_cont₀.tendsto.comp hp_tendsto
  refine ⟨U, L, p_sol, ?_, hp_tendsto, hU_tendsto, hDW_tendsto, hDW_sec_eq⟩
  filter_upwards [hp_tendsto.eventually hflow, hW_zero_eps] with ε hfl hW0
  refine ⟨rfl, fun t => by simpa using hfl.1 t, fun dp t => by simpa using hfl.2.2.2 dp t, hW0⟩

/-- Lemma A2: Pick a concrete small `ε > 0` satisfying all smoothness, Gershgorin, and box bounds. -/
private theorem exists_voc_periodic_param :
    ∃ (ε τ : ℝ) (u₀ : Vec 4) (w_path : PathSpace (2 * Real.pi) 4)
      (L_p : Param4 →L[ℝ] PathSpace (2 * Real.pi) 4),
      0 < ε ∧
      IsSmoothGeneralKinetics (pathNetwork 4) (pathRates4 ε) ∧
      (∀ t : Set.Icc (0 : ℝ) (2 * Real.pi),
        w_path t = ∫ s in (0 : ℝ)..(t : ℝ),
          vocKernel s ((ε, τ, u₀), w_path (Set.projIcc 0 (2 * Real.pi) two_pi_nonneg s))) ∧
      w_path ⟨2 * Real.pi, ⟨two_pi_nonneg, le_rfl⟩⟩ = 0 ∧
      (∀ (dp : Param4) (t : Set.Icc (0 : ℝ) (2 * Real.pi)),
        L_p dp t = ∫ s in (0 : ℝ)..(t : ℝ),
          vocKernelDeriv s ((ε, τ, u₀), w_path (Set.projIcc 0 (2 * Real.pi) two_pi_nonneg s))
            (dp, L_p dp (Set.projIcc 0 (2 * Real.pi) two_pi_nonneg s))) ∧
      1 / 2 < 1 + ε * τ ∧
      uField ε u₀ 1 ≠ 0 ∧
      (∀ i : Fin 3, ∑ j : Fin 3,
        |(QmatInv * (Matrix.of (fun a b : Fin 3 =>
            L_p (0, 0, Pi.single ((1 : Fin 4).succAbove b) 1) ⟨2 * Real.pi, ⟨two_pi_nonneg, le_rfl⟩⟩ ((1 : Fin 4).succAbove a) -
              (uField ε u₀ ((1 : Fin 4).succAbove a) / uField ε u₀ 1) *
                L_p (0, 0, Pi.single ((1 : Fin 4).succAbove b) 1) ⟨2 * Real.pi, ⟨two_pi_nonneg, le_rfl⟩⟩ 1) -
          B0Mat) * Qmat) i j| < (2 * Real.pi * (3 / 16)) / 2) ∧
      (∀ i : Fin 3, ε * (|Lambda0 i| + (2 * Real.pi * (3 / 16)) / 2) < 1) ∧
      ‖u₀ - uStar‖ + ε * ‖w_path‖ < 1 / 16 := by
  obtain ⟨U, L, p_sol, hcurve, hp_tendsto, hU_tendsto, hDW_tendsto, hDW_sec_eq⟩ :=
    exists_voc_section_curve
  let evalEnd : PathSpace (2 * Real.pi) 4 →L[ℝ] Vec 4 :=
    evalPathCLM (T := 2 * Real.pi) (n := 4) ⟨2 * Real.pi, ⟨two_pi_nonneg, le_rfl⟩⟩
  let DW : Param4 → (Param4 →L[ℝ] Vec 4) := fun p => evalEnd.comp (L p)
  let v_sol : ℝ → Vec 4 := fun ε => uField (p_sol ε).1 (p_sol ε).2.2
  have hv_tendsto : Tendsto v_sol (nhds 0) (nhds (KuMat.mulVec uStar)) := by
    have hcont : Continuous (fun p : Param4 => uField p.1 p.2.2) := by
      unfold uField
      exact ((matToCLM KuMat).continuous.comp (continuous_snd.comp continuous_snd)).add
        (continuous_fst.smul (contDiff1_uPert.continuous.comp (continuous_snd.comp continuous_snd)))
    have hval : uField 0 uStar = KuMat.mulVec uStar := by simp [uField]
    rw [← hval]
    exact hcont.continuousAt.tendsto.comp hp_tendsto
  let j₁ : Fin 4 := 1
  have hv0_1 : (KuMat.mulVec uStar) j₁ = 2 := by rw [KuMat_mulVec_uStar]; rfl
  let B_sol : ℝ → Mat 3 := fun ε a b =>
    DW (p_sol ε) (0, 0, Pi.single (j₁.succAbove b) 1) (j₁.succAbove a) -
      (v_sol ε (j₁.succAbove a) / v_sol ε j₁) *
        DW (p_sol ε) (0, 0, Pi.single (j₁.succAbove b) 1) j₁
  have hB_tendsto : ∀ a b : Fin 3, Tendsto (fun ε => B_sol ε a b) (nhds 0) (nhds (B0Mat a b)) := by
    intro a b
    have hsingle_eq : ((0 : ℝ), (0 : ℝ), Pi.single (j₁.succAbove b) (1 : ℝ)) =
        sectionParamCLM (0, Pi.single b 1) := by
      apply Prod.ext
      · rfl
      · apply Prod.ext
        · rfl
        · funext i
          refine j₁.succAboveCases ?_ ?_ i
          · dsimp only
            rw [Pi.single_eq_of_ne (Fin.succAbove_ne j₁ b).symm]
            simp [j₁, sectionParamCLM]
          · intro k; simp [j₁, sectionParamCLM, Pi.single_apply]
    have hlim : DW (0, 0, uStar) (0, 0, Pi.single (j₁.succAbove b) 1) =
        FavgSectionDerivCLM (0, Pi.single b 1) := by
      rw [hsingle_eq, ← hDW_sec_eq]; rfl
    have h1 : Tendsto (fun ε => DW (p_sol ε) (0, 0, Pi.single (j₁.succAbove b) 1) (j₁.succAbove a))
        (nhds 0) (nhds (FavgSectionDerivCLM (0, Pi.single b 1) (j₁.succAbove a))) := by
      rw [← hlim]
      exact ((continuous_apply (j₁.succAbove a)).continuousAt.comp
        ((ContinuousLinearMap.apply ℝ (Vec 4) (0, 0, Pi.single (j₁.succAbove b) 1)).continuous.continuousAt)).tendsto.comp
        hDW_tendsto
    have h2 : Tendsto (fun ε => DW (p_sol ε) (0, 0, Pi.single (j₁.succAbove b) 1) j₁)
        (nhds 0) (nhds (FavgSectionDerivCLM (0, Pi.single b 1) j₁)) := by
      rw [← hlim]
      exact ((continuous_apply j₁).continuousAt.comp
        ((ContinuousLinearMap.apply ℝ (Vec 4) (0, 0, Pi.single (j₁.succAbove b) 1)).continuous.continuousAt)).tendsto.comp
        hDW_tendsto
    have h3 : Tendsto (fun ε => v_sol ε (j₁.succAbove a) / v_sol ε j₁)
        (nhds 0) (nhds ((KuMat.mulVec uStar) (j₁.succAbove a) / (KuMat.mulVec uStar) j₁)) := by
      refine ((continuous_apply (j₁.succAbove a)).continuousAt.tendsto.comp hv_tendsto).div
        ((continuous_apply j₁).continuousAt.tendsto.comp hv_tendsto) ?_
      rw [hv0_1]; norm_num
    rw [B0Mat_eq_reduced_FavgDeriv a b]
    exact h1.sub (h3.mul h2)
  let E_sol : ℝ → Mat 3 := fun ε => QmatInv * (B_sol ε - B0Mat) * Qmat
  have hE_tendsto : ∀ i j : Fin 3, Tendsto (fun ε => E_sol ε i j) (nhds 0) (nhds 0) := by
    intro i j
    have hzero : (QmatInv * (B0Mat - B0Mat) * Qmat) i j = 0 := by simp
    conv_rhs => rw [← hzero]
    simp only [E_sol, Matrix.mul_apply, Matrix.sub_apply]
    refine tendsto_finsetSum _ fun k _ => Tendsto.mul ?_ tendsto_const_nhds
    refine tendsto_finsetSum _ fun m _ =>
      tendsto_const_nhds.mul ((hB_tendsto m k).sub (tendsto_const_nhds (x := B0Mat m k)))
  obtain ⟨ε_max, hε_max_pos, hrates_smooth⟩ := pathRates4_isSmoothGeneral
  have hc1 : ∀ᶠ ε in nhds (0 : ℝ), ε < ε_max := Iio_mem_nhds hε_max_pos
  have hc4 : ∀ᶠ ε in nhds (0 : ℝ), 1 / 2 < 1 + ε * (p_sol ε).2.1 := by
    have hτ : Tendsto (fun ε : ℝ => (p_sol ε).2.1) (nhds 0) (nhds 0) :=
      (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hp_tendsto
    have ht : Tendsto (fun ε : ℝ => 1 + ε * (p_sol ε).2.1) (nhds 0) (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_id (x := nhds (0 : ℝ))).mul hτ)
    exact ht.eventually (Ioi_mem_nhds (by norm_num))
  have hc5 : ∀ᶠ ε in nhds (0 : ℝ), v_sol ε j₁ ≠ 0 := by
    have ht : Tendsto (fun ε => v_sol ε j₁) (nhds 0) (nhds 2) := by
      rw [← hv0_1]; exact (continuous_apply j₁).continuousAt.tendsto.comp hv_tendsto
    exact ht.eventually (isOpen_ne.mem_nhds (by norm_num : (2 : ℝ) ≠ 0))
  have hc6 : ∀ᶠ ε in nhds (0 : ℝ), ∀ i : Fin 3, ∑ j : Fin 3, |E_sol ε i j| < (2 * Real.pi * (3 / 16)) / 2 := by
    rw [eventually_all]
    intro i
    have ht : Tendsto (fun ε => ∑ j : Fin 3, |E_sol ε i j|) (nhds 0) (nhds 0) := by
      simpa using tendsto_finsetSum Finset.univ fun j _ => (hE_tendsto i j).abs
    exact ht.eventually (Iio_mem_nhds (by positivity))
  have hc7 : ∀ᶠ ε in nhds (0 : ℝ), ∀ i : Fin 3, |ε| * (|Lambda0 i| + (2 * Real.pi * (3 / 16)) / 2) < 1 := by
    rw [eventually_all]
    intro i
    have ht : Tendsto (fun ε : ℝ => |ε| * (|Lambda0 i| + (2 * Real.pi * (3 / 16)) / 2)) (nhds 0) (nhds 0) := by
      simpa using (tendsto_id (x := nhds (0 : ℝ))).abs.mul
        (tendsto_const_nhds (x := |Lambda0 i| + (2 * Real.pi * (3 / 16)) / 2))
    exact ht.eventually (Iio_mem_nhds (by norm_num))
  have hc8 : ∀ᶠ ε in nhds (0 : ℝ), ‖(p_sol ε).2.2 - uStar‖ + |ε| * ‖U (p_sol ε)‖ < 1 / 16 := by
    have hu : Tendsto (fun ε => (p_sol ε).2.2) (nhds 0) (nhds uStar) :=
      (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hp_tendsto
    have ht1 : Tendsto (fun ε => ‖(p_sol ε).2.2 - uStar‖) (nhds 0) (nhds 0) := by
      simpa using (hu.sub (tendsto_const_nhds (x := uStar))).norm
    have ht2 : Tendsto (fun ε => |ε| * ‖U (p_sol ε)‖) (nhds 0) (nhds 0) := by
      simpa using (tendsto_id (x := nhds (0 : ℝ))).abs.mul hU_tendsto.norm
    have ht : Tendsto (fun ε => ‖(p_sol ε).2.2 - uStar‖ + |ε| * ‖U (p_sol ε)‖) (nhds 0) (nhds 0) := by
      simpa using ht1.add ht2
    exact ht.eventually (Iio_mem_nhds (by norm_num))
  have hall := hc1.and (hcurve.and (hc4.and (hc5.and (hc6.and (hc7.and hc8)))))
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.eventually_nhds_iff.mp hall
  set ε : ℝ := r / 2
  have hε_eq : ε = r / 2 := rfl
  have hε_pos : 0 < ε := by linarith
  have hε_mem : dist ε 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; linarith
  obtain ⟨hε_lt_max, ⟨hp1, hU_sol, hL_sol, hW_zero⟩, hα_gt, hv_ne, hE_bd, hΛ_small, hclose_u⟩ :=
    hr_ball hε_mem
  have hp_eq : p_sol ε = (ε, (p_sol ε).2.1, (p_sol ε).2.2) := Prod.ext hp1 rfl
  refine ⟨ε, (p_sol ε).2.1, (p_sol ε).2.2, U (p_sol ε), L (p_sol ε), hε_pos,
    hrates_smooth ε hε_pos hε_lt_max, ?_, hW_zero, ?_, hα_gt, ?_, ?_, ?_, ?_⟩
  · intro t; rw [← hp_eq]; exact hU_sol t
  · intro dp t; rw [← hp_eq]; exact hL_sol dp t
  · simpa [v_sol, hp1] using hv_ne
  · intro i
    have hB_eq : Matrix.of (fun a b : Fin 3 =>
        L (p_sol ε) (0, 0, Pi.single ((1 : Fin 4).succAbove b) 1) ⟨2 * Real.pi, ⟨two_pi_nonneg, le_rfl⟩⟩ ((1 : Fin 4).succAbove a) -
          (uField ε (p_sol ε).2.2 ((1 : Fin 4).succAbove a) / uField ε (p_sol ε).2.2 1) *
            L (p_sol ε) (0, 0, Pi.single ((1 : Fin 4).succAbove b) 1) ⟨2 * Real.pi, ⟨two_pi_nonneg, le_rfl⟩⟩ 1) =
        B_sol ε := by
      ext a b
      simp [B_sol, DW, evalEnd, v_sol, hp1, j₁]
    rw [hB_eq]
    exact hE_bd i
  · intro i; simpa [abs_of_pos hε_pos] using hΛ_small i
  · simpa [abs_of_pos hε_pos] using hclose_u

/-- Lemma B: Entrywise bound `|(Umat * rotMat s) a b| ≤ 1`. -/
private theorem abs_Umat_mul_rotMat_le_one (s : ℝ) (a b : Fin 4) :
    |(Umat * rotMat s) a b| ≤ 1 := by
  have hc1 : |Real.cos s| ≤ 1 := Real.abs_cos_le_one _
  have hs1 : |Real.sin s| ≤ 1 := Real.abs_sin_le_one _
  have hc3 : |Real.cos (3 * s)| ≤ 1 := Real.abs_cos_le_one _
  have hs3 : |Real.sin (3 * s)| ≤ 1 := Real.abs_sin_le_one _
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_lt : Real.sqrt 3 < 2 := by
    have h1 : Real.sqrt 3 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases a <;> fin_cases b <;> dsimp only <;>
    simp [Umat, rotMat, abs_mul, abs_div, abs_neg, abs_of_pos hs3_pos] <;>
    nlinarith

/-- Lemma C1: From a periodic variation-of-constants solution `w_path`, construct the global
`2π`-periodic modal orbit `u_ext` solving `u_ext'(s) = (1 + ε τ) • uField ε (u_ext s)`. -/
private theorem build_modal_orbit
    (ε τ : ℝ) (u₀ : Vec 4) (hε_pos : 0 < ε)
    (w_path : PathSpace (2 * Real.pi) 4)
    (hw_sol : ∀ t : Set.Icc (0 : ℝ) (2 * Real.pi),
      w_path t = ∫ s in (0 : ℝ)..(t : ℝ),
        vocKernel s ((ε, τ, u₀), w_path (Set.projIcc 0 (2 * Real.pi) two_pi_nonneg s)))
    (hw_end : w_path ⟨2 * Real.pi, ⟨two_pi_nonneg, le_rfl⟩⟩ = 0) :
    ∃ u_ext : ℝ → Vec 4,
      u_ext 0 = u₀ ∧
      (∀ s : ℝ, u_ext (s + 2 * Real.pi) = u_ext s) ∧
      (∀ (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) (2 * Real.pi)),
        u_ext s = (rotMat s).mulVec (u₀ + ε • w_path ⟨s, hs⟩)) ∧
      (∀ s : ℝ, HasDerivAt u_ext ((1 + ε * τ) • uField ε (u_ext s)) s) ∧
      (∀ s : ℝ, ∀ i : Fin 4,
        |(Umat.mulVec (u_ext s)) i - zStar s i| ≤ 4 * (‖u₀ - uStar‖ + ε * ‖w_path‖)) := by
  have hT₂_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hg_cont : Continuous (Function.uncurry vocKernel) := contDiff1_vocKernel.continuous
  let w_ext : ℝ → Vec 4 := fun s =>
    ∫ σ in (0 : ℝ)..s, vocKernel σ ((ε, τ, u₀), w_path (Set.projIcc 0 (2 * Real.pi) two_pi_nonneg σ))
  have hw_int_cont : Continuous (fun σ : ℝ =>
      vocKernel σ ((ε, τ, u₀), w_path (Set.projIcc 0 (2 * Real.pi) two_pi_nonneg σ))) :=
    continuous_uncurry_comp hg_cont continuous_id
      (continuous_const.prodMk (w_path.continuous.comp continuous_projIcc))
  have hw_ext_eq : ∀ s : Set.Icc (0 : ℝ) (2 * Real.pi), w_ext s.1 = w_path s := fun s => (hw_sol s).symm
  have hw_ext_0 : w_ext 0 = 0 := by simp [w_ext]
  have hw_ext_end : w_ext (2 * Real.pi) = 0 := by
    rw [hw_ext_eq ⟨2 * Real.pi, ⟨two_pi_nonneg, le_rfl⟩⟩]; exact hw_end
  have hw_ext_deriv : ∀ s : ℝ,
      HasDerivAt w_ext (vocKernel s ((ε, τ, u₀), w_path (Set.projIcc 0 (2 * Real.pi) two_pi_nonneg s))) s :=
    fun s => hasDerivAt_integral_of_continuous hw_int_cont s
  let u_smooth : ℝ → Vec 4 := fun s => (rotMat s).mulVec (u₀ + ε • w_ext s)
  have hu_smooth_deriv : ∀ s ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      HasDerivAt u_smooth ((1 + ε * τ) • uField ε (u_smooth s)) s := fun s hs => by
    have h1 : HasDerivAt (fun r => u₀ + ε • w_ext r)
        (ε • vocKernel s ((ε, τ, u₀), w_path (Set.projIcc 0 (2 * Real.pi) two_pi_nonneg s))) s :=
      ((hw_ext_deriv s).const_smul ε).const_add u₀
    have h2 : HasDerivAt u_smooth
        ((KuMat * rotMat s).mulVec (u₀ + ε • w_ext s) +
          (rotMat s).mulVec (ε • vocKernel s ((ε, τ, u₀), w_path (Set.projIcc 0 (2 * Real.pi) two_pi_nonneg s)))) s := by
      rw [hasDerivAt_pi]
      intro i
      rw [Pi.add_apply]
      simp only [u_smooth, Matrix.mulVec, dotProduct]
      have hsum : HasDerivAt (fun r => ∑ j : Fin 4, rotMat r i j * (u₀ + ε • w_ext r) j)
          (∑ j : Fin 4, ((KuMat * rotMat s) i j * (u₀ + ε • w_ext s) j +
            rotMat s i j * (ε • vocKernel s ((ε, τ, u₀), w_path (Set.projIcc 0 (2 * Real.pi) two_pi_nonneg s))) j)) s :=
        HasDerivAt.fun_sum fun j _ => (rotMat_hasDerivAt s i j).mul ((hasDerivAt_pi.mp h1) j)
      simpa only [Finset.sum_add_distrib] using hsum
    have hproj : w_path (Set.projIcc 0 (2 * Real.pi) two_pi_nonneg s) = w_ext s := by
      rw [Set.projIcc_of_mem two_pi_nonneg hs, hw_ext_eq ⟨s, hs⟩]
    have hrhs_eq : (KuMat * rotMat s).mulVec (u₀ + ε • w_ext s) +
        (rotMat s).mulVec (ε • vocKernel s ((ε, τ, u₀), w_path (Set.projIcc 0 (2 * Real.pi) two_pi_nonneg s))) =
        (1 + ε * τ) • uField ε (u_smooth s) := by
      rw [hproj]
      simp only [vocKernel, u_smooth, uField]
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, rotMat_mul_neg, Matrix.one_mulVec,
        Matrix.mulVec_mulVec]
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rwa [hrhs_eq] at h2
  have hu_smooth_cont : Continuous u_smooth :=
    (continuous_matToCLM rotMat rotMat_continuous).clm_apply
      ((continuous_const (y := u₀)).add
        ((continuous_const (y := ε)).smul (continuous_primitive_of_continuous hw_int_cont)))
  let u_path : PathSpace (2 * Real.pi) 4 :=
    mkPath (fun s : Set.Icc (0 : ℝ) (2 * Real.pi) => u_smooth s.1)
      (hu_smooth_cont.comp continuous_subtype_val)
  have hu_path_close : u_path ⟨2 * Real.pi, ⟨two_pi_nonneg, le_rfl⟩⟩ = u_path ⟨0, ⟨le_rfl, two_pi_nonneg⟩⟩ := by
    change u_smooth (2 * Real.pi) = u_smooth 0
    simp only [u_smooth, rotMat_two_pi, rotMat_zero, hw_ext_end, hw_ext_0, smul_zero, add_zero]
  have hu_path_sol : ∀ t : Set.Icc (0 : ℝ) (2 * Real.pi),
      u_path t = u_path ⟨0, ⟨le_rfl, two_pi_nonneg⟩⟩ +
        ∫ s in (0 : ℝ)..(t : ℝ), (1 + ε * τ) • uField ε (u_path (Set.projIcc 0 (2 * Real.pi) two_pi_nonneg s)) := by
    intro t
    funext i
    have hcont_f : Continuous (fun s : ℝ =>
        (1 + ε * τ) • uField ε (u_path (Set.projIcc 0 (2 * Real.pi) two_pi_nonneg s))) :=
      ((contDiff1_uField ε).continuous.comp (u_path.continuous.comp continuous_projIcc)).const_smul
        (1 + ε * τ)
    have hcomm : (∫ s in (0 : ℝ)..t.1,
        (1 + ε * τ) • uField ε (u_path (Set.projIcc 0 (2 * Real.pi) two_pi_nonneg s))) i =
        ∫ s in (0 : ℝ)..t.1,
          ((1 + ε * τ) • uField ε (u_path (Set.projIcc 0 (2 * Real.pi) two_pi_nonneg s))) i :=
      (ContinuousLinearMap.intervalIntegral_comp_comm (projCoord i)
        (hcont_f.intervalIntegrable 0 t.1)).symm
    simp only [Pi.add_apply]
    rw [hcomm]
    have hcongr : (∫ s in (0 : ℝ)..t.1,
        ((1 + ε * τ) • uField ε (u_path (Set.projIcc 0 (2 * Real.pi) two_pi_nonneg s))) i) =
        ∫ s in (0 : ℝ)..t.1, ((1 + ε * τ) • uField ε (u_smooth s)) i := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le t.2.1] at hs
      rw [Set.projIcc_of_mem two_pi_nonneg ⟨hs.1, le_trans hs.2 t.2.2⟩]
      rfl
    rw [hcongr]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => u_smooth s i) (f' := fun s => ((1 + ε * τ) • uField ε (u_smooth s)) i)
      (a := 0) (b := t.1)
      (fun s hs => by
        rw [Set.uIcc_of_le t.2.1] at hs
        exact (hasDerivAt_pi.mp (hu_smooth_deriv s ⟨hs.1, le_trans hs.2 t.2.2⟩)) i)
      (((continuous_apply i).comp
        (((contDiff1_uField ε).continuous.comp hu_smooth_cont).const_smul (1 + ε * τ))).intervalIntegrable
        0 t.1)
    rw [hftc]
    change u_smooth t.1 i = u_smooth 0 i + (u_smooth t.1 i - u_smooth 0 i)
    ring
  let u_ext : ℝ → Vec 4 := periodicExtend hT₂_pos u_path
  refine ⟨u_ext, ?_, periodicExtend_periodic hT₂_pos u_path, ?_, ?_, ?_⟩
  · dsimp only [u_ext]
    rw [periodicExtend_eq_on_Icc hT₂_pos u_path hu_path_close ⟨le_rfl, two_pi_nonneg⟩]
    change u_smooth 0 = u₀
    simp [u_smooth, rotMat_zero, hw_ext_0]
  · intro s hs
    dsimp only [u_ext]
    rw [periodicExtend_eq_on_Icc hT₂_pos u_path hu_path_close hs]
    change (rotMat s).mulVec (u₀ + ε • w_ext s) = _
    rw [hw_ext_eq ⟨s, hs⟩]
  · exact periodicExtend_hasDerivAt hT₂_pos (fun u => (1 + ε * τ) • uField ε u)
      ((contDiff1_uField ε).continuous.const_smul (1 + ε * τ)) u_path hu_path_sol hu_path_close
  · intro s i
    set r_s : Set.Icc (0 : ℝ) (2 * Real.pi) := periodRem hT₂_pos s
    have hu_eq : u_ext s = u_smooth r_s.1 := rfl
    have hz_per : zStar s = zStar r_s.1 := by
      have hdiff : s = r_s.1 + (⌊s / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) := by
        change s = (s - (⌊s / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi)) + (⌊s / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi)
        ring
      have hrot_per : rotMat s = rotMat r_s.1 := by
        ext a b
        have hc1 := Real.cos_add_int_mul_two_pi r_s.1 ⌊s / (2 * Real.pi)⌋
        have hs1 := Real.sin_add_int_mul_two_pi r_s.1 ⌊s / (2 * Real.pi)⌋
        have hc3 : Real.cos (3 * (r_s.1 + (⌊s / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi))) = Real.cos (3 * r_s.1) := by
          rw [show 3 * (r_s.1 + (⌊s / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi)) =
              3 * r_s.1 + ((3 * ⌊s / (2 * Real.pi)⌋ : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring]
          exact Real.cos_add_int_mul_two_pi (3 * r_s.1) (3 * ⌊s / (2 * Real.pi)⌋)
        have hs3 : Real.sin (3 * (r_s.1 + (⌊s / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi))) = Real.sin (3 * r_s.1) := by
          rw [show 3 * (r_s.1 + (⌊s / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi)) =
              3 * r_s.1 + ((3 * ⌊s / (2 * Real.pi)⌋ : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring]
          exact Real.sin_add_int_mul_two_pi (3 * r_s.1) (3 * ⌊s / (2 * Real.pi)⌋)
        conv_lhs => rw [hdiff]
        fin_cases a <;> fin_cases b <;> simp [rotMat, hc1, hs1, hc3, hs3]
      simp only [zStar, hrot_per]
    rw [hu_eq, hz_per]
    set diff_u : Vec 4 := (u₀ - uStar) + ε • w_ext r_s.1
    have hdiff_eq : Umat.mulVec (u_smooth r_s.1) - zStar r_s.1 =
        (Umat * rotMat r_s.1).mulVec diff_u := by
      simp only [u_smooth, zStar, diff_u, Matrix.mulVec_mulVec, ← Matrix.mulVec_sub]
      congr 1; abel
    have hdiff_norm : ‖diff_u‖ ≤ ‖u₀ - uStar‖ + ε * ‖w_path‖ := by
      have hw_norm : ‖w_ext r_s.1‖ ≤ ‖w_path‖ := by
        rw [hw_ext_eq r_s]
        exact BoundedContinuousFunction.norm_coe_le_norm w_path r_s
      calc ‖diff_u‖
          ≤ ‖u₀ - uStar‖ + ‖ε • w_ext r_s.1‖ := norm_add_le _ _
        _ = ‖u₀ - uStar‖ + ε * ‖w_ext r_s.1‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
        _ ≤ ‖u₀ - uStar‖ + ε * ‖w_path‖ := by gcongr
    have heq : (Umat.mulVec (u_smooth r_s.1)) i - zStar r_s.1 i =
        ∑ k : Fin 4, (Umat * rotMat r_s.1) i k * diff_u k := by
      have := congrFun hdiff_eq i
      simpa [Matrix.mulVec, dotProduct] using this
    rw [heq]
    calc |∑ k : Fin 4, (Umat * rotMat r_s.1) i k * diff_u k|
        ≤ ∑ k : Fin 4, |(Umat * rotMat r_s.1) i k * diff_u k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin 4, |(Umat * rotMat r_s.1) i k| * |diff_u k| := by
          refine Finset.sum_congr rfl fun k _ => abs_mul _ _
      _ ≤ ∑ _k : Fin 4, (1 : ℝ) * ‖diff_u‖ := by
          refine Finset.sum_le_sum fun k _ =>
            mul_le_mul (abs_Umat_mul_rotMat_le_one r_s.1 i k)
              (by simpa [Real.norm_eq_abs] using norm_le_pi_norm diff_u k) (abs_nonneg _) zero_le_one
      _ = 4 * ‖diff_u‖ := by simp
      _ ≤ 4 * (‖u₀ - uStar‖ + ε * ‖w_path‖) := by linarith

/-- Helper: pointwise derivative of a column `s ↦ R(s) (e_j + ε dw_j(s))` of the modal
fundamental matrix on `[0, 2π]`. -/
private theorem modal_monodromy_col_deriv
    (ε τ : ℝ) (u₀ : Vec 4) (s : ℝ) (w dw : Vec 4) (u : Vec 4)
    (hu : u = (rotMat s).mulVec (u₀ + ε • w))
    (dw_fn : ℝ → Vec 4) (j : Fin 4)
    (hdw_val : dw_fn s = dw)
    (hdw_d : HasDerivAt dw_fn (vocKernelDeriv s ((ε, τ, u₀), w) ((0, 0, Pi.single j 1), dw)) s)
    (i : Fin 4) :
    HasDerivAt (fun r => ((rotMat r).mulVec ((Pi.single j (1 : ℝ) : Vec 4) + ε • dw_fn r)) i)
      (((1 + ε * τ) • (jacobian (uField ε) u).mulVec
        ((rotMat s).mulVec ((Pi.single j (1 : ℝ) : Vec 4) + ε • dw))) i) s := by
  have hvec_d : HasDerivAt (fun r => (Pi.single j (1 : ℝ) : Vec 4) + ε • dw_fn r)
      (ε • vocKernelDeriv s ((ε, τ, u₀), w) ((0, 0, Pi.single j 1), dw)) s :=
    (hdw_d.const_smul ε).const_add _
  have hraw : HasDerivAt (fun r => ((rotMat r).mulVec ((Pi.single j (1 : ℝ) : Vec 4) + ε • dw_fn r)) i)
      (((KuMat * rotMat s).mulVec ((Pi.single j (1 : ℝ) : Vec 4) + ε • dw) +
        (rotMat s).mulVec (ε • vocKernelDeriv s ((ε, τ, u₀), w) ((0, 0, Pi.single j 1), dw))) i) s := by
    rw [Pi.add_apply]
    simp only [Matrix.mulVec, dotProduct]
    have hsum : HasDerivAt (fun r => ∑ k : Fin 4, rotMat r i k * ((Pi.single j (1 : ℝ) : Vec 4) + ε • dw_fn r) k)
        (∑ k : Fin 4, ((KuMat * rotMat s) i k * ((Pi.single j (1 : ℝ) : Vec 4) + ε • dw_fn s) k +
          rotMat s i k * (ε • vocKernelDeriv s ((ε, τ, u₀), w) ((0, 0, Pi.single j 1), dw)) k)) s :=
      HasDerivAt.fun_sum fun k _ => (rotMat_hasDerivAt s i k).mul ((hasDerivAt_pi.mp hvec_d) k)
    rw [hdw_val] at hsum
    simpa only [Finset.sum_add_distrib] using hsum
  set col : Vec 4 := (rotMat s).mulVec ((Pi.single j (1 : ℝ) : Vec 4) + ε • dw)
  have hfd_uField : fderiv ℝ (uField ε) u col = KuMat.mulVec col + ε • fderiv ℝ uPert u col := by
    have h1 : HasFDerivAt (fun x : Vec 4 => KuMat.mulVec x) (matToCLM KuMat) u :=
      (matToCLM KuMat).hasFDerivAt
    have h2 : HasFDerivAt (fun x : Vec 4 => ε • uPert x) (ε • fderiv ℝ uPert u) u :=
      ((contDiff1_uPert.differentiable (by decide) u).hasFDerivAt).const_smul ε
    have h3 : HasFDerivAt (uField ε) (matToCLM KuMat + ε • fderiv ℝ uPert u) u := h1.add h2
    rw [h3.fderiv]
    simp [add_apply, smul_apply]
  have hrhs_eq : ((KuMat * rotMat s).mulVec ((Pi.single j (1 : ℝ) : Vec 4) + ε • dw) +
      (rotMat s).mulVec (ε • vocKernelDeriv s ((ε, τ, u₀), w) ((0, 0, Pi.single j 1), dw))) i =
      ((1 + ε * τ) • (jacobian (uField ε) u).mulVec col) i := by
    rw [vocKernelDeriv_u_dir, jacobian_mulVec, hfd_uField, hu, Matrix.mulVec_smul]
    have hrot_cancel : ∀ x : Vec 4, (rotMat s).mulVec ((rotMat (-s)).mulVec x) = x := fun x => by
      rw [Matrix.mulVec_mulVec, rotMat_mul_neg, Matrix.one_mulVec]
    have hKu_col : (KuMat * rotMat s).mulVec ((Pi.single j (1 : ℝ) : Vec 4) + ε • dw) =
        KuMat.mulVec col := by
      simp only [col, Matrix.mulVec_mulVec]
    rw [hrot_cancel, hKu_col]
    change (KuMat.mulVec col + ε • (τ • KuMat.mulVec col +
      (1 + ε * τ) • fderiv ℝ uPert ((rotMat s).mulVec (u₀ + ε • w)) col)) i =
      ((1 + ε * τ) • (KuMat.mulVec col +
        ε • fderiv ℝ uPert ((rotMat s).mulVec (u₀ + ε • w)) col)) i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rwa [hrhs_eq] at hraw

private theorem continuous_rotMat_mulVec_add_smul {v : Vec 4} {f : ℝ → Vec 4}
    (hf : Continuous f) (ε : ℝ) (i : Fin 4) :
    Continuous (fun s => ((rotMat s).mulVec (v + ε • f s)) i) :=
  (continuous_apply i).comp ((continuous_matToCLM rotMat rotMat_continuous).clm_apply
    ((continuous_const (y := v)).add (hf.const_smul ε)))

/-- Helper: extend a smooth matrix solution `Φ_smooth` on `[0, 2π]` of `Φ' = A_u Φ`, `Φ(0) = 1`
to a global fundamental matrix `Φ_u_ext : ℝ → Mat 4` on all of `ℝ`. -/
private theorem extend_fundamental_from_smooth
    (A_u Φ_smooth : ℝ → Mat 4)
    (hA_cont : ∀ i j : Fin 4, Continuous (fun s => A_u s i j))
    (hA_per : ∀ s : ℝ, A_u (s + 2 * Real.pi) = A_u s)
    (hΦ_cont : ∀ i j : Fin 4, Continuous (fun s => Φ_smooth s i j))
    (hΦ0 : Φ_smooth 0 = 1)
    (hΦ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∀ i j : Fin 4,
      HasDerivAt (fun r => Φ_smooth r i j) ((A_u s * Φ_smooth s) i j) s) :
    ∃ Φ_ext : ℝ → Mat 4,
      Φ_ext 0 = 1 ∧
      Φ_ext (2 * Real.pi) = Φ_smooth (2 * Real.pi) ∧
      (∀ s : ℝ, ∀ i j : Fin 4, HasDerivAt (fun r => Φ_ext r i j) ((A_u s * Φ_ext s) i j) s) := by
  have hT₂_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  let Φ₀ : Set.Icc (0 : ℝ) (2 * Real.pi) → Mat 4 := fun s => Φ_smooth s.1
  have hΦ₀_int : ∀ t : Set.Icc (0 : ℝ) (2 * Real.pi), ∀ i j : Fin 4,
      Φ₀ t i j = (1 : Mat 4) i j +
        ∫ s in (0 : ℝ)..(t : ℝ), (A_u s * Φ₀ (Set.projIcc 0 (2 * Real.pi) two_pi_nonneg s)) i j := by
    intro t i j
    have hcongr : (∫ s in (0 : ℝ)..t.1, (A_u s * Φ₀ (Set.projIcc 0 (2 * Real.pi) two_pi_nonneg s)) i j) =
        ∫ s in (0 : ℝ)..t.1, (A_u s * Φ_smooth s) i j := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le t.2.1] at hs
      rw [Set.projIcc_of_mem two_pi_nonneg ⟨hs.1, le_trans hs.2 t.2.2⟩]
    rw [hcongr]
    have hcont_prod : Continuous (fun s : ℝ => (A_u s * Φ_smooth s) i j) := by
      simp only [Matrix.mul_apply]
      exact continuous_finsetSum _ fun k _ => (hA_cont i k).mul (hΦ_cont k j)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => Φ_smooth s i j) (f' := fun s => (A_u s * Φ_smooth s) i j)
      (a := 0) (b := t.1)
      (fun s hs => by
        rw [Set.uIcc_of_le t.2.1] at hs
        exact hΦ_deriv s ⟨hs.1, le_trans hs.2 t.2.2⟩ i j)
      (hcont_prod.intervalIntegrable 0 t.1)
    have h0ij : Φ_smooth 0 i j = (1 : Mat 4) i j := congrFun (congrFun hΦ0 i) j
    rw [hftc, h0ij]
    change Φ_smooth t.1 i j = _
    ring
  exact fundamental_extend hT₂_pos A_u hA_cont hA_per Φ₀ hΦ0
    (fun i j => (hΦ_cont i j).comp continuous_subtype_val) hΦ₀_int

/-- Lemma C2: Construct the global fundamental matrix `Φ_u_ext` along `u_ext` from the linearized
Volterra derivative `L_p`. -/
private theorem build_modal_monodromy
    (ε τ : ℝ) (u₀ : Vec 4)
    (w_path : PathSpace (2 * Real.pi) 4)
    (L_p : Param4 →L[ℝ] PathSpace (2 * Real.pi) 4)
    (u_ext : ℝ → Vec 4)
    (hu_ext_per : ∀ s : ℝ, u_ext (s + 2 * Real.pi) = u_ext s)
    (hu_ext_on : ∀ (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) (2 * Real.pi)),
      u_ext s = (rotMat s).mulVec (u₀ + ε • w_path ⟨s, hs⟩))
    (hu_ext_cont : Continuous u_ext)
    (hL_sol : ∀ (dp : Param4) (t : Set.Icc (0 : ℝ) (2 * Real.pi)),
      L_p dp t = ∫ s in (0 : ℝ)..(t : ℝ),
        vocKernelDeriv s ((ε, τ, u₀), w_path (Set.projIcc 0 (2 * Real.pi) two_pi_nonneg s))
          (dp, L_p dp (Set.projIcc 0 (2 * Real.pi) two_pi_nonneg s))) :
    ∃ Φ_u_ext : ℝ → Mat 4,
      Φ_u_ext 0 = 1 ∧
      (∀ s : ℝ, ∀ i j : Fin 4,
        HasDerivAt (fun r => Φ_u_ext r i j)
          ((((1 + ε * τ) • jacobian (uField ε) (u_ext s)) * Φ_u_ext s) i j) s) ∧
      (∀ i j : Fin 4,
        Φ_u_ext (2 * Real.pi) i j =
          (1 : Mat 4) i j + ε * L_p (0, 0, Pi.single j 1) ⟨2 * Real.pi, ⟨two_pi_nonneg, le_rfl⟩⟩ i) := by
  let dw_path : Fin 4 → PathSpace (2 * Real.pi) 4 := fun j => L_p (0, 0, Pi.single j 1)
  let dw_ext : Fin 4 → ℝ → Vec 4 := fun j s =>
    ∫ σ in (0 : ℝ)..s, vocKernelDeriv σ ((ε, τ, u₀), w_path (Set.projIcc 0 (2 * Real.pi) two_pi_nonneg σ))
      ((0, 0, Pi.single j 1), dw_path j (Set.projIcc 0 (2 * Real.pi) two_pi_nonneg σ))
  have hdw_int_cont : ∀ j : Fin 4, Continuous (fun σ : ℝ =>
      vocKernelDeriv σ ((ε, τ, u₀), w_path (Set.projIcc 0 (2 * Real.pi) two_pi_nonneg σ))
        ((0, 0, Pi.single j 1), dw_path j (Set.projIcc 0 (2 * Real.pi) two_pi_nonneg σ))) := fun j =>
    (continuous_uncurry_comp continuous_vocKernelDeriv continuous_id
      (continuous_const.prodMk (w_path.continuous.comp continuous_projIcc))).clm_apply
      (continuous_const.prodMk ((dw_path j).continuous.comp continuous_projIcc))
  have hdw_cont : ∀ j : Fin 4, Continuous (dw_ext j) := fun j =>
    continuous_primitive_of_continuous (hdw_int_cont j)
  have hdw_ext_eq : ∀ (j : Fin 4) (s : Set.Icc (0 : ℝ) (2 * Real.pi)), dw_ext j s.1 = dw_path j s :=
    fun j s => (hL_sol (0, 0, Pi.single j 1) s).symm
  let Φ_smooth : ℝ → Mat 4 := fun s i j =>
    ((rotMat s).mulVec ((Pi.single j (1 : ℝ) : Vec 4) + ε • dw_ext j s)) i
  have hΦ_smooth_cont : ∀ i j : Fin 4, Continuous (fun s => Φ_smooth s i j) := fun i j =>
    continuous_rotMat_mulVec_add_smul (hdw_cont j) ε i
  let A_u : ℝ → Mat 4 := fun s => (1 + ε * τ) • jacobian (uField ε) (u_ext s)
  have hΦ_smooth_deriv : ∀ s ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∀ i j : Fin 4,
      HasDerivAt (fun r => Φ_smooth r i j) ((A_u s * Φ_smooth s) i j) s := fun s hs i j => by
    have hdw_d : HasDerivAt (dw_ext j)
        (vocKernelDeriv s ((ε, τ, u₀), w_path (Set.projIcc 0 (2 * Real.pi) two_pi_nonneg s))
          ((0, 0, Pi.single j 1), dw_path j (Set.projIcc 0 (2 * Real.pi) two_pi_nonneg s))) s :=
      hasDerivAt_integral_of_continuous (hdw_int_cont j) s
    have hp_w : Set.projIcc 0 (2 * Real.pi) two_pi_nonneg s = ⟨s, hs⟩ :=
      Set.projIcc_of_mem two_pi_nonneg hs
    rw [hp_w] at hdw_d
    have hcol := modal_monodromy_col_deriv ε τ u₀ s (w_path ⟨s, hs⟩) (dw_path j ⟨s, hs⟩)
      (u_ext s) (hu_ext_on s hs) (dw_ext j) j (hdw_ext_eq j ⟨s, hs⟩) hdw_d i
    have hmul_eq : ((1 + ε * τ) • (jacobian (uField ε) (u_ext s)).mulVec
        ((rotMat s).mulVec ((Pi.single j (1 : ℝ) : Vec 4) + ε • dw_path j ⟨s, hs⟩))) i =
        (A_u s * Φ_smooth s) i j := by
      rw [← hdw_ext_eq j ⟨s, hs⟩, Matrix.mul_apply]
      change (1 + ε * τ) * ∑ x : Fin 4, jacobian (uField ε) (u_ext s) i x * Φ_smooth s x j =
        ∑ x : Fin 4, ((1 + ε * τ) * jacobian (uField ε) (u_ext s) i x) * Φ_smooth s x j
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rwa [hmul_eq] at hcol
  have hA_u_cont : ∀ i j : Fin 4, Continuous (fun s => A_u s i j) := fun i j => by
    have hfd_c : Continuous (fderiv ℝ (uField ε)) := (contDiff1_uField ε).continuous_fderiv (by decide)
    simp only [A_u, Matrix.smul_apply, smul_eq_mul, jacobian_apply]
    exact continuous_const.mul ((continuous_apply i).comp ((hfd_c.comp hu_ext_cont).clm_apply continuous_const))
  have hA_u_per : ∀ s : ℝ, A_u (s + 2 * Real.pi) = A_u s := fun s => by simp only [A_u, hu_ext_per]
  have hΦ₀_0 : Φ_smooth 0 = 1 := by
    ext i j
    simp only [Φ_smooth, rotMat_zero, Matrix.one_mulVec, dw_ext, intervalIntegral.integral_same,
      smul_zero, add_zero, Matrix.one_apply, Pi.single_apply]
  obtain ⟨Φ_u_ext, hΦu0, hΦuT₂, hΦud⟩ := extend_fundamental_from_smooth A_u Φ_smooth
    hA_u_cont hA_u_per hΦ_smooth_cont hΦ₀_0 hΦ_smooth_deriv
  refine ⟨Φ_u_ext, hΦu0, hΦud, fun i j => ?_⟩
  rw [hΦuT₂]
  have hdw_end : dw_ext j (2 * Real.pi) = L_p (0, 0, Pi.single j 1) ⟨2 * Real.pi, ⟨two_pi_nonneg, le_rfl⟩⟩ :=
    hdw_ext_eq j ⟨2 * Real.pi, ⟨two_pi_nonneg, le_rfl⟩⟩
  change ((rotMat (2 * Real.pi)).mulVec ((Pi.single j (1 : ℝ) : Vec 4) + ε • dw_ext j (2 * Real.pi))) i = _
  rw [rotMat_two_pi, Matrix.one_mulVec, hdw_end]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.one_apply, Pi.single_apply]

/-! ### Part 4: Assembly of `four_species_hyperbolic_orbit` -/

/-- **Base case `n = 4` of Theorem 1(b):** There exists a complete smooth general kinetics `v` on
`pathNetwork 4` whose ODE admits a positive hyperbolic periodic orbit with all four species
nonconstant. -/
theorem four_species_hyperbolic_orbit :
    ∃ v, IsSmoothGeneralKinetics (pathNetwork 4) v ∧
      ∃ (γ : ℝ → Vec 4) (T : ℝ),
        IsPositiveHyperbolicPeriodicOrbit (networkODE (pathNetwork 4) v) γ T := by
  have hT₂_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨ε, τ, u₀, w_path, L_p, hε_pos, hrates_smooth, hw_sol, hw_end, hL_sol,
    hα_gt, hv_ne, hE_bd, hΛ_small, hclose_u⟩ := exists_voc_periodic_param
  have hα_pos : 0 < 1 + ε * τ := by linarith
  have hT_pos : 0 < (2 * Real.pi) * (1 + ε * τ) := mul_pos hT₂_pos hα_pos
  obtain ⟨u_ext, hu_ext_0, hu_ext_per, hu_ext_on, hu_ext_deriv, hclose_z_raw⟩ :=
    build_modal_orbit ε τ u₀ hε_pos w_path hw_sol hw_end
  have hu_ext_cont : Continuous u_ext :=
    continuous_iff_continuousAt.mpr fun s => (hu_ext_deriv s).continuousAt
  obtain ⟨Φ_u_ext, hΦu0, hΦud, hΦuT₂⟩ :=
    build_modal_monodromy ε τ u₀ w_path L_p u_ext hu_ext_per hu_ext_on hu_ext_cont hL_sol
  have hclose_z : ∀ s : ℝ, ∀ i : Fin 4, |(Umat.mulVec (u_ext s)) i - zStar s i| < 1 / 4 :=
    fun s i => lt_of_le_of_lt (hclose_z_raw s i) (by linarith)
  have hbox : ∀ s : ℝ, ∀ i : Fin 4, |(Umat.mulVec (u_ext s)) i| < 4 := fun s i => by
    have h1 := hclose_z s i
    have h2 := zStar_abs_lt_three s i
    have h3 : |(Umat.mulVec (u_ext s)) i| - |zStar s i| ≤
        |(Umat.mulVec (u_ext s)) i - zStar s i| := abs_sub_abs_le_abs_sub _ _
    linarith
  -- Monodromy matrix `M_u` and tangent eigenvector
  let M_u : Mat 4 := Φ_u_ext (2 * Real.pi)
  let v : Vec 4 := uField ε u₀
  have hMu_tangent : M_u.mulVec v = v := by
    have hF_c1 : ContDiff ℝ 1 (fun u : Vec 4 => (1 + ε * τ) • uField ε u) :=
      contDiff_pi.mpr fun i => contDiff_const.mul ((contDiff_pi.mp (contDiff1_uField ε)) i)
    have htan := monodromy_mulVec_tangent two_pi_nonneg (fun u => (1 + ε * τ) • uField ε u)
      hF_c1 u_ext hu_ext_deriv (by simpa using hu_ext_per 0) Φ_u_ext hΦu0 (fun t _ i j => by
        have hJ_eq : jacobian (fun u => (1 + ε * τ) • uField ε u) (u_ext t) =
            (1 + ε * τ) • jacobian (uField ε) (u_ext t) := by
          have hfd : HasFDerivAt (fun u : Vec 4 => (1 + ε * τ) • uField ε u)
              ((1 + ε * τ) • fderiv ℝ (uField ε) (u_ext t)) (u_ext t) :=
            ((contDiff1_uField ε).differentiable (by decide) (u_ext t)).hasFDerivAt.const_smul
              (1 + ε * τ)
          ext a b
          rw [jacobian_apply, hfd.fderiv, Matrix.smul_apply, jacobian_apply]
          simp [smul_apply]
        rw [hJ_eq]
        exact hΦud t i j)
    rw [hu_ext_0] at htan
    have hsm : (1 + ε * τ) • M_u.mulVec v = (1 + ε * τ) • v := by
      simpa [M_u, v, Matrix.mulVec_smul] using htan
    exact smul_right_injective (Vec 4) hα_pos.ne' hsm
  -- Hyperbolicity of reduced section monodromy `A_red = 1 + ε • B`
  let j₁ : Fin 4 := 1
  let A_red : Mat 3 := reducedMonodromy j₁ v M_u
  let B : Mat 3 := fun a b =>
    L_p (0, 0, Pi.single (j₁.succAbove b) 1) ⟨2 * Real.pi, ⟨two_pi_nonneg, le_rfl⟩⟩ (j₁.succAbove a) -
      (v (j₁.succAbove a) / v j₁) *
        L_p (0, 0, Pi.single (j₁.succAbove b) 1) ⟨2 * Real.pi, ⟨two_pi_nonneg, le_rfl⟩⟩ j₁
  have hAred_eq : A_red = 1 + ε • B := by
    ext a b
    have hne : j₁ ≠ j₁.succAbove b := (Fin.succAbove_ne j₁ b).symm
    change Φ_u_ext (2 * Real.pi) (j₁.succAbove a) (j₁.succAbove b) -
        (v (j₁.succAbove a) / v j₁) * Φ_u_ext (2 * Real.pi) j₁ (j₁.succAbove b) =
      (1 : Mat 3) a b + ε * B a b
    rw [hΦuT₂, hΦuT₂]
    simp only [B, Matrix.one_apply, Fin.succAbove_right_inj, hne, ↓reduceIte]
    ring
  have hQ_conj : QmatInv * A_red * Qmat =
      (1 : Mat 3) + ε • Matrix.diagonal Lambda0 + ε • (QmatInv * (B - B0Mat) * Qmat) := by
    rw [hAred_eq]
    calc QmatInv * (1 + ε • B) * Qmat
        = QmatInv * Qmat + ε • (QmatInv * B * Qmat) := by
            rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
      _ = 1 + ε • (QmatInv * (B0Mat + (B - B0Mat)) * Qmat) := by
            rw [QmatInv_mul_Qmat, add_sub_cancel]
      _ = 1 + ε • (QmatInv * B0Mat * Qmat + QmatInv * (B - B0Mat) * Qmat) := by
            rw [Matrix.mul_add, Matrix.add_mul]
      _ = 1 + ε • Matrix.diagonal Lambda0 + ε • (QmatInv * (B - B0Mat) * Qmat) := by
            rw [QmatInv_mul_B0Mat_mul_Qmat, smul_add, add_assoc]
  have hAred_hyp : NoUnitCircleEigenvalue A_red := by
    have hdiag_hyp : NoUnitCircleEigenvalue (QmatInv * A_red * Qmat) := by
      rw [hQ_conj]
      exact gershgorin_noUnitCircle_of_diag_perturb Lambda0 (QmatInv * (B - B0Mat) * Qmat)
        (2 * Real.pi * (3 / 16)) ε (by positivity) hε_pos Lambda0_abs_ge hE_bd hΛ_small
    have hQ_C : QmatInv.map (algebraMap ℝ ℂ) * Qmat.map (algebraMap ℝ ℂ) = 1 := by
      rw [← Matrix.map_mul, QmatInv_mul_Qmat,
        Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _)]
    have hsim : (QmatInv * A_red * Qmat).map (algebraMap ℝ ℂ) =
        QmatInv.map (algebraMap ℝ ℂ) * A_red.map (algebraMap ℝ ℂ) * Qmat.map (algebraMap ℝ ℂ) := by
      rw [Matrix.map_mul, Matrix.map_mul]
    have hchar := charpoly_similar_eq (A_red.map (algebraMap ℝ ℂ))
      (Qmat.map (algebraMap ℝ ℂ)) (QmatInv.map (algebraMap ℝ ℂ)) hQ_C
    rw [← hsim] at hchar
    intro μ hμ
    rw [← hchar]
    exact hdiag_hyp μ hμ
  -- Rescaled, translated orbit `γ` and fundamental matrix `Φ`
  let γ : ℝ → Vec 4 := fun t => center4 + Umat.mulVec (u_ext (t / (1 + ε * τ)))
  let Φ : ℝ → Mat 4 := fun t => Umat * Φ_u_ext (t / (1 + ε * τ)) * Umat.transpose
  refine ⟨pathRates4 ε, hrates_smooth, γ, (2 * Real.pi) * (1 + ε * τ), ?_⟩
  refine
    { periodPos := hT_pos
      isSol := fun t => ?_
      periodic := fun t => ?_
      positive := fun t i => ?_
      allSpeciesNonconstant := fun i => ?_
      hyperbolic := ?_ }
  · have hdiv : HasDerivAt (fun r : ℝ => r / (1 + ε * τ)) (1 / (1 + ε * τ)) t := by
      simpa using (hasDerivAt_id t).div_const (1 + ε * τ)
    have hu_t : HasDerivAt (fun r => u_ext (r / (1 + ε * τ)))
        (uField ε (u_ext (t / (1 + ε * τ)))) t := by
      have hc := (hu_ext_deriv (t / (1 + ε * τ))).scomp t hdiv
      have hsc : (1 / (1 + ε * τ)) • ((1 + ε * τ) • uField ε (u_ext (t / (1 + ε * τ)))) =
          uField ε (u_ext (t / (1 + ε * τ))) := by
        rw [smul_smul, one_div_mul_cancel hα_pos.ne', one_smul]
      simpa only [Function.comp_def, hsc] using hc
    have hU_t : HasDerivAt γ (Umat.mulVec (uField ε (u_ext (t / (1 + ε * τ))))) t :=
      ((matToCLM Umat).hasFDerivAt.comp_hasDerivAt t hu_t).const_add center4
    have hF_eq : Umat.mulVec (uField ε (u_ext (t / (1 + ε * τ)))) =
        networkODE (pathNetwork 4) (pathRates4 ε) (γ t) := by
      rw [networkODE_pathRates4_eq_oscField ε (Umat.mulVec (u_ext (t / (1 + ε * τ))))
        (hbox (t / (1 + ε * τ))), uField_conj]
    rwa [hF_eq] at hU_t
  · have hdiv : (t + (2 * Real.pi) * (1 + ε * τ)) / (1 + ε * τ) = t / (1 + ε * τ) + 2 * Real.pi := by
      field_simp [hα_pos.ne']
    simp only [γ, hdiv, hu_ext_per]
  · have hlt := abs_lt.mp (hbox (t / (1 + ε * τ)) i)
    simp only [γ, Pi.add_apply, center4]
    linarith
  · refine ⟨0, Real.pi * (1 + ε * τ), ?_⟩
    intro heq
    have h0 : (0 : ℝ) / (1 + ε * τ) = 0 := zero_div _
    have hpi : Real.pi * (1 + ε * τ) / (1 + ε * τ) = Real.pi :=
      mul_div_cancel_right₀ Real.pi hα_pos.ne'
    have hU_eq : (Umat.mulVec (u_ext 0)) i = (Umat.mulVec (u_ext Real.pi)) i := by
      simp only [γ, Pi.add_apply, center4, h0, hpi, add_right_inj] at heq
      exact heq
    have hg0 := hclose_z 0 i
    have hgpi := hclose_z Real.pi i
    have hgap := zStar_nonconst_gap i
    have htri : |zStar 0 i - zStar Real.pi i| ≤
        |zStar 0 i - (Umat.mulVec (u_ext 0)) i| +
        |(Umat.mulVec (u_ext Real.pi)) i - zStar Real.pi i| := by
      have hsplit : zStar 0 i - zStar Real.pi i =
          (zStar 0 i - (Umat.mulVec (u_ext 0)) i) +
          ((Umat.mulVec (u_ext Real.pi)) i - zStar Real.pi i) := by rw [hU_eq]; ring
      rw [hsplit]
      exact abs_add_le _ _
    rw [abs_sub_comm (zStar 0 i) ((Umat.mulVec (u_ext 0)) i)] at htri
    linarith
  · refine ⟨Φ, (A_red.map (algebraMap ℝ ℂ)).charpoly, ?_, ?_, ?_, hAred_hyp⟩
    · simp only [Φ, zero_div, hΦu0, Matrix.mul_one, Umat_mul_transpose]
    · intro t i j
      have hdiv : HasDerivAt (fun r : ℝ => r / (1 + ε * τ)) (1 / (1 + ε * τ)) t := by
        simpa using (hasDerivAt_id t).div_const (1 + ε * τ)
      have hΦu_t : ∀ a b : Fin 4,
          HasDerivAt (fun r => Φ_u_ext (r / (1 + ε * τ)) a b)
            ((jacobian (uField ε) (u_ext (t / (1 + ε * τ))) * Φ_u_ext (t / (1 + ε * τ))) a b) t :=
        fun a b => by
          have hc := (hΦud (t / (1 + ε * τ)) a b).comp t hdiv
          have hval : (((1 + ε * τ) • jacobian (uField ε) (u_ext (t / (1 + ε * τ)))) *
              Φ_u_ext (t / (1 + ε * τ))) a b * (1 / (1 + ε * τ)) =
              (jacobian (uField ε) (u_ext (t / (1 + ε * τ))) * Φ_u_ext (t / (1 + ε * τ))) a b := by
            simp only [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
            field_simp [hα_pos.ne']
          simpa only [Function.comp_def, hval] using hc
      have hraw : HasDerivAt (fun r => Φ r i j)
          ((Umat * (jacobian (uField ε) (u_ext (t / (1 + ε * τ))) * Φ_u_ext (t / (1 + ε * τ))) *
            Umat.transpose) i j) t := by
        simp only [Φ, Matrix.mul_apply]
        refine HasDerivAt.fun_sum fun k _ => ?_
        have hsum : HasDerivAt (fun r => ∑ m : Fin 4, Umat i m * Φ_u_ext (r / (1 + ε * τ)) m k)
            (∑ m : Fin 4, Umat i m *
              (jacobian (uField ε) (u_ext (t / (1 + ε * τ))) * Φ_u_ext (t / (1 + ε * τ))) m k) t :=
          HasDerivAt.fun_sum fun m _ => (hΦu_t m k).const_mul (Umat i m)
        exact hsum.mul_const (Umat.transpose k j)
      have hJ_eq : Umat * (jacobian (uField ε) (u_ext (t / (1 + ε * τ))) * Φ_u_ext (t / (1 + ε * τ))) *
            Umat.transpose =
          jacobian (networkODE (pathNetwork 4) (pathRates4 ε)) (γ t) * Φ t := by
        rw [jacobian_pathRates4_eq_oscField ε (Umat.mulVec (u_ext (t / (1 + ε * τ))))
          (hbox (t / (1 + ε * τ))), jacobian_oscField_eq_conj ε (u_ext (t / (1 + ε * τ)))]
        calc Umat * (jacobian (uField ε) (u_ext (t / (1 + ε * τ))) * Φ_u_ext (t / (1 + ε * τ))) *
              Umat.transpose
            = Umat * jacobian (uField ε) (u_ext (t / (1 + ε * τ))) * (Umat.transpose * Umat) *
                Φ_u_ext (t / (1 + ε * τ)) * Umat.transpose := by
                rw [Umat_transpose_mul_self, Matrix.mul_one]
                simp [Matrix.mul_assoc]
          _ = (Umat * jacobian (uField ε) (u_ext (t / (1 + ε * τ))) * Umat.transpose) * Φ t := by
                simp [Φ, Matrix.mul_assoc]
      rwa [hJ_eq] at hraw
    · have hTdiv : (2 * Real.pi) * (1 + ε * τ) / (1 + ε * τ) = 2 * Real.pi :=
        mul_div_cancel_right₀ (2 * Real.pi) hα_pos.ne'
      have hΦT : Φ ((2 * Real.pi) * (1 + ε * τ)) = Umat * M_u * Umat.transpose := by
        simp only [Φ, hTdiv, M_u]
      have hU_C : Umat.map (algebraMap ℝ ℂ) * Umat.transpose.map (algebraMap ℝ ℂ) = 1 := by
        rw [← Matrix.map_mul, Umat_mul_transpose,
          Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _)]
      have hsim : (Φ ((2 * Real.pi) * (1 + ε * τ))).map (algebraMap ℝ ℂ) =
          Umat.map (algebraMap ℝ ℂ) * M_u.map (algebraMap ℝ ℂ) *
            Umat.transpose.map (algebraMap ℝ ℂ) := by
        rw [hΦT, Matrix.map_mul, Matrix.map_mul]
      rw [hsim, charpoly_similar_eq (M_u.map (algebraMap ℝ ℂ))
        (Umat.transpose.map (algebraMap ℝ ℂ)) (Umat.map (algebraMap ℝ ℂ)) hU_C]
      exact charpoly_monodromy_eq j₁ v hv_ne M_u hMu_tangent

end BanajiCRN
