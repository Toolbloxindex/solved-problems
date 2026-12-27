module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import BanajiCRN.Basic
public import BanajiCRN.SmoothCutoff
public import BanajiCRN.HyperbolicMatrix
public import BanajiCRN.VolterraIFT
public import BanajiCRN.PeriodicMonodromy
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Topology.Order.Compact

/-!
# Inductive Hyperbolic Continuation (`n → n + 1`)

This module proves the inductive step of Theorem 1(b) of Correia (2026):
given a complete smooth general kinetics `v` on `pathNetwork n` (`n ≥ 1`) admitting a positive
hyperbolic periodic orbit `(γ, T₀)`, there exists a complete smooth general kinetics `v'` on
`pathNetwork (n + 1)` admitting a positive hyperbolic periodic orbit `(γ', T')`.

## Structure
1. **Part 1 (`orbit_shift_nonzero_velocity`):** Time-shift a periodic orbit so that `F(γ(0))₀ ≠ 0`
   while preserving hyperbolicity via similarity of the monodromy matrix.
2. **Part 2 (`extendRates`):** Extend `v` to `pathNetwork (n + 1)` with mass-action coupling
   parameter `η` (`inflow = 1`, `outflow = xₙ`, `catProd = η xₙ`, `mixedSink = η xₙ₋₁ xₙ`),
   verify `IsSmoothGeneralKinetics` for `η > 0`, exact ODE formulas, global smoothness in `(η, x)`,
   and block-diagonal Jacobian at `η = 0`.
3. **Part 3 (Unperturbed Orbit and Spectrum at `η = 0`):** Build `Γ₀(t) = (γ(t), 1)` and block
   fundamental matrix `Φ_ext0(t) = diag(Φ_old(t), exp(-t))`, and prove `NoUnitCircleEigenvalue`
   for its reduced section monodromy `A₀`.
4. **Part 4 (Volterra IFT and Section Continuation):** Apply `volterra_implicit_flow` on `[0, 1]`
   and the finite-dimensional IFT with `sectionPeriodDerivCLE` to obtain a continuous family of
   periodic orbit parameters `p_sol(η) = (η, T(η), x₀(η))`.
5. **Part 5 (`hyperbolic_continuation_step`):** Pick small `η > 0`, establish hyperbolicity by
   `noUnitCircleEigenvalue_eventually`, verify positivity and nonconstancy of all `n + 1` species
   (using the ODE for the appended species `xₙ`), and extend globally to `ℝ`.
-/

@[expose] public section

namespace BanajiCRN

open scoped BigOperators Matrix Topology
open Set Filter MeasureTheory

/-! ### Part 1: Time-Shifting an Orbit to Achieve Nonzero Initial Velocity -/

private theorem periodic_add_int_mul {α : Type*} {f : ℝ → α} {T : ℝ}
    (hper : ∀ t : ℝ, f (t + T) = f t) (k : ℤ) :
    ∀ t : ℝ, f (t + (k : ℝ) * T) = f t := by
  induction k using Int.induction_on with
  | zero =>
    intro t; simp
  | succ m ih =>
    intro t
    have h1 : t + ((m + 1 : ℤ) : ℝ) * T = (t + ((m : ℤ) : ℝ) * T) + T := by push_cast; ring
    rw [h1, hper, ih]
  | pred m ih =>
    intro t
    have h1 : (t + ((-(m : ℤ) - 1 : ℤ) : ℝ) * T) + T = t + ((-(m : ℤ) : ℤ) : ℝ) * T := by
      push_cast; ring
    rw [← hper (t + ((-(m : ℤ) - 1 : ℤ) : ℝ) * T), h1, ih]

private theorem hasDerivAt_coord {n : ℕ} {γ : ℝ → Vec n} {v : Vec n} {t : ℝ}
    (h : HasDerivAt γ v t) (i : Fin n) :
    HasDerivAt (fun s => γ s i) (v i) t :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt.comp_hasDerivAt t h

/-- Shift a positive hyperbolic periodic orbit in time so that the 0-th velocity coordinate
is nonzero at `t = 0`, preserving hyperbolicity and all orbit properties. -/
theorem orbit_shift_nonzero_velocity {n : ℕ} (hn : 1 ≤ n)
    (F : Vec n → Vec n) (hF : ContDiff ℝ 1 F)
    (γ : ℝ → Vec n) (T₀ : ℝ)
    (horb : IsPositiveHyperbolicPeriodicOrbit F γ T₀) :
    ∃ γs : ℝ → Vec n,
      IsPositiveHyperbolicPeriodicOrbit F γs T₀ ∧
      F (γs 0) ⟨0, by omega⟩ ≠ 0 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  obtain ⟨t₁, t₂, hne⟩ := horb.allSpeciesNonconstant i₀
  have hex_ab : ∃ a b : ℝ, a < b ∧ γ a i₀ ≠ γ b i₀ := by
    rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
    · exact ⟨t₁, t₂, hlt, hne⟩
    · exact absurd (congrArg (fun t => γ t i₀) heq) hne
    · exact ⟨t₂, t₁, hgt, hne.symm⟩
  obtain ⟨a, b, hab, hne_ab⟩ := hex_ab
  have hγ_i₀_deriv : ∀ t : ℝ, HasDerivAt (fun s => γ s i₀) (F (γ t) i₀) t :=
    fun t => hasDerivAt_coord (horb.isSol t) i₀
  have hγ_i₀_cont : ContinuousOn (fun s => γ s i₀) (Set.Icc a b) :=
    fun t _ => (hγ_i₀_deriv t).continuousAt.continuousWithinAt
  have hγ_i₀_diff : DifferentiableOn ℝ (fun s => γ s i₀) (Set.Ioo a b) :=
    fun t _ => (hγ_i₀_deriv t).differentiableAt.differentiableWithinAt
  obtain ⟨tStar, _, htStar⟩ := exists_deriv_eq_slope (fun s => γ s i₀) hab hγ_i₀_cont hγ_i₀_diff
  have hvel_star : F (γ tStar) i₀ ≠ 0 := by
    rw [← (hγ_i₀_deriv tStar).deriv, htStar]
    exact div_ne_zero (sub_ne_zero.mpr hne_ab.symm) (sub_ne_zero.mpr hab.ne')
  let rem := periodRem horb.periodPos tStar
  let t₀ : ℝ := rem.1
  have ht₀_nonneg : 0 ≤ t₀ := rem.2.1
  have hγ_t₀ : γ t₀ = γ tStar := by
    have hshift : t₀ = tStar + ((-(⌊tStar / T₀⌋) : ℤ) : ℝ) * T₀ := by
      change tStar - (⌊tStar / T₀⌋ : ℝ) * T₀ = _
      push_cast; ring
    rw [hshift]
    exact periodic_add_int_mul horb.periodic (-(⌊tStar / T₀⌋)) tStar
  have hvel_t₀ : F (γ t₀) i₀ ≠ 0 := by rwa [hγ_t₀]
  obtain ⟨Φ, q, hΦ0, hΦd, hchar, hq⟩ := horb.hyperbolic
  have hγ_cont : Continuous γ :=
    continuous_iff_continuousAt.mpr fun t => (horb.isSol t).continuousAt
  have hA_cont : ∀ i j : Fin n, Continuous (fun t => jacobian F (γ t) i j) := fun i j => by
    have hfd : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by decide)
    exact (continuous_apply i).comp ((hfd.comp hγ_cont).clm_apply continuous_const)
  have hΦ_cont : ∀ i j : Fin n, Continuous (fun t => Φ t i j) := fun i j =>
    continuous_iff_continuousAt.mpr fun t => (hΦd t i j).continuousAt
  let Φ₀ : Set.Icc (0 : ℝ) t₀ → Mat n := fun s => Φ s.1
  have hΦ₀_int : ∀ t : Set.Icc (0 : ℝ) t₀, ∀ i j : Fin n,
      Φ₀ t i j = (1 : Mat n) i j +
        ∫ s in (0 : ℝ)..(t : ℝ),
          (jacobian F (γ s) * Φ₀ (Set.projIcc 0 t₀ ht₀_nonneg s)) i j := by
    intro t i j
    have hcongr :
        (∫ s in (0 : ℝ)..t.1, (jacobian F (γ s) * Φ₀ (Set.projIcc 0 t₀ ht₀_nonneg s)) i j) =
        ∫ s in (0 : ℝ)..t.1, (jacobian F (γ s) * Φ s) i j := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le t.2.1] at hs
      rw [Set.projIcc_of_mem ht₀_nonneg ⟨hs.1, le_trans hs.2 t.2.2⟩]
    rw [hcongr]
    have hprod_cont : Continuous (fun s => (jacobian F (γ s) * Φ s) i j) := by
      simp only [Matrix.mul_apply]
      exact continuous_finsetSum _ fun k _ => (hA_cont i k).mul (hΦ_cont k j)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => Φ s i j) (f' := fun s => (jacobian F (γ s) * Φ s) i j)
      (a := 0) (b := t.1) (fun s _ => hΦd s i j) (hprod_cont.intervalIntegrable 0 t.1)
    have h0ij : Φ 0 i j = (1 : Mat n) i j := congrFun (congrFun hΦ0 i) j
    rw [hftc, h0ij]
    change Φ t.1 i j = _
    ring
  obtain ⟨Pinv, hPinv_left, hPinv_right⟩ := exists_inv_monodromy ht₀_nonneg
    (fun t => jacobian F (γ t)) hA_cont Φ₀
    (fun i j => (hΦ_cont i j).comp continuous_subtypeVal) hΦ₀_int
  have hPinv_l : Pinv * Φ t₀ = 1 := hPinv_left
  have hPinv_r : Φ t₀ * Pinv = 1 := hPinv_right
  -- Cocycle identity `Φ (t₀ + T₀) = Φ t₀ * Φ T₀`
  have hcocycle : Φ (t₀ + T₀) = Φ t₀ * Φ T₀ := by
    ext i j
    let w : ℝ → Vec n := fun s k => Φ (s + T₀) k j - (Φ s * Φ T₀) k j
    have hw0 : w 0 = 0 := by
      funext k
      simp [w, hΦ0]
    have hwd : ∀ s ∈ Set.Icc (0 : ℝ) t₀, ∀ k : Fin n,
        HasDerivAt (fun u => w u k) ((jacobian F (γ s)).mulVec (w s) k) s := fun s _ k => by
      have h1 : HasDerivAt (fun u => Φ (u + T₀) k j) ((jacobian F (γ s) * Φ (s + T₀)) k j) s := by
        have hc := (hΦd (s + T₀) k j).comp s ((hasDerivAt_id s).add_const T₀)
        simpa only [Function.comp_def, id_eq, horb.periodic s, mul_one] using hc
      have h2 : HasDerivAt (fun u => (Φ u * Φ T₀) k j) ((jacobian F (γ s) * (Φ s * Φ T₀)) k j) s := by
        simp only [Matrix.mul_apply]
        have hs : HasDerivAt (fun u => ∑ m : Fin n, Φ u k m * Φ T₀ m j)
            (∑ m : Fin n, (jacobian F (γ s) * Φ s) k m * Φ T₀ m j) s :=
          HasDerivAt.fun_sum fun m _ => (hΦd s k m).mul_const (Φ T₀ m j)
        have hmul : (∑ m : Fin n, (jacobian F (γ s) * Φ s) k m * Φ T₀ m j) =
            (jacobian F (γ s) * (Φ s * Φ T₀)) k j := by
          rw [← Matrix.mul_assoc, Matrix.mul_apply]
        rwa [hmul] at hs
      have hsub := h1.sub h2
      have hrhs : (jacobian F (γ s) * Φ (s + T₀)) k j - (jacobian F (γ s) * (Φ s * Φ T₀)) k j =
          (jacobian F (γ s)).mulVec (w s) k := by
        simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, w, mul_sub, Finset.sum_sub_distrib]
      rwa [hrhs] at hsub
    have hw_eq := linear_ode_unique_on_Icc ht₀_nonneg (fun s => jacobian F (γ s)) hA_cont
      w hw0 hwd t₀ ⟨ht₀_nonneg, le_rfl⟩
    exact sub_eq_zero.mp (congrFun hw_eq i)
  let γs : ℝ → Vec n := fun t => γ (t + t₀)
  let Φs : ℝ → Mat n := fun t => Φ (t + t₀) * Pinv
  refine ⟨γs, ?_, by simpa [γs] using hvel_t₀⟩
  refine
    { periodPos := horb.periodPos
      isSol := fun t => by
        have hc := (horb.isSol (t + t₀)).scomp t ((hasDerivAt_id t).add_const t₀)
        simpa only [Function.comp_def, id_eq, one_smul, γs] using hc
      periodic := fun t => by
        have hadd : t + T₀ + t₀ = (t + t₀) + T₀ := by ring
        simp only [γs, hadd, horb.periodic]
      positive := fun t => horb.positive (t + t₀)
      allSpeciesNonconstant := fun i => by
        obtain ⟨s₁, s₂, hsne⟩ := horb.allSpeciesNonconstant i
        exact ⟨s₁ - t₀, s₂ - t₀, by simpa [γs] using hsne⟩
      hyperbolic := ⟨Φs, q, ?_, ?_, ?_, hq⟩ }
  · simp only [Φs, zero_add, hPinv_r]
  · intro t i j
    simp only [Φs, Matrix.mul_apply]
    have hsum : HasDerivAt (fun s => ∑ k : Fin n, Φ (s + t₀) i k * Pinv k j)
        (∑ k : Fin n, (jacobian F (γ (t + t₀)) * Φ (t + t₀)) i k * Pinv k j) t :=
      HasDerivAt.fun_sum fun k _ => by
        have hc := (hΦd (t + t₀) i k).comp t ((hasDerivAt_id t).add_const t₀)
        simpa only [Function.comp_def, id_eq, mul_one] using hc.mul_const (Pinv k j)
    have hmul : (∑ k : Fin n, (jacobian F (γ (t + t₀)) * Φ (t + t₀)) i k * Pinv k j) =
        (jacobian F (γs t) * (Φ (t + t₀) * Pinv)) i j := by
      rw [← Matrix.mul_assoc, Matrix.mul_apply]
    rwa [hmul] at hsum
  · have hΦsT : Φs T₀ = Φ t₀ * Φ T₀ * Pinv := by
      simp only [Φs, add_comm T₀ t₀, hcocycle]
    have hP_C : (Φ t₀).map (algebraMap ℝ ℂ) * Pinv.map (algebraMap ℝ ℂ) = 1 := by
      rw [← Matrix.map_mul, hPinv_r, Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _)]
    have hsim : (Φs T₀).map (algebraMap ℝ ℂ) =
        (Φ t₀).map (algebraMap ℝ ℂ) * (Φ T₀).map (algebraMap ℝ ℂ) * Pinv.map (algebraMap ℝ ℂ) := by
      rw [hΦsT, Matrix.map_mul, Matrix.map_mul]
    rw [hsim, charpoly_similar_eq ((Φ T₀).map (algebraMap ℝ ℂ))
      (Pinv.map (algebraMap ℝ ℂ)) ((Φ t₀).map (algebraMap ℝ ℂ)) hP_C, hchar]

/-! ### Part 2: Extended Reaction Rates, Smoothness, ODE Formula, and Jacobian at `η = 0` -/

/-- Projection from `Vec (n + 1)` to `Vec n` dropping the last coordinate. -/
def restrictVec {n : ℕ} (x : Vec (n + 1)) : Vec n :=
  fun i => x i.castSucc

/-- Continuous linear map version of `restrictVec`. -/
noncomputable def restrictVecCLM (n : ℕ) : Vec (n + 1) →L[ℝ] Vec n :=
  LinearMap.toContinuousLinearMap
    { toFun := restrictVec
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

@[simp]
theorem restrictVecCLM_apply {n : ℕ} (x : Vec (n + 1)) :
    restrictVecCLM n x = restrictVec x := rfl

private theorem restrictVec_single_castSucc {n : ℕ} (k : Fin n) :
    restrictVec (Pi.single k.castSucc (1 : ℝ)) = Pi.single k 1 := by
  funext i
  simp only [restrictVec, Pi.single_apply, Fin.castSucc_inj]

private theorem restrictVec_single_last {n : ℕ} :
    restrictVec (Pi.single (Fin.last n) (1 : ℝ)) = 0 := by
  funext i
  simp only [restrictVec, Pi.single_apply, Fin.castSucc_ne_last, ↓reduceIte, Pi.zero_apply]

/-- Pulling back a smooth general rate along `restrictVec` yields a smooth general rate on
`S.map Fin.castSuccEmb`. -/
theorem isSmoothGeneralRate_pullback {n : ℕ} {S : Finset (Fin n)} {f : Vec n → ℝ}
    (hf : IsSmoothGeneralRate S f) :
    IsSmoothGeneralRate (S.map Fin.castSuccEmb) (fun x : Vec (n + 1) => f (restrictVec x)) := by
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec (n + 1) => f (restrictVec x)) :=
    hf.smooth.comp (restrictVecCLM n).contDiff
  refine
    { contDiffOn := (hsmooth.of_le (by simp)).contDiffOn
      pos := fun x hx => hf.pos (restrictVec x) fun i => hx i.castSucc
      dependsOnly := fun x hx y hy hxy =>
        hf.dependsOnly (restrictVec x) (fun i => hx i.castSucc)
          (restrictVec y) (fun i => hy i.castSucc)
          fun j hj => hxy j.castSucc (Finset.mem_map.mpr ⟨j, hj, rfl⟩)
      partialPos := fun x hx j hj => by
        obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hj
        have hfd : HasFDerivAt (fun y : Vec (n + 1) => f (restrictVec y))
            ((fderiv ℝ f (restrictVec x)).comp (restrictVecCLM n)) x :=
          (hf.smooth.differentiable (by decide) (restrictVec x)).hasFDerivAt.comp x
            (restrictVecCLM n).hasFDerivAt
        rw [hfd.fderiv]
        simp only [ContinuousLinearMap.comp_apply, restrictVecCLM_apply, Fin.castSuccEmb_apply,
          restrictVec_single_castSucc]
        exact hf.partialPos (restrictVec x) (fun i => hx i.castSucc) k hk
      smooth := hsmooth
      vanishIff := fun x hx => by
        rw [hf.vanishIff (restrictVec x) (fun i => hx i.castSucc)]
        constructor
        · rintro ⟨k, hk, hxk⟩
          exact ⟨k.castSucc, Finset.mem_map.mpr ⟨k, hk, rfl⟩, hxk⟩
        · rintro ⟨j, hj, hxj⟩
          obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hj
          exact ⟨k, hk, hxj⟩
      nonnegOnClosed := fun x hx => hf.nonnegOnClosed (restrictVec x) fun i => hx i.castSucc }

/-- Extended kinetics on `pathNetwork (n + 1)` with coupling parameter `η`:
existing reactions pull back along `restrictVec`, while the appended species `Xₙ` has
unit inflow `1`, linear outflow `xₙ`, catalytic production `η xₙ`, and mass-action mixed sink
`η xₙ₋₁ xₙ`. -/
def extendRates (n : ℕ) (_hn : 1 ≤ n) (v : PathRxn n → Vec n → ℝ) (η : ℝ) :
    PathRxn (n + 1) → Vec (n + 1) → ℝ
  | .inflow i =>
      if hi : i.1 < n then fun x => v (.inflow ⟨i.1, hi⟩) (restrictVec x) else fun _ => 1
  | .outflow i =>
      if hi : i.1 < n then fun x => v (.outflow ⟨i.1, hi⟩) (restrictVec x) else fun x => x i
  | .catProd k =>
      if hk : k.1 < n - 1 then fun x => v (.catProd ⟨k.1, hk⟩) (restrictVec x)
      else fun x => η * x (pathHi k)
  | .mixedSink k =>
      if hk : k.1 < n - 1 then fun x => v (.mixedSink ⟨k.1, hk⟩) (restrictVec x)
      else fun x => η * x (pathLo k) * x (pathHi k)

/-- Extended vector field `F_ext η = networkODE (pathNetwork (n + 1)) (extendRates n hn v η)`. -/
def extendODE (n : ℕ) (hn : 1 ≤ n) (v : PathRxn n → Vec n → ℝ) (η : ℝ) (x : Vec (n + 1)) :
    Vec (n + 1) :=
  networkODE (pathNetwork (n + 1)) (extendRates n hn v η) x

/-- For `η > 0`, `extendRates n hn v η` is a complete smooth general kinetics on
`pathNetwork (n + 1)`. -/
theorem extendRates_isSmoothGeneral {n : ℕ} (hn : 1 ≤ n)
    {v : PathRxn n → Vec n → ℝ} (hv : IsSmoothGeneralKinetics (pathNetwork n) v)
    {η : ℝ} (hη : 0 < η) :
    IsSmoothGeneralKinetics (pathNetwork (n + 1)) (extendRates n hn v η) := by
  intro r
  cases r with
  | inflow i =>
    simp only [extendRates, pathNetwork]
    split_ifs with hi
    · have hS : (∅ : Finset (Fin (n + 1))) = (∅ : Finset (Fin n)).map Fin.castSuccEmb := by simp
      rw [hS]
      exact isSmoothGeneralRate_pullback (hv (.inflow ⟨i.1, hi⟩))
    · exact isSmoothGeneralRate_const 1 zero_lt_one
  | outflow i =>
    simp only [extendRates, pathNetwork]
    split_ifs with hi
    · have hS : ({i} : Finset (Fin (n + 1))) =
          ({⟨i.1, hi⟩} : Finset (Fin n)).map Fin.castSuccEmb := by
        ext j; simp [Fin.ext_iff]
      rw [hS]
      exact isSmoothGeneralRate_pullback (hv (.outflow ⟨i.1, hi⟩))
    · simpa using isSmoothGeneralRate_linear i 1 zero_lt_one
  | catProd k =>
    simp only [extendRates, pathNetwork]
    split_ifs with hk
    · have hS : ({pathHi k} : Finset (Fin (n + 1))) =
          ({pathHi (⟨k.1, hk⟩ : Fin (n - 1))} : Finset (Fin n)).map Fin.castSuccEmb := by
        ext j; simp [Fin.ext_iff, pathHi]
      rw [hS]
      exact isSmoothGeneralRate_pullback (hv (.catProd ⟨k.1, hk⟩))
    · exact isSmoothGeneralRate_linear (pathHi k) η hη
  | mixedSink k =>
    simp only [extendRates, pathNetwork]
    split_ifs with hk
    · have hS : ({pathLo k, pathHi k} : Finset (Fin (n + 1))) =
          ({pathLo (⟨k.1, hk⟩ : Fin (n - 1)), pathHi (⟨k.1, hk⟩ : Fin (n - 1))} : Finset (Fin n)).map
            Fin.castSuccEmb := by
        ext j
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_map, Fin.castSuccEmb_apply,
          Fin.ext_iff, Fin.val_castSucc, pathLo, pathHi]
        constructor
        · rintro (hj | hj)
          · exact ⟨⟨k.1, by omega⟩, Or.inl (by simp), hj.symm⟩
          · exact ⟨⟨k.1 + 1, by omega⟩, Or.inr (by simp), hj.symm⟩
        · rintro ⟨a, ha | ha, hja⟩
          · exact Or.inl (hja.symm.trans ha)
          · exact Or.inr (hja.symm.trans ha)
      rw [hS]
      exact isSmoothGeneralRate_pullback (hv (.mixedSink ⟨k.1, hk⟩))
    · exact isSmoothGeneralRate_massAction_binary (pathLo_ne_pathHi k) η hη

private theorem sum_fin_pred_succ {n : ℕ} (hn : 1 ≤ n) (f : Fin ((n + 1) - 1) → ℝ) :
    (∑ k : Fin ((n + 1) - 1), f k) =
      (∑ k : Fin (n - 1), f ⟨k.1, by omega⟩) + f ⟨n - 1, by omega⟩ := by
  have heq : (n + 1) - 1 = (n - 1) + 1 := by omega
  let e : Fin ((n + 1) - 1) ≃ Fin ((n - 1) + 1) := finCongr heq
  rw [Fintype.sum_equiv e f (fun k => f (e.symm k)) (fun k => by simp)]
  rw [Fin.sum_univ_castSucc]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun k _ => rfl)
    (congrArg f (Fin.ext (by simp [e, finCongr])))

theorem extendODE_castSucc {n : ℕ} (hn : 1 ≤ n) (v : PathRxn n → Vec n → ℝ)
    (η : ℝ) (x : Vec (n + 1)) (i : Fin n) :
    extendODE n hn v η x i.castSucc =
      networkODE (pathNetwork n) v (restrictVec x) i +
        if i.1 = n - 1 then η * x (Fin.last n) else 0 := by
  unfold extendODE
  rw [networkODE_pathNetwork_apply, networkODE_pathNetwork_apply]
  have hi_lt : i.castSucc.1 < n := i.2
  have hin : extendRates n hn v η (.inflow i.castSucc) x = v (.inflow i) (restrictVec x) := by
    simp only [extendRates, hi_lt, ↓reduceDIte]
    rfl
  have hout : extendRates n hn v η (.outflow i.castSucc) x = v (.outflow i) (restrictVec x) := by
    simp only [extendRates, hi_lt, ↓reduceDIte]
    rfl
  have hcat :
      (∑ k : Fin ((n + 1) - 1), if i.castSucc = pathLo k then extendRates n hn v η (.catProd k) x else 0) =
      (∑ k : Fin (n - 1), if i = pathLo k then v (.catProd k) (restrictVec x) else 0) +
        if i.1 = n - 1 then η * x (Fin.last n) else 0 := by
    rw [sum_fin_pred_succ hn]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hk : k.1 < n - 1 := k.2
      simp only [extendRates, hk, ↓reduceDIte, Fin.ext_iff, Fin.val_castSucc, pathLo]
    · have hnot : ¬ (n - 1 < n - 1) := lt_irrefl _
      have hlast : pathHi (⟨n - 1, by omega⟩ : Fin ((n + 1) - 1)) = Fin.last n := by
        apply Fin.ext; simp [pathHi]; omega
      simp only [extendRates, hnot, ↓reduceDIte, hlast, Fin.ext_iff, Fin.val_castSucc, pathLo]
  have hmix :
      (∑ k : Fin ((n + 1) - 1), if i.castSucc = pathHi k then extendRates n hn v η (.mixedSink k) x else 0) =
      (∑ k : Fin (n - 1), if i = pathHi k then v (.mixedSink k) (restrictVec x) else 0) := by
    rw [sum_fin_pred_succ hn]
    have hlast_ne : i.castSucc ≠ pathHi (⟨n - 1, by omega⟩ : Fin ((n + 1) - 1)) := by
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_castSucc, pathHi] at hv
      omega
    rw [ite_eq_right hlast_ne, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : k.1 < n - 1 := k.2
    simp only [extendRates, hk, ↓reduceDIte, Fin.ext_iff, Fin.val_castSucc, pathHi]
  rw [hin, hout, hcat, hmix]
  ring

theorem extendODE_last {n : ℕ} (hn : 1 ≤ n) (v : PathRxn n → Vec n → ℝ)
    (η : ℝ) (x : Vec (n + 1)) :
    extendODE n hn v η x (Fin.last n) =
      1 - x (Fin.last n) - η * x ⟨n - 1, by omega⟩ * x (Fin.last n) := by
  unfold extendODE
  rw [networkODE_pathNetwork_apply]
  have hin : extendRates n hn v η (.inflow (Fin.last n)) x = 1 := by
    simp [extendRates]
  have hout : extendRates n hn v η (.outflow (Fin.last n)) x = x (Fin.last n) := by
    simp [extendRates]
  have hcat : (∑ k : Fin ((n + 1) - 1),
      if Fin.last n = pathLo k then extendRates n hn v η (.catProd k) x else 0) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : Fin.last n ≠ pathLo k := by
      intro h; have := congrArg Fin.val h; simp [pathLo] at this; omega
    rw [ite_eq_right hne]
  have hmix : (∑ k : Fin ((n + 1) - 1),
      if Fin.last n = pathHi k then extendRates n hn v η (.mixedSink k) x else 0) =
      η * x ⟨n - 1, by omega⟩ * x (Fin.last n) := by
    rw [sum_fin_pred_succ hn]
    have hfirst : (∑ k : Fin (n - 1),
        if Fin.last n = pathHi (⟨k.1, by omega⟩ : Fin ((n + 1) - 1)) then
          extendRates n hn v η (.mixedSink ⟨k.1, by omega⟩) x else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne : Fin.last n ≠ pathHi (⟨k.1, by omega⟩ : Fin ((n + 1) - 1)) := by
        intro h; have := congrArg Fin.val h; simp [pathHi] at this; omega
      rw [ite_eq_right hne]
    have hlast_hi : pathHi (⟨n - 1, by omega⟩ : Fin ((n + 1) - 1)) = Fin.last n := by
      apply Fin.ext; simp [pathHi]; omega
    have hlast_lo : pathLo (⟨n - 1, by omega⟩ : Fin ((n + 1) - 1)) = ⟨n - 1, by omega⟩ := by
      apply Fin.ext; simp [pathLo]
    have hnot_k : ¬ (n - 1 < n - 1) := lt_irrefl _
    rw [hfirst, zero_add, ite_eq_left hlast_hi.symm]
    simp only [extendRates, hnot_k, ↓reduceDIte, hlast_lo, hlast_hi]
  rw [hin, hout, hcat, hmix]
  ring

theorem contDiff_networkODE {n : ℕ} {N : ReactionNetwork n} {v : N.R → Vec n → ℝ}
    (hv : IsSmoothGeneralKinetics N v) :
    ContDiff ℝ (⊤ : ℕ∞) (networkODE N v) := by
  rw [contDiff_pi]
  intro i
  have hfun : (fun x : Vec n => networkODE N v x i) =
      fun x => ∑ r : N.R, v r x * N.stoich r i := by
    funext x
    simp [networkODE, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hfun]
  exact ContDiff.sum fun r _ => (hv r).smooth.mul contDiff_const

theorem contDiff_extendODE_joint {n : ℕ} (hn : 1 ≤ n) {v : PathRxn n → Vec n → ℝ}
    (hv : IsSmoothGeneralKinetics (pathNetwork n) v) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × Vec (n + 1) => extendODE n hn v q.1 q.2) := by
  have hF_old : ContDiff ℝ (⊤ : ℕ∞) (networkODE (pathNetwork n) v) := contDiff_networkODE hv
  rw [contDiff_pi]
  intro a
  refine Fin.lastCases ?_ (fun i => ?_) a
  · have hfun : (fun q : ℝ × Vec (n + 1) => extendODE n hn v q.1 q.2 (Fin.last n)) =
        fun q => 1 - q.2 (Fin.last n) - q.1 * q.2 ⟨n - 1, by omega⟩ * q.2 (Fin.last n) := by
      funext q; exact extendODE_last hn v q.1 q.2
    rw [hfun]
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × Vec (n + 1) => q.2 (Fin.last n)) :=
      (projCoord (Fin.last n)).contDiff.comp contDiff_snd
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × Vec (n + 1) => q.2 ⟨n - 1, by omega⟩) :=
      (projCoord ⟨n - 1, by omega⟩).contDiff.comp contDiff_snd
    exact (contDiff_const.sub h1).sub ((contDiff_fst.mul h2).mul h1)
  · have hfun : (fun q : ℝ × Vec (n + 1) => extendODE n hn v q.1 q.2 i.castSucc) =
        fun q => networkODE (pathNetwork n) v (restrictVec q.2) i +
          if i.1 = n - 1 then q.1 * q.2 (Fin.last n) else 0 := by
      funext q; exact extendODE_castSucc hn v q.1 q.2 i
    rw [hfun]
    have hbase : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × Vec (n + 1) =>
        networkODE (pathNetwork n) v (restrictVec q.2) i) :=
      ((contDiff_pi.mp hF_old) i).comp ((restrictVecCLM n).contDiff.comp contDiff_snd)
    refine hbase.add ?_
    split_ifs
    · exact contDiff_fst.mul ((projCoord (Fin.last n)).contDiff.comp contDiff_snd)
    · exact contDiff_const

theorem contDiff1_extendODE_fixed {n : ℕ} (hn : 1 ≤ n) {v : PathRxn n → Vec n → ℝ}
    (hv : IsSmoothGeneralKinetics (pathNetwork n) v) (η : ℝ) :
    ContDiff ℝ 1 (extendODE n hn v η) :=
  ((contDiff_extendODE_joint hn hv).comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)

/-- Block-diagonal Jacobian of `extendODE n hn v 0` at every `x : Vec (n + 1)`. -/
theorem jacobian_extendODE_zero {n : ℕ} (hn : 1 ≤ n) {v : PathRxn n → Vec n → ℝ}
    (hv : IsSmoothGeneralKinetics (pathNetwork n) v) (x : Vec (n + 1)) :
    (∀ i j : Fin n, jacobian (extendODE n hn v 0) x i.castSucc j.castSucc =
      jacobian (networkODE (pathNetwork n) v) (restrictVec x) i j) ∧
    (∀ i : Fin n, jacobian (extendODE n hn v 0) x i.castSucc (Fin.last n) = 0) ∧
    (∀ j : Fin n, jacobian (extendODE n hn v 0) x (Fin.last n) j.castSucc = 0) ∧
    jacobian (extendODE n hn v 0) x (Fin.last n) (Fin.last n) = -1 := by
  have hF_old_diff : DifferentiableAt ℝ (networkODE (pathNetwork n) v) (restrictVec x) :=
    (contDiff_networkODE hv).differentiable (by decide) (restrictVec x)
  have hcoord : ∀ a : Fin (n + 1), ∀ h : Vec (n + 1),
      fderiv ℝ (extendODE n hn v 0) x h a =
        fderiv ℝ (fun y => extendODE n hn v 0 y a) x h := fun a h => by
    have hfd := ((contDiff1_extendODE_fixed hn hv 0).differentiable (by decide) x).hasFDerivAt
    have hcomp : HasFDerivAt (fun y => extendODE n hn v 0 y a)
        ((projCoord a).comp (fderiv ℝ (extendODE n hn v 0) x)) x :=
      (projCoord a).hasFDerivAt.comp x hfd
    rw [hcomp.fderiv]
    rfl
  have hcast_fd : ∀ i : Fin n,
      fderiv ℝ (fun y => extendODE n hn v 0 y i.castSucc) x =
        ((projCoord i).comp (fderiv ℝ (networkODE (pathNetwork n) v) (restrictVec x))).comp
          (restrictVecCLM n) := fun i => by
    have heq : (fun y : Vec (n + 1) => extendODE n hn v 0 y i.castSucc) =
        fun y => networkODE (pathNetwork n) v (restrictVec y) i := by
      funext y
      rw [extendODE_castSucc hn v 0 y i]
      simp
    rw [heq]
    exact (((projCoord i).hasFDerivAt.comp (restrictVec x) hF_old_diff.hasFDerivAt).comp x
      (restrictVecCLM n).hasFDerivAt).fderiv
  have hlast_fd : fderiv ℝ (fun y => extendODE n hn v 0 y (Fin.last n)) x =
      -(projCoord (Fin.last n)) := by
    have heq : (fun y : Vec (n + 1) => extendODE n hn v 0 y (Fin.last n)) =
        fun y => (1 : ℝ) - y (Fin.last n) := by
      funext y
      rw [extendODE_last hn v 0 y]
      ring
    rw [heq]
    have hfd : HasFDerivAt (fun y : Vec (n + 1) => (1 : ℝ) - y (Fin.last n))
        (-(projCoord (Fin.last n))) x := by
      simpa using (hasFDerivAt_const (1 : ℝ) x).fun_sub (projCoord (Fin.last n)).hasFDerivAt
    exact hfd.fderiv
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    rw [jacobian_apply, hcoord, hcast_fd]
    simp only [ContinuousLinearMap.comp_apply, restrictVecCLM_apply, restrictVec_single_castSucc,
      ContinuousLinearMap.proj_apply, jacobian_apply]
  · intro i
    rw [jacobian_apply, hcoord, hcast_fd]
    simp only [ContinuousLinearMap.comp_apply, restrictVecCLM_apply, restrictVec_single_last,
      map_zero]
  · intro j
    rw [jacobian_apply, hcoord, hlast_fd]
    simp only [neg_apply, ContinuousLinearMap.proj_apply,
      Pi.single_eq_of_ne (Fin.castSucc_ne_last j).symm, neg_zero]
  · rw [jacobian_apply, hcoord, hlast_fd]
    simp only [neg_apply, ContinuousLinearMap.proj_apply, Pi.single_eq_same]

/-! ### Part 3: Unperturbed Orbit `Γ₀`, Block Fundamental Matrix `Φ_ext0`, and Hyperbolicity at `η = 0` -/

/-- Index equivalence `Fin n ⊕ Fin 1 ≃ Fin (n + 1)` putting `Fin n` first and `Fin.last n` last. -/
private def lastBlockEquiv (n : ℕ) : Fin n ⊕ Fin 1 ≃ Fin (n + 1) where
  toFun
    | Sum.inl i => i.castSucc
    | Sum.inr _ => Fin.last n
  invFun a := Fin.lastCases (Sum.inr 0) Sum.inl a
  left_inv x := by
    rcases x with i | j
    · simp
    · fin_cases j; simp
  right_inv a := by
    refine Fin.lastCases ?_ (fun i => ?_) a <;> simp

/-- Block-diagonal fundamental matrix `diag(Φ_old(t), exp(-t))` along `Γ₀(t) = (γ(t), 1)`. -/
private noncomputable def blockFundMat {n : ℕ} (Φ_old : ℝ → Mat n) (t : ℝ) : Mat (n + 1) :=
  fun a b =>
    if ha : a.1 < n then
      if hb : b.1 < n then Φ_old t ⟨a.1, ha⟩ ⟨b.1, hb⟩ else 0
    else
      if b.1 < n then 0 else Real.exp (-t)

private theorem blockFundMat_zero {n : ℕ} {Φ_old : ℝ → Mat n} (hΦ0 : Φ_old 0 = 1) :
    blockFundMat Φ_old 0 = 1 := by
  ext a b
  simp only [blockFundMat, Matrix.one_apply, neg_zero, Real.exp_zero]
  by_cases ha : a.1 < n <;> by_cases hb : b.1 < n
  · simp only [ha, hb, ↓reduceDIte]
    have h := congrFun (congrFun hΦ0 ⟨a.1, ha⟩) ⟨b.1, hb⟩
    simp only [Matrix.one_apply, Fin.ext_iff] at h ⊢
    exact h
  · have hne : a ≠ b := fun hab => hb (hab ▸ ha)
    simp [ha, hb, hne]
  · have hne : a ≠ b := fun hab => ha (hab.symm ▸ hb)
    simp [ha, hb, hne]
  · have ha_eq : a.1 = n := by omega
    have hb_eq : b.1 = n := by omega
    have hab : a = b := Fin.ext (ha_eq.trans hb_eq.symm)
    simp [hb, hab]

private theorem blockFundMat_hasDerivAt {n : ℕ} (hn : 1 ≤ n)
    {v : PathRxn n → Vec n → ℝ} (hv : IsSmoothGeneralKinetics (pathNetwork n) v)
    {γ : ℝ → Vec n} {Φ_old : ℝ → Mat n}
    (hΦd : ∀ t : ℝ, ∀ i j : Fin n,
      HasDerivAt (fun s => Φ_old s i j)
        ((jacobian (networkODE (pathNetwork n) v) (γ t) * Φ_old t) i j) t)
    (t : ℝ) (a b : Fin (n + 1)) :
    HasDerivAt (fun s => blockFundMat Φ_old s a b)
      ((jacobian (extendODE n hn v 0) (Fin.snoc (γ t) (1 : ℝ)) * blockFundMat Φ_old t) a b) t := by
  have hres : restrictVec (Fin.snoc (γ t) (1 : ℝ)) = γ t := by
    funext i; simp [restrictVec, Fin.snoc_castSucc]
  obtain ⟨hJ_tl, hJ_tr, hJ_bl, hJ_br⟩ := jacobian_extendODE_zero hn hv (Fin.snoc (γ t) (1 : ℝ))
  rw [hres] at hJ_tl
  have hmul : ∀ (a b : Fin (n + 1)),
      (jacobian (extendODE n hn v 0) (Fin.snoc (γ t) (1 : ℝ)) * blockFundMat Φ_old t) a b =
        if ha : a.1 < n then
          if hb : b.1 < n then
            (jacobian (networkODE (pathNetwork n) v) (γ t) * Φ_old t) ⟨a.1, ha⟩ ⟨b.1, hb⟩
          else 0
        else
          if hb : b.1 < n then 0 else -Real.exp (-t) := fun a b => by
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    refine Fin.lastCases ?_ (fun i => ?_) a <;> refine Fin.lastCases ?_ (fun j => ?_) b
    · have hnot : ¬ (Fin.last n).1 < n := by simp
      simp only [hnot, ↓reduceDIte, ↓reduceIte, hJ_bl, hJ_br, zero_mul, Finset.sum_const_zero,
        zero_add, blockFundMat]
      ring
    · have hnot : ¬ (Fin.last n).1 < n := by simp
      have hj : j.castSucc.1 < n := j.2
      simp only [hnot, hj, ↓reduceDIte, ↓reduceIte, hJ_bl, hJ_br, zero_mul, Finset.sum_const_zero,
        zero_add, blockFundMat, mul_zero]
    · have hi : i.castSucc.1 < n := i.2
      have hnot : ¬ (Fin.last n).1 < n := by simp
      simp only [hi, hnot, ↓reduceDIte, hJ_tr, zero_mul, add_zero]
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [blockFundMat, k.2]
    · have hi : i.castSucc.1 < n := i.2
      have hj : j.castSucc.1 < n := j.2
      simp only [hi, hj, ↓reduceDIte, hJ_tr, zero_mul, add_zero, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : k.castSucc.1 < n := k.2
      simp only [hJ_tl, blockFundMat, hk, hj, ↓reduceDIte]
      rfl
  rw [hmul a b]
  by_cases ha : a.1 < n
  · by_cases hb : b.1 < n
    · simp only [blockFundMat, ha, hb, ↓reduceDIte]
      exact hΦd t ⟨a.1, ha⟩ ⟨b.1, hb⟩
    · simp only [blockFundMat, ha, hb, ↓reduceDIte]
      exact hasDerivAt_const t (0 : ℝ)
  · by_cases hb : b.1 < n
    · simp only [blockFundMat, ha, hb, ↓reduceDIte, ↓reduceIte]
      exact hasDerivAt_const t (0 : ℝ)
    · simp only [blockFundMat, ha, hb, ↓reduceDIte, ↓reduceIte]
      have h := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      simpa only [Function.comp_def, mul_neg_one] using h

/-- At `η = 0`, the reduced monodromy `A₀` of `blockFundMat Φ_old T₀` on the coordinate section
`{x_{j₀.castSucc} = c}` has no eigenvalues on the complex unit circle. -/
private theorem unperturbed_reduced_noUnitCircle {n : ℕ} (hn : 1 ≤ n)
    {v : PathRxn n → Vec n → ℝ} (hv : IsSmoothGeneralKinetics (pathNetwork n) v)
    {γ : ℝ → Vec n} {T₀ : ℝ}
    (horb : IsPositiveHyperbolicPeriodicOrbit (networkODE (pathNetwork n) v) γ T₀)
    (j₀ : Fin n) (hv₀ : networkODE (pathNetwork n) v (γ 0) j₀ ≠ 0)
    {Φ_old : ℝ → Mat n} {q_old : Polynomial ℂ}
    (hΦ0 : Φ_old 0 = 1)
    (hΦd : ∀ t : ℝ, ∀ i j : Fin n,
      HasDerivAt (fun s => Φ_old s i j)
        ((jacobian (networkODE (pathNetwork n) v) (γ t) * Φ_old t) i j) t)
    (hchar_old : ((Φ_old T₀).map (algebraMap ℝ ℂ)).charpoly = (Polynomial.X - 1) * q_old)
    (hq_old : ∀ μ : ℂ, ‖μ‖ = 1 → q_old.eval μ ≠ 0) :
    let Γ₀ : ℝ → Vec (n + 1) := fun t => Fin.snoc (γ t) (1 : ℝ)
    let v_ext0 : Vec (n + 1) := extendODE n hn v 0 (Γ₀ 0)
    let M₀ : Mat (n + 1) := blockFundMat Φ_old T₀
    v_ext0 j₀.castSucc ≠ 0 ∧
    M₀.mulVec v_ext0 = v_ext0 ∧
    NoUnitCircleEigenvalue (reducedMonodromy j₀.castSucc v_ext0 M₀) := by
  intro Γ₀ v_ext0 M₀
  have hres0 : restrictVec (Γ₀ 0) = γ 0 := by funext i; simp [restrictVec, Γ₀, Fin.snoc_castSucc]
  have hv_cast : ∀ i : Fin n, v_ext0 i.castSucc = networkODE (pathNetwork n) v (γ 0) i := fun i => by
    simp only [v_ext0, extendODE_castSucc, hres0, zero_mul, ite_self, add_zero]
  have hv_last : v_ext0 (Fin.last n) = 0 := by
    simp only [v_ext0, extendODE_last, Γ₀, Fin.snoc_last, zero_mul, sub_self]
  have hv_ne : v_ext0 j₀.castSucc ≠ 0 := by rwa [hv_cast j₀]
  -- Tangent eigenvector `M₀ *ᵥ v_ext0 = v_ext0`
  have hF_old_c1 : ContDiff ℝ 1 (networkODE (pathNetwork n) v) :=
    (contDiff_networkODE hv).of_le (by simp)
  have hM_old_tan : (Φ_old T₀).mulVec (networkODE (pathNetwork n) v (γ 0)) =
      networkODE (pathNetwork n) v (γ 0) :=
    monodromy_mulVec_tangent horb.periodPos.le (networkODE (pathNetwork n) v) hF_old_c1 γ
      horb.isSol (by simpa using horb.periodic 0) Φ_old hΦ0 (fun t _ i j => hΦd t i j)
  have hM0_tan : M₀.mulVec v_ext0 = v_ext0 := by
    funext a
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
    refine Fin.lastCases ?_ (fun i => ?_) a
    · rw [hv_last, mul_zero, add_zero]
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [M₀, blockFundMat, k.2]
    · rw [hv_last, mul_zero, add_zero, hv_cast i]
      have h1 := congrFun hM_old_tan i
      rw [← h1]
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hi : i.castSucc.1 < n := i.2
      have hk : k.castSucc.1 < n := k.2
      simp only [M₀, blockFundMat, hi, hk, ↓reduceDIte, hv_cast k]
      rfl
  -- Characteristic polynomial of `M₀` via block reindexing
  have hchar_M0 : (M₀.map (algebraMap ℝ ℂ)).charpoly =
      (Polynomial.X - 1) * (q_old * (Polynomial.X - Polynomial.C ((Real.exp (-T₀) : ℝ) : ℂ))) := by
    let e := lastBlockEquiv n
    have hre : (M₀.map (algebraMap ℝ ℂ)).charpoly =
        (Matrix.reindex e.symm e.symm (M₀.map (algebraMap ℝ ℂ))).charpoly :=
      (Matrix.charpoly_reindex e.symm (M₀.map (algebraMap ℝ ℂ))).symm
    rw [hre]
    have hfrom : Matrix.reindex e.symm e.symm (M₀.map (algebraMap ℝ ℂ)) =
        Matrix.fromBlocks ((Φ_old T₀).map (algebraMap ℝ ℂ)) 0 0
          (Matrix.of fun (_ _ : Fin 1) => ((Real.exp (-T₀) : ℝ) : ℂ)) := by
      ext r c
      rcases r with ri | r1 <;> rcases c with cj | c1
      · simp [e, lastBlockEquiv, M₀, blockFundMat]
      · fin_cases c1
        simp [e, lastBlockEquiv, M₀, blockFundMat]
      · fin_cases r1
        simp [e, lastBlockEquiv, M₀, blockFundMat]
      · fin_cases r1; fin_cases c1
        simp [e, lastBlockEquiv, M₀, blockFundMat]
    rw [hfrom, charpoly_fromBlocks_one_zero, hchar_old, mul_assoc]
  -- Compare with `charpoly_monodromy_eq` and cancel `X - 1`
  have hfac := charpoly_monodromy_eq j₀.castSucc v_ext0 hv_ne M₀ hM0_tan
  rw [hchar_M0] at hfac
  have hX1_ne : (Polynomial.X - 1 : Polynomial ℂ) ≠ 0 := by
    intro h
    have := congrArg (Polynomial.eval (0 : ℂ)) h
    norm_num at this
  have hchar_red :
      ((reducedMonodromy j₀.castSucc v_ext0 M₀).map (algebraMap ℝ ℂ)).charpoly =
        q_old * (Polynomial.X - Polynomial.C ((Real.exp (-T₀) : ℝ) : ℂ)) :=
    (mul_left_cancel₀ hX1_ne hfac).symm
  refine ⟨hv_ne, hM0_tan, ?_⟩
  intro μ hμ
  rw [hchar_red, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  refine mul_ne_zero (hq_old μ hμ) ?_
  intro hsub
  have hμ_eq : μ = ((Real.exp (-T₀) : ℝ) : ℂ) := sub_eq_zero.mp hsub
  have hnorm : ‖μ‖ = Real.exp (-T₀) := by
    rw [hμ_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos (-T₀))]
  have hlt : Real.exp (-T₀) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr horb.periodPos)
  linarith

/-! ### Part 4: Volterra IFT on `[0, 1]` and Coordinate-Section Continuation -/

/-- Parameter space `(η, T, x₀)` for the continuation Volterra flow on `[0, 1]`. -/
private abbrev ParamExt (n : ℕ) := ℝ × ℝ × Vec (n + 1)

/-- Scaled autonomous ODE vector field `G(η, T, x₀, x) = T • extendODE n hn v η x`. -/
private def contVecField (n : ℕ) (hn : 1 ≤ n) (v : PathRxn n → Vec n → ℝ)
    (z : ParamExt n × Vec (n + 1)) : Vec (n + 1) :=
  z.1.2.1 • extendODE n hn v z.1.1 z.2

private theorem contDiff1_contVecField {n : ℕ} (hn : 1 ≤ n) {v : PathRxn n → Vec n → ℝ}
    (hv : IsSmoothGeneralKinetics (pathNetwork n) v) :
    ContDiff ℝ 1 (contVecField n hn v) := by
  have hjoint := contDiff_extendODE_joint hn hv
  have hF : ContDiff ℝ (⊤ : ℕ∞) (fun z : ParamExt n × Vec (n + 1) =>
      extendODE n hn v z.1.1 z.2) :=
    hjoint.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  have hT : ContDiff ℝ (⊤ : ℕ∞) (fun z : ParamExt n × Vec (n + 1) => z.1.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_fst)
  exact (hT.smul hF).of_le (by simp)

/-- Derivative of `contVecField` along directions with `dη = 0`. -/
private theorem fderiv_contVecField_zero_deta {n : ℕ} (hn : 1 ≤ n) {v : PathRxn n → Vec n → ℝ}
    (hv : IsSmoothGeneralKinetics (pathNetwork n) v)
    (η T : ℝ) (x₀ x : Vec (n + 1)) (dT : ℝ) (dx₀ dx : Vec (n + 1)) :
    fderiv ℝ (contVecField n hn v) ((η, T, x₀), x) ((0, dT, dx₀), dx) =
      dT • extendODE n hn v η x + T • (jacobian (extendODE n hn v η) x).mulVec dx := by
  let emb : ℝ × Vec (n + 1) × Vec (n + 1) → ParamExt n × Vec (n + 1) :=
    fun q => ((η, q.1, q.2.1), q.2.2)
  let embL : (ℝ × Vec (n + 1) × Vec (n + 1)) →L[ℝ] (ParamExt n × Vec (n + 1)) :=
    ((0 : (ℝ × Vec (n + 1) × Vec (n + 1)) →L[ℝ] ℝ).prod
      ((ContinuousLinearMap.fst ℝ ℝ (Vec (n + 1) × Vec (n + 1))).prod
        ((ContinuousLinearMap.fst ℝ (Vec (n + 1)) (Vec (n + 1))).comp
          (ContinuousLinearMap.snd ℝ ℝ (Vec (n + 1) × Vec (n + 1)))))).prod
      ((ContinuousLinearMap.snd ℝ (Vec (n + 1)) (Vec (n + 1))).comp
        (ContinuousLinearMap.snd ℝ ℝ (Vec (n + 1) × Vec (n + 1))))
  have hemb : HasFDerivAt emb embL (T, x₀, x) := by
    have h1 : HasFDerivAt (fun _ : ℝ × Vec (n + 1) × Vec (n + 1) => η)
        (0 : (ℝ × Vec (n + 1) × Vec (n + 1)) →L[ℝ] ℝ) (T, x₀, x) :=
      hasFDerivAt_const η (T, x₀, x)
    have h2 : HasFDerivAt (fun q : ℝ × Vec (n + 1) × Vec (n + 1) => q.1)
        (ContinuousLinearMap.fst ℝ ℝ (Vec (n + 1) × Vec (n + 1))) (T, x₀, x) :=
      hasFDerivAt_fst
    have h3 : HasFDerivAt (fun q : ℝ × Vec (n + 1) × Vec (n + 1) => q.2.1)
        ((ContinuousLinearMap.fst ℝ (Vec (n + 1)) (Vec (n + 1))).comp
          (ContinuousLinearMap.snd ℝ ℝ (Vec (n + 1) × Vec (n + 1)))) (T, x₀, x) :=
      hasFDerivAt_fst.comp (T, x₀, x) hasFDerivAt_snd
    have h4 : HasFDerivAt (fun q : ℝ × Vec (n + 1) × Vec (n + 1) => q.2.2)
        ((ContinuousLinearMap.snd ℝ (Vec (n + 1)) (Vec (n + 1))).comp
          (ContinuousLinearMap.snd ℝ ℝ (Vec (n + 1) × Vec (n + 1)))) (T, x₀, x) :=
      hasFDerivAt_snd.comp (T, x₀, x) hasFDerivAt_snd
    exact (h1.prodMk (h2.prodMk h3)).prodMk h4
  have hcomp1 : HasFDerivAt (fun q => contVecField n hn v (emb q))
      ((fderiv ℝ (contVecField n hn v) ((η, T, x₀), x)).comp embL) (T, x₀, x) := by
    have hbase : HasFDerivAt (contVecField n hn v)
        (fderiv ℝ (contVecField n hn v) ((η, T, x₀), x)) (emb (T, x₀, x)) :=
      ((contDiff1_contVecField hn hv).differentiable (by decide) ((η, T, x₀), x)).hasFDerivAt
    exact hbase.comp (T, x₀, x) hemb
  have hF_fd : HasFDerivAt (extendODE n hn v η) (fderiv ℝ (extendODE n hn v η) x) x :=
    ((contDiff1_extendODE_fixed hn hv η).differentiable (by decide) x).hasFDerivAt
  have hcomp2 : HasFDerivAt (fun q : ℝ × Vec (n + 1) × Vec (n + 1) => q.1 • extendODE n hn v η q.2.2)
      (T • ((fderiv ℝ (extendODE n hn v η) x).comp
          ((ContinuousLinearMap.snd ℝ (Vec (n + 1)) (Vec (n + 1))).comp
            (ContinuousLinearMap.snd ℝ ℝ (Vec (n + 1) × Vec (n + 1))))) +
        (ContinuousLinearMap.fst ℝ ℝ (Vec (n + 1) × Vec (n + 1))).smulRight
          (extendODE n hn v η x)) (T, x₀, x) := by
    have h1 : HasFDerivAt (fun q : ℝ × Vec (n + 1) × Vec (n + 1) => q.1)
        (ContinuousLinearMap.fst ℝ ℝ (Vec (n + 1) × Vec (n + 1))) (T, x₀, x) :=
      hasFDerivAt_fst
    have h2 : HasFDerivAt (fun q : ℝ × Vec (n + 1) × Vec (n + 1) => extendODE n hn v η q.2.2)
        ((fderiv ℝ (extendODE n hn v η) x).comp
          ((ContinuousLinearMap.snd ℝ (Vec (n + 1)) (Vec (n + 1))).comp
            (ContinuousLinearMap.snd ℝ ℝ (Vec (n + 1) × Vec (n + 1))))) (T, x₀, x) :=
      hF_fd.comp (T, x₀, x) (hasFDerivAt_snd.comp (T, x₀, x) hasFDerivAt_snd)
    exact h1.smul h2
  have huniq := hcomp1.unique hcomp2
  have happ := congrArg (fun L => L (dT, dx₀, dx)) huniq
  change fderiv ℝ (contVecField n hn v) ((η, T, x₀), x) ((0, dT, dx₀), dx) =
      T • fderiv ℝ (extendODE n hn v η) x dx + dT • extendODE n hn v η x at happ
  rw [happ, ← jacobian_mulVec]
  exact add_comm _ _

/-- Exact evaluation of the linearized Volterra operator `L p₀ (0, dT, dx₀)` at `s = 1`
in terms of the unperturbed velocity and fundamental matrix. -/
private theorem cont_L_at_base {n : ℕ} (hn : 1 ≤ n) {v : PathRxn n → Vec n → ℝ}
    (hv : IsSmoothGeneralKinetics (pathNetwork n) v)
    {γ : ℝ → Vec n} {T₀ : ℝ}
    (horb : IsPositiveHyperbolicPeriodicOrbit (networkODE (pathNetwork n) v) γ T₀)
    {Φ_old : ℝ → Mat n} (hΦ0 : Φ_old 0 = 1)
    (hΦd : ∀ t : ℝ, ∀ i j : Fin n,
      HasDerivAt (fun s => Φ_old s i j)
        ((jacobian (networkODE (pathNetwork n) v) (γ t) * Φ_old t) i j) t)
    (L₀ : ParamExt n →L[ℝ] PathSpace 1 (n + 1))
    (hL₀_sol : ∀ (dp : ParamExt n) (t : Set.Icc (0 : ℝ) 1),
      L₀ dp t = dp.2.2 + ∫ s in (0 : ℝ)..(t : ℝ),
        fderiv ℝ (contVecField n hn v)
          ((0, T₀, Fin.snoc (γ 0) (1 : ℝ)),
            Fin.snoc (γ (T₀ * (Set.projIcc 0 1 zero_le_one s).1)) (1 : ℝ))
          (dp, L₀ dp (Set.projIcc 0 1 zero_le_one s)))
    (dT : ℝ) (dx₀ : Vec (n + 1)) :
    L₀ (0, dT, dx₀) ⟨1, ⟨zero_le_one, le_rfl⟩⟩ =
      dT • extendODE n hn v 0 (Fin.snoc (γ 0) (1 : ℝ)) +
        (blockFundMat Φ_old T₀).mulVec dx₀ := by
  let Γ₀ : ℝ → Vec (n + 1) := fun t => Fin.snoc (γ t) (1 : ℝ)
  have hΓ₀_sol : ∀ t : ℝ, HasDerivAt Γ₀ (extendODE n hn v 0 (Γ₀ t)) t := fun t => by
    rw [hasDerivAt_pi]
    intro a
    refine Fin.lastCases ?_ (fun i => ?_) a
    · have hfn : (fun s => Γ₀ s (Fin.last n)) = fun _ => (1 : ℝ) := by
        funext s; simp [Γ₀]
      rw [hfn, extendODE_last]
      simp only [Γ₀, Fin.snoc_last, zero_mul, sub_self]
      exact hasDerivAt_const t (1 : ℝ)
    · have hfn : (fun s => Γ₀ s i.castSucc) = fun s => γ s i := by
        funext s; simp [Γ₀, Fin.snoc_castSucc]
      have hres : restrictVec (Γ₀ t) = γ t := by
        funext k; simp [restrictVec, Γ₀, Fin.snoc_castSucc]
      rw [hfn, extendODE_castSucc, hres]
      simpa only [zero_mul, ite_self, add_zero] using hasDerivAt_coord (horb.isSol t) i
  have hΓ₀_cont : Continuous Γ₀ :=
    continuous_iff_continuousAt.mpr fun t => (hΓ₀_sol t).continuousAt
  have hΓ₀_per : Γ₀ T₀ = Γ₀ 0 := by
    simp only [Γ₀, show γ T₀ = γ 0 from by simpa using horb.periodic 0]
  have hA_cont : ∀ i j : Fin (n + 1),
      Continuous (fun s => (T₀ • jacobian (extendODE n hn v 0) (Γ₀ (T₀ * s))) i j) :=
    fun i j => by
      have hfd : Continuous (fderiv ℝ (extendODE n hn v 0)) :=
        (contDiff1_extendODE_fixed hn hv 0).continuous_fderiv (by decide)
      simp only [Matrix.smul_apply, smul_eq_mul, jacobian_apply]
      exact continuous_const.mul ((continuous_apply i).comp
        ((hfd.comp (hΓ₀_cont.comp (continuous_const.mul continuous_id))).clm_apply continuous_const))
  let dp : ParamExt n := (0, dT, dx₀)
  let integrand : ℝ → Vec (n + 1) := fun s =>
    fderiv ℝ (contVecField n hn v)
      ((0, T₀, Γ₀ 0), Γ₀ (T₀ * (Set.projIcc 0 1 zero_le_one s).1))
      (dp, L₀ dp (Set.projIcc 0 1 zero_le_one s))
  have hint_cont : Continuous integrand := by
    have hfd_c : Continuous (fderiv ℝ (contVecField n hn v)) :=
      (contDiff1_contVecField hn hv).continuous_fderiv (by decide)
    exact (hfd_c.comp (continuous_const.prodMk
      (hΓ₀_cont.comp (continuous_const.mul (continuous_subtypeVal.comp continuous_projIcc))))).clm_apply
      (continuous_const.prodMk ((L₀ dp).continuous.comp continuous_projIcc))
  let z : ℝ → Vec (n + 1) := fun s => dx₀ + ∫ σ in (0 : ℝ)..s, integrand σ
  let w : ℝ → Vec (n + 1) := fun s =>
    (dT * s) • extendODE n hn v 0 (Γ₀ (T₀ * s)) + (blockFundMat Φ_old (T₀ * s)).mulVec dx₀
  have hz_eq : ∀ (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1), z s = L₀ dp ⟨s, hs⟩ := fun s hs =>
    (hL₀_sol dp ⟨s, hs⟩).symm
  have hdiff_0 : (z 0 - w 0) = 0 := by
    simp only [z, w, intervalIntegral.integral_same, add_zero, mul_zero, zero_smul, zero_add,
      blockFundMat_zero hΦ0, Matrix.one_mulVec, sub_self]
  have hdiff_d : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin (n + 1),
      HasDerivAt (fun r => (z r - w r) i)
        ((T₀ • jacobian (extendODE n hn v 0) (Γ₀ (T₀ * s))).mulVec (z s - w s) i) s := by
    intro s hs i
    have hz_d : HasDerivAt (fun r => z r i)
        ((dT • extendODE n hn v 0 (Γ₀ (T₀ * s)) +
          T₀ • (jacobian (extendODE n hn v 0) (Γ₀ (T₀ * s))).mulVec (z s)) i) s := by
      have h1 := hasDerivAt_coord ((hasDerivAt_integral_of_continuous hint_cont s).const_add dx₀) i
      have hp : Set.projIcc 0 1 zero_le_one s = ⟨s, hs⟩ := Set.projIcc_of_mem zero_le_one hs
      have hint_eq : integrand s = dT • extendODE n hn v 0 (Γ₀ (T₀ * s)) +
          T₀ • (jacobian (extendODE n hn v 0) (Γ₀ (T₀ * s))).mulVec (z s) := by
        simp only [integrand, hp, dp]
        rw [← hz_eq s hs]
        exact fderiv_contVecField_zero_deta hn hv 0 T₀ (Γ₀ 0) (Γ₀ (T₀ * s)) dT dx₀ (z s)
      rwa [hint_eq] at h1
    have hw_d : HasDerivAt (fun r => w r i)
        ((dT • extendODE n hn v 0 (Γ₀ (T₀ * s)) +
          T₀ • (jacobian (extendODE n hn v 0) (Γ₀ (T₀ * s))).mulVec (w s)) i) s := by
      have hmul_s : HasDerivAt (fun r : ℝ => T₀ * r) T₀ s := by
        simpa using (hasDerivAt_id s).const_mul T₀
      have hΓ_s : HasDerivAt (fun r => Γ₀ (T₀ * r)) (T₀ • extendODE n hn v 0 (Γ₀ (T₀ * s))) s := by
        simpa only [Function.comp_def] using (hΓ₀_sol (T₀ * s)).scomp s hmul_s
      have hFΓ_s : HasDerivAt (fun r => extendODE n hn v 0 (Γ₀ (T₀ * r)))
          (T₀ • (jacobian (extendODE n hn v 0) (Γ₀ (T₀ * s))).mulVec
            (extendODE n hn v 0 (Γ₀ (T₀ * s)))) s := by
        have hfd := ((contDiff1_extendODE_fixed hn hv 0).differentiable (by decide)
          (Γ₀ (T₀ * s))).hasFDerivAt
        have hc := hfd.comp_hasDerivAt s hΓ_s
        rwa [← jacobian_mulVec, Matrix.mulVec_smul] at hc
      have hterm1 : HasDerivAt (fun r => (dT * r) * extendODE n hn v 0 (Γ₀ (T₀ * r)) i)
          (dT * extendODE n hn v 0 (Γ₀ (T₀ * s)) i +
            (dT * s) * (T₀ • (jacobian (extendODE n hn v 0) (Γ₀ (T₀ * s))).mulVec
              (extendODE n hn v 0 (Γ₀ (T₀ * s)))) i) s := by
        have hd1 : HasDerivAt (fun r : ℝ => dT * r) dT s := by
          simpa using (hasDerivAt_id s).const_mul dT
        exact hd1.fun_mul (hasDerivAt_coord hFΓ_s i)
      have hterm2 : HasDerivAt (fun r => (blockFundMat Φ_old (T₀ * r)).mulVec dx₀ i)
          (((T₀ • (jacobian (extendODE n hn v 0) (Γ₀ (T₀ * s)) * blockFundMat Φ_old (T₀ * s))).mulVec dx₀) i) s := by
        simp only [Matrix.mulVec, dotProduct]
        have hsum : HasDerivAt (fun r => ∑ j : Fin (n + 1), blockFundMat Φ_old (T₀ * r) i j * dx₀ j)
            (∑ j : Fin (n + 1),
              ((jacobian (extendODE n hn v 0) (Γ₀ (T₀ * s)) * blockFundMat Φ_old (T₀ * s)) i j * T₀) *
                dx₀ j) s :=
          HasDerivAt.fun_sum fun j _ =>
            ((blockFundMat_hasDerivAt hn hv hΦd (T₀ * s) i j).comp s hmul_s).mul_const (dx₀ j)
        have heq : (∑ j : Fin (n + 1),
              ((jacobian (extendODE n hn v 0) (Γ₀ (T₀ * s)) * blockFundMat Φ_old (T₀ * s)) i j * T₀) *
                dx₀ j) =
            ∑ j : Fin (n + 1),
              (T₀ • (jacobian (extendODE n hn v 0) (Γ₀ (T₀ * s)) * blockFundMat Φ_old (T₀ * s))) i j *
                dx₀ j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Matrix.smul_apply, smul_eq_mul]; ring
        rwa [heq] at hsum
      have hadd := hterm1.fun_add hterm2
      have hval : dT * extendODE n hn v 0 (Γ₀ (T₀ * s)) i +
            (dT * s) * (T₀ • (jacobian (extendODE n hn v 0) (Γ₀ (T₀ * s))).mulVec
              (extendODE n hn v 0 (Γ₀ (T₀ * s)))) i +
            ((T₀ • (jacobian (extendODE n hn v 0) (Γ₀ (T₀ * s)) * blockFundMat Φ_old (T₀ * s))).mulVec dx₀) i =
          (dT • extendODE n hn v 0 (Γ₀ (T₀ * s)) +
            T₀ • (jacobian (extendODE n hn v 0) (Γ₀ (T₀ * s))).mulVec (w s)) i := by
        simp only [w, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.smul_mulVec,
          Matrix.mulVec_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hval] at hadd
      exact hadd
    have hsub := hz_d.sub hw_d
    have hrhs : (dT • extendODE n hn v 0 (Γ₀ (T₀ * s)) +
          T₀ • (jacobian (extendODE n hn v 0) (Γ₀ (T₀ * s))).mulVec (z s)) i -
        (dT • extendODE n hn v 0 (Γ₀ (T₀ * s)) +
          T₀ • (jacobian (extendODE n hn v 0) (Γ₀ (T₀ * s))).mulVec (w s)) i =
        (T₀ • jacobian (extendODE n hn v 0) (Γ₀ (T₀ * s))).mulVec (z s - w s) i := by
      simp only [Matrix.smul_mulVec, Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
    rwa [hrhs] at hsub
  have hzero := linear_ode_unique_on_Icc zero_le_one
    (fun s => T₀ • jacobian (extendODE n hn v 0) (Γ₀ (T₀ * s))) hA_cont
    (fun s => z s - w s) hdiff_0 hdiff_d 1 ⟨zero_le_one, le_rfl⟩
  have h1 : z 1 = w 1 := sub_eq_zero.mp hzero
  rw [hz_eq 1 ⟨zero_le_one, le_rfl⟩] at h1
  simpa only [w, mul_one, hΓ₀_per] using h1

/-- Volterra + coordinate-section IFT curve: produces a continuous parameter curve
`p_sol(η) = (η, T(η), x₀(η))` for `η` near `0` together with the Volterra flow `U` and its
linearized derivative `L`. -/
private theorem build_continuation_curve {n : ℕ} (hn : 1 ≤ n) {v : PathRxn n → Vec n → ℝ}
    (hv : IsSmoothGeneralKinetics (pathNetwork n) v)
    {γ : ℝ → Vec n} {T₀ : ℝ}
    (horb : IsPositiveHyperbolicPeriodicOrbit (networkODE (pathNetwork n) v) γ T₀)
    (j₀ : Fin n) (hv₀ : networkODE (pathNetwork n) v (γ 0) j₀ ≠ 0)
    {Φ_old : ℝ → Mat n} {q_old : Polynomial ℂ}
    (hΦ0 : Φ_old 0 = 1)
    (hΦd : ∀ t : ℝ, ∀ i j : Fin n,
      HasDerivAt (fun s => Φ_old s i j)
        ((jacobian (networkODE (pathNetwork n) v) (γ t) * Φ_old t) i j) t)
    (hchar_old : ((Φ_old T₀).map (algebraMap ℝ ℂ)).charpoly = (Polynomial.X - 1) * q_old)
    (hq_old : ∀ μ : ℂ, ‖μ‖ = 1 → q_old.eval μ ≠ 0) :
    let Γ₀ : ℝ → Vec (n + 1) := fun t => Fin.snoc (γ t) (1 : ℝ)
    let p₀ : ParamExt n := (0, T₀, Γ₀ 0)
    ∃ (p_sol : ℝ → ParamExt n) (U : ParamExt n → PathSpace 1 (n + 1))
      (L : ParamExt n → (ParamExt n →L[ℝ] PathSpace 1 (n + 1))),
      p_sol 0 = p₀ ∧
      (∀ s : Set.Icc (0 : ℝ) 1, U p₀ s = Γ₀ (T₀ * s.1)) ∧
      Tendsto p_sol (nhds 0) (nhds p₀) ∧
      ContinuousAt U p₀ ∧
      ContinuousAt L p₀ ∧
      (∀ dT dx₀, L p₀ (0, dT, dx₀) ⟨1, ⟨zero_le_one, le_rfl⟩⟩ =
        dT • extendODE n hn v 0 (Γ₀ 0) + (blockFundMat Φ_old T₀).mulVec dx₀) ∧
      (∀ᶠ η in nhds (0 : ℝ),
        (p_sol η).1 = η ∧
        U (p_sol η) ⟨1, ⟨zero_le_one, le_rfl⟩⟩ = (p_sol η).2.2 ∧
        (∀ t : Set.Icc (0 : ℝ) 1,
          U (p_sol η) t = (p_sol η).2.2 + ∫ s in (0 : ℝ)..(t : ℝ),
            (p_sol η).2.1 • extendODE n hn v (p_sol η).1
              (U (p_sol η) (Set.projIcc 0 1 zero_le_one s))) ∧
        (∀ (dp : ParamExt n) (t : Set.Icc (0 : ℝ) 1),
          L (p_sol η) dp t = dp.2.2 + ∫ s in (0 : ℝ)..(t : ℝ),
            fderiv ℝ (contVecField n hn v)
              (p_sol η, U (p_sol η) (Set.projIcc 0 1 zero_le_one s))
              (dp, L (p_sol η) dp (Set.projIcc 0 1 zero_le_one s)))) := by
  intro Γ₀ p₀
  let j₀' : Fin (n + 1) := j₀.castSucc
  obtain ⟨hv_ext0_ne, hM0_tan, hA0_hyp⟩ :=
    unperturbed_reduced_noUnitCircle hn hv horb j₀ hv₀ hΦ0 hΦd hchar_old hq_old
  -- Step 1: Volterra IFT on `[0, 1]`
  have hG_c1 := contDiff1_contVecField hn hv
  have hg_cont : Continuous (Function.uncurry (fun (_ : ℝ) (z : ParamExt n × Vec (n + 1)) =>
      contVecField n hn v z)) := hG_c1.continuous.comp continuous_snd
  have hdg_cont : Continuous (Function.uncurry (fun (_ : ℝ) (z : ParamExt n × Vec (n + 1)) =>
      fderiv ℝ (contVecField n hn v) z)) :=
    (hG_c1.continuous_fderiv (by decide)).comp continuous_snd
  have hg_deriv : ∀ (_ : ℝ) (z : ParamExt n × Vec (n + 1)),
      HasFDerivAt (contVecField n hn v) (fderiv ℝ (contVecField n hn v) z) z :=
    fun _ z => (hG_c1.differentiable (by decide) z).hasFDerivAt
  let x₀_clm : ParamExt n →L[ℝ] Vec (n + 1) :=
    (ContinuousLinearMap.snd ℝ ℝ (Vec (n + 1))).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × Vec (n + 1)))
  have hγ_cont : Continuous γ :=
    continuous_iff_continuousAt.mpr fun t => (horb.isSol t).continuousAt
  have hΓ₀_cont : Continuous Γ₀ := by
    rw [continuous_pi_iff]
    intro a
    refine Fin.lastCases ?_ (fun i => ?_) a
    · simp only [Γ₀, Fin.snoc_last]; exact continuous_const
    · simp only [Γ₀, Fin.snoc_castSucc]; exact (continuous_apply i).comp hγ_cont
  let u₀ : PathSpace 1 (n + 1) :=
    mkPath (fun s : Set.Icc (0 : ℝ) 1 => Γ₀ (T₀ * s.1))
      (hΓ₀_cont.comp (continuous_const.mul continuous_subtypeVal))
  have hu₀_sol : ∀ t : Set.Icc (0 : ℝ) 1,
      u₀ t = x₀_clm p₀ + ∫ s in (0 : ℝ)..(t : ℝ),
        contVecField n hn v (p₀, u₀ (Set.projIcc 0 1 zero_le_one s)) := by
    intro t
    have hΓ₀_sol : ∀ r : ℝ, HasDerivAt Γ₀ (extendODE n hn v 0 (Γ₀ r)) r := fun r => by
      rw [hasDerivAt_pi]
      intro a
      refine Fin.lastCases ?_ (fun i => ?_) a
      · have hfn : (fun s => Γ₀ s (Fin.last n)) = fun _ => (1 : ℝ) := by
          funext s; simp [Γ₀]
        rw [hfn, extendODE_last]
        simp only [Γ₀, Fin.snoc_last, zero_mul, sub_self]
        exact hasDerivAt_const r (1 : ℝ)
      · have hfn : (fun s => Γ₀ s i.castSucc) = fun s => γ s i := by
          funext s; simp [Γ₀, Fin.snoc_castSucc]
        have hres : restrictVec (Γ₀ r) = γ r := by
          funext k; simp [restrictVec, Γ₀, Fin.snoc_castSucc]
        rw [hfn, extendODE_castSucc, hres]
        simpa only [zero_mul, ite_self, add_zero] using hasDerivAt_coord (horb.isSol r) i
    have hcongr : (∫ s in (0 : ℝ)..t.1,
        contVecField n hn v (p₀, u₀ (Set.projIcc 0 1 zero_le_one s))) =
        ∫ s in (0 : ℝ)..t.1, T₀ • extendODE n hn v 0 (Γ₀ (T₀ * s)) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le t.2.1] at hs
      rw [Set.projIcc_of_mem zero_le_one ⟨hs.1, le_trans hs.2 t.2.2⟩]
      rfl
    rw [hcongr]
    have hcont_int : Continuous (fun s : ℝ => T₀ • extendODE n hn v 0 (Γ₀ (T₀ * s))) :=
      ((contDiff1_extendODE_fixed hn hv 0).continuous.comp
        (hΓ₀_cont.comp (continuous_const.mul continuous_id))).const_smul T₀
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => Γ₀ (T₀ * s)) (f' := fun s => T₀ • extendODE n hn v 0 (Γ₀ (T₀ * s)))
      (a := 0) (b := t.1)
      (fun s _ => by
        have h1 := (hΓ₀_sol (T₀ * s)).scomp s (by simpa using (hasDerivAt_id s).const_mul T₀)
        simpa only [Function.comp_def] using h1)
      (hcont_int.intervalIntegrable 0 t.1)
    rw [hftc, mul_zero]
    change Γ₀ (T₀ * t.1) = Γ₀ 0 + (Γ₀ (T₀ * t.1) - Γ₀ 0)
    abel
  obtain ⟨U, L, hU₀, hUL_ev⟩ := volterra_implicit_flow (T := 1) (n := n + 1) zero_le_one
    (fun _ z => contVecField n hn v z) (fun _ z => fderiv ℝ (contVecField n hn v) z)
    hg_cont hdg_cont hg_deriv
    (fun p => x₀_clm p) (fun _ => x₀_clm) continuous_const (fun _ => x₀_clm.hasStrictFDerivAt)
    p₀ u₀ hu₀_sol
  have hUL₀ := hUL_ev.self_of_nhds
  have hU_deriv₀ : HasStrictFDerivAt U (L p₀) p₀ := hUL₀.2.1
  have hL_cont₀ : ContinuousAt L p₀ := hUL₀.2.2.1
  have hL₀_eval : ∀ dT dx₀, L p₀ (0, dT, dx₀) ⟨1, ⟨zero_le_one, le_rfl⟩⟩ =
      dT • extendODE n hn v 0 (Γ₀ 0) + (blockFundMat Φ_old T₀).mulVec dx₀ :=
    fun dT dx₀ => cont_L_at_base hn hv horb hΦ0 hΦd (L p₀)
      (fun dp t => by
        have h := hUL₀.2.2.2 dp t
        simpa [hU₀, u₀, p₀, x₀_clm] using h) dT dx₀
  -- Step 2: Finite-dimensional IFT on the section `{x_{j₀'} = Γ₀ 0 j₀'}`
  let y₀ : Vec n := fun a => Γ₀ 0 (j₀'.succAbove a)
  let secCLM : Vec n →L[ℝ] Vec (n + 1) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun dy => j₀'.insertNth (α := fun _ => ℝ) 0 dy
        map_add' := fun x y => by
          funext i
          refine j₀'.succAboveCases ?_ ?_ i <;> simp
        map_smul' := fun c x => by
          funext i
          refine j₀'.succAboveCases ?_ ?_ i <;> simp }
  let secBase : Vec (n + 1) := j₀'.insertNth (α := fun _ => ℝ) (Γ₀ 0 j₀') 0
  let secMap : Vec n → Vec (n + 1) := fun y => secBase + secCLM y
  have hsec_y₀ : secMap y₀ = Γ₀ 0 := by
    funext i
    refine j₀'.succAboveCases ?_ (fun a => ?_) i <;> simp [secMap, secBase, secCLM, y₀]
  have hsec_deriv : ∀ y, HasStrictFDerivAt secMap secCLM y :=
    fun _ => secCLM.hasStrictFDerivAt.const_add secBase
  let paramMap : ℝ × (ℝ × Vec n) → ParamExt n := fun q => (q.1, q.2.1, secMap q.2.2)
  let paramCLM : (ℝ × (ℝ × Vec n)) →L[ℝ] ParamExt n :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × Vec n)).prod
      (((ContinuousLinearMap.fst ℝ ℝ (Vec n)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Vec n))).prod
        (secCLM.comp ((ContinuousLinearMap.snd ℝ ℝ (Vec n)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × Vec n)))))
  have hparam_deriv : ∀ q, HasStrictFDerivAt paramMap paramCLM q := fun q =>
    hasStrictFDerivAt_fst.prodMk
      ((hasStrictFDerivAt_fst.comp q hasStrictFDerivAt_snd).prodMk
        ((hsec_deriv q.2.2).comp q (hasStrictFDerivAt_snd.comp q hasStrictFDerivAt_snd)))
  let q₀ : ℝ × (ℝ × Vec n) := (0, (T₀, y₀))
  have hparam_q₀ : paramMap q₀ = p₀ := by
    simp [paramMap, q₀, p₀, hsec_y₀]
  let ev1 : PathSpace 1 (n + 1) →L[ℝ] Vec (n + 1) :=
    evalPathCLM (T := 1) (n := n + 1) ⟨1, ⟨zero_le_one, le_rfl⟩⟩
  let H : ℝ × (ℝ × Vec n) → Vec (n + 1) := fun q =>
    ev1 (U (paramMap q)) - secMap q.2.2
  let DH : (ℝ × (ℝ × Vec n)) →L[ℝ] Vec (n + 1) :=
    (ev1.comp ((L p₀).comp paramCLM)) -
      (secCLM.comp ((ContinuousLinearMap.snd ℝ ℝ (Vec n)).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × Vec n))))
  have hH_deriv : HasStrictFDerivAt H DH q₀ := by
    have h1 : HasStrictFDerivAt (fun q => ev1 (U (paramMap q)))
        (ev1.comp ((L p₀).comp paramCLM)) q₀ := by
      have hU_at : HasStrictFDerivAt U (L p₀) (paramMap q₀) := by rwa [hparam_q₀]
      have hUp : HasStrictFDerivAt (fun q => U (paramMap q)) ((L p₀).comp paramCLM) q₀ :=
        hU_at.comp q₀ (hparam_deriv q₀)
      exact ev1.hasStrictFDerivAt.comp q₀ hUp
    have h2 : HasStrictFDerivAt (fun q : ℝ × (ℝ × Vec n) => secMap q.2.2)
        (secCLM.comp ((ContinuousLinearMap.snd ℝ ℝ (Vec n)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × Vec n)))) q₀ :=
      (hsec_deriv y₀).comp q₀ (hasStrictFDerivAt_snd.comp q₀ hasStrictFDerivAt_snd)
    exact h1.sub h2
  let A_cle : (ℝ × Vec n) ≃L[ℝ] Vec (n + 1) :=
    sectionPeriodDerivCLE j₀' (extendODE n hn v 0 (Γ₀ 0)) hv_ext0_ne
      (blockFundMat Φ_old T₀) hM0_tan hA0_hyp
  let B_clm : ℝ →L[ℝ] Vec (n + 1) := DH.comp (ContinuousLinearMap.inl ℝ ℝ (ℝ × Vec n))
  let DΨ_le : (ℝ × (ℝ × Vec n)) ≃ₗ[ℝ] (ℝ × Vec (n + 1)) :=
    { toFun := fun q => (q.1, B_clm q.1 + A_cle q.2)
      invFun := fun r => (r.1, A_cle.symm (r.2 - B_clm r.1))
      map_add' := fun x y => by
        apply Prod.ext
        · rfl
        · simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
      map_smul' := fun c x => by
        apply Prod.ext
        · rfl
        · simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, map_smul, smul_add]
      left_inv := fun q => by
        apply Prod.ext
        · rfl
        · simp
      right_inv := fun r => by
        apply Prod.ext
        · rfl
        · simp }
  let DΨ_cle : (ℝ × (ℝ × Vec n)) ≃L[ℝ] (ℝ × Vec (n + 1)) := DΨ_le.toContinuousLinearEquiv
  let Ψ : ℝ × (ℝ × Vec n) → ℝ × Vec (n + 1) := fun q => (q.1, H q)
  have hΨ_deriv : HasStrictFDerivAt Ψ (DΨ_cle : (ℝ × (ℝ × Vec n)) →L[ℝ] (ℝ × Vec (n + 1))) q₀ := by
    have hraw : HasStrictFDerivAt Ψ ((ContinuousLinearMap.fst ℝ ℝ (ℝ × Vec n)).prod DH) q₀ :=
      hasStrictFDerivAt_fst.prodMk hH_deriv
    have hDeq : (DΨ_cle : (ℝ × (ℝ × Vec n)) →L[ℝ] (ℝ × Vec (n + 1))) =
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × Vec n)).prod DH := by
      apply ContinuousLinearMap.ext
      rintro ⟨dη, dT, dy⟩
      apply Prod.ext
      · rfl
      · change B_clm dη + A_cle (dT, dy) = DH (dη, (dT, dy))
        have hsplit : (dη, (dT, dy)) = (dη, (0 : ℝ × Vec n)) + (0, (dT, dy)) := by
          apply Prod.ext <;> simp
        conv_rhs => rw [hsplit, map_add]
        congr 1
        change dT • extendODE n hn v 0 (Γ₀ 0) +
            (blockFundMat Φ_old T₀ - 1).mulVec (j₀'.insertNth (α := fun _ => ℝ) 0 dy) =
          L p₀ (0, dT, secCLM dy) ⟨1, ⟨zero_le_one, le_rfl⟩⟩ - secCLM dy
        rw [hL₀_eval dT (secCLM dy), Matrix.sub_mulVec, Matrix.one_mulVec]
        change dT • extendODE n hn v 0 (Γ₀ 0) + ((blockFundMat Φ_old T₀).mulVec (secCLM dy) - secCLM dy) = _
        abel
    rwa [hDeq]
  have hΨ₀ : Ψ q₀ = (0, 0) := by
    apply Prod.ext
    · rfl
    · change ev1 (U (paramMap q₀)) - secMap y₀ = 0
      rw [hparam_q₀, hsec_y₀, hU₀]
      change Γ₀ (T₀ * 1) - Γ₀ 0 = 0
      simp [Γ₀, show γ T₀ = γ 0 from by simpa using horb.periodic 0]
  let e := hΨ_deriv.toOpenPartialHomeomorph Ψ
  let sol : ℝ → ℝ × (ℝ × Vec n) := fun η => e.symm (η, 0)
  have h0_mem : (0, (0 : Vec (n + 1))) ∈ e.target := by
    rw [← hΨ₀]
    exact e.map_source (hΨ_deriv.mem_toOpenPartialHomeomorph_source)
  have hsol_0 : sol 0 = q₀ := by
    change e.symm (0, 0) = q₀
    rw [← hΨ₀]
    exact e.left_inv (hΨ_deriv.mem_toOpenPartialHomeomorph_source)
  have hsol_cont : ContinuousAt sol 0 :=
    ContinuousAt.comp (g := e.symm) (f := fun η : ℝ => (η, (0 : Vec (n + 1))))
      (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds h0_mem))
      (continuousAt_id.prodMk continuousAt_const)
  let p_sol : ℝ → ParamExt n := fun η => paramMap (sol η)
  have hp_sol_0 : p_sol 0 = p₀ := by simp [p_sol, hsol_0, hparam_q₀]
  have hp_sol_cont : ContinuousAt p_sol 0 :=
    ContinuousAt.comp (g := paramMap) (f := sol)
      (by simpa [hsol_0] using (hparam_deriv q₀).continuousAt) hsol_cont
  have hp_sol_tendsto : Tendsto p_sol (nhds 0) (nhds p₀) := by
    rw [← hp_sol_0]
    exact hp_sol_cont.tendsto
  have hsol_eq_ev : ∀ᶠ η in nhds (0 : ℝ),
      (p_sol η).1 = η ∧ U (p_sol η) ⟨1, ⟨zero_le_one, le_rfl⟩⟩ = (p_sol η).2.2 := by
    have hmem : ∀ᶠ η in nhds (0 : ℝ), (η, (0 : Vec (n + 1))) ∈ e.target :=
      (continuousAt_id.prodMk continuousAt_const).tendsto.eventually
        (e.open_target.mem_nhds h0_mem)
    filter_upwards [hmem] with η hη
    have hr : Ψ (e.symm (η, 0)) = (η, 0) := e.right_inv hη
    exact ⟨congrArg Prod.fst hr, sub_eq_zero.mp (congrArg Prod.snd hr)⟩
  have hUL_p_ev := hp_sol_tendsto.eventually hUL_ev
  refine ⟨p_sol, U, L, hp_sol_0, fun s => by rw [hU₀]; rfl, hp_sol_tendsto,
    hU_deriv₀.continuousAt, hL_cont₀, hL₀_eval, ?_⟩
  filter_upwards [hsol_eq_ev, hUL_p_ev] with η ⟨h1, hclose⟩ ⟨hU_sol, _, _, hL_sol⟩
  exact ⟨h1, hclose, fun t => hU_sol t, fun dp t => hL_sol dp t⟩

/-- Pick a small `η > 0` along the continuation curve satisfying positivity, nonconstancy of the
first `n` coordinates, and `NoUnitCircleEigenvalue` of the reduced monodromy. -/
private theorem exists_continuation_param {n : ℕ} (hn : 1 ≤ n) {v : PathRxn n → Vec n → ℝ}
    (hv : IsSmoothGeneralKinetics (pathNetwork n) v)
    {γ : ℝ → Vec n} {T₀ : ℝ}
    (horb : IsPositiveHyperbolicPeriodicOrbit (networkODE (pathNetwork n) v) γ T₀)
    (j₀ : Fin n) (hv₀ : networkODE (pathNetwork n) v (γ 0) j₀ ≠ 0) :
    let j₀' : Fin (n + 1) := j₀.castSucc
    ∃ (η T' : ℝ) (x₀' : Vec (n + 1)) (u_path : PathSpace 1 (n + 1))
      (L_p : ParamExt n →L[ℝ] PathSpace 1 (n + 1)),
      0 < η ∧ 0 < T' ∧
      (∀ t : Set.Icc (0 : ℝ) 1,
        u_path t = x₀' + ∫ s in (0 : ℝ)..(t : ℝ),
          T' • extendODE n hn v η (u_path (Set.projIcc 0 1 zero_le_one s))) ∧
      u_path ⟨1, ⟨zero_le_one, le_rfl⟩⟩ = x₀' ∧
      (∀ (dp : ParamExt n) (t : Set.Icc (0 : ℝ) 1),
        L_p dp t = dp.2.2 + ∫ s in (0 : ℝ)..(t : ℝ),
          fderiv ℝ (contVecField n hn v)
            ((η, T', x₀'), u_path (Set.projIcc 0 1 zero_le_one s))
            (dp, L_p dp (Set.projIcc 0 1 zero_le_one s))) ∧
      extendODE n hn v η x₀' j₀' ≠ 0 ∧
      NoUnitCircleEigenvalue (reducedMonodromy j₀' (extendODE n hn v η x₀')
        (fun i j => L_p (0, 0, Pi.single j 1) ⟨1, ⟨zero_le_one, le_rfl⟩⟩ i)) ∧
      (∀ s : Set.Icc (0 : ℝ) 1, ∀ a : Fin (n + 1), 0 < u_path s a) ∧
      (∀ i : Fin n, ∃ s₁ s₂ : Set.Icc (0 : ℝ) 1, u_path s₁ i.castSucc ≠ u_path s₂ i.castSucc) := by
  intro j₀'
  let Γ₀ : ℝ → Vec (n + 1) := fun t => Fin.snoc (γ t) (1 : ℝ)
  let p₀ : ParamExt n := (0, T₀, Γ₀ 0)
  obtain ⟨Φ_old, q_old, hΦ0, hΦd, hchar_old, hq_old⟩ := horb.hyperbolic
  obtain ⟨hv_ext0_ne, _, hA0_hyp⟩ :=
    unperturbed_reduced_noUnitCircle hn hv horb j₀ hv₀ hΦ0 hΦd hchar_old hq_old
  obtain ⟨p_sol, U, L, _, hU₀_val, hp_sol_tendsto, hU_cont₀, hL_cont₀, hL₀_eval, hcurve_ev⟩ :=
    build_continuation_curve hn hv horb j₀ hv₀ hΦ0 hΦd hchar_old hq_old
  have hγ_cont : Continuous γ :=
    continuous_iff_continuousAt.mpr fun t => (horb.isSol t).continuousAt
  have hΓ₀_cont : Continuous Γ₀ := by
    rw [continuous_pi_iff]
    intro a
    refine Fin.lastCases ?_ (fun i => ?_) a
    · simp only [Γ₀, Fin.snoc_last]; exact continuous_const
    · simp only [Γ₀, Fin.snoc_castSucc]; exact (continuous_apply i).comp hγ_cont
  let ev1 : PathSpace 1 (n + 1) →L[ℝ] Vec (n + 1) :=
    evalPathCLM (T := 1) (n := n + 1) ⟨1, ⟨zero_le_one, le_rfl⟩⟩
  have hT_pos_ev : ∀ᶠ η in nhds (0 : ℝ), 0 < (p_sol η).2.1 := by
    have hT_tend : Tendsto (fun η => (p_sol η).2.1) (nhds 0) (nhds T₀) :=
      (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hp_sol_tendsto
    exact hT_tend.eventually (Ioi_mem_nhds horb.periodPos)
  let v_of : ℝ → Vec (n + 1) := fun η => extendODE n hn v (p_sol η).1 (p_sol η).2.2
  have hv_tendsto : Tendsto v_of (nhds 0) (nhds (extendODE n hn v 0 (Γ₀ 0))) := by
    have hF_c : Continuous (fun p : ParamExt n => extendODE n hn v p.1 p.2.2) :=
      (contDiff_extendODE_joint hn hv).continuous.comp
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    exact hF_c.continuousAt.tendsto.comp hp_sol_tendsto
  have hv_ne_ev : ∀ᶠ η in nhds (0 : ℝ), v_of η j₀' ≠ 0 :=
    ((continuous_apply j₀').continuousAt.tendsto.comp hv_tendsto).eventually
      (isOpen_ne.mem_nhds hv_ext0_ne)
  let M_of : ℝ → Mat (n + 1) := fun η i j =>
    L (p_sol η) (0, 0, Pi.single j 1) ⟨1, ⟨zero_le_one, le_rfl⟩⟩ i
  have hL_tendsto : Tendsto (fun η => L (p_sol η)) (nhds 0) (nhds (L p₀)) :=
    hL_cont₀.tendsto.comp hp_sol_tendsto
  have hM_tendsto : ∀ i j : Fin (n + 1),
      Tendsto (fun η => M_of η i j) (nhds 0) (nhds (blockFundMat Φ_old T₀ i j)) := fun i j => by
    have h1 : Tendsto (fun η => L (p_sol η) (0, 0, Pi.single j 1) ⟨1, ⟨zero_le_one, le_rfl⟩⟩ i)
        (nhds 0) (nhds (L p₀ (0, 0, Pi.single j 1) ⟨1, ⟨zero_le_one, le_rfl⟩⟩ i)) :=
      (((continuous_apply i).comp ev1.continuous).comp
        (ContinuousLinearMap.apply ℝ (PathSpace 1 (n + 1)) (0, 0, Pi.single j 1)).continuous).continuousAt.tendsto.comp
        hL_tendsto
    have hval : L p₀ (0, 0, Pi.single j 1) ⟨1, ⟨zero_le_one, le_rfl⟩⟩ i =
        blockFundMat Φ_old T₀ i j := by
      rw [hL₀_eval 0 (Pi.single j 1), zero_smul, zero_add]
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rwa [hval] at h1
  let A_of : ℝ → Mat n := fun η => reducedMonodromy j₀' (v_of η) (M_of η)
  let A₀ : Mat n := reducedMonodromy j₀' (extendODE n hn v 0 (Γ₀ 0)) (blockFundMat Φ_old T₀)
  have hA_tendsto : Tendsto A_of (nhds 0) (nhds A₀) := by
    change Tendsto (fun η a b => A_of η a b) (nhds 0) (nhds (fun a b => A₀ a b))
    rw [tendsto_pi_nhds]
    intro a
    rw [tendsto_pi_nhds]
    intro b
    have hvi : Tendsto (fun η => v_of η (j₀'.succAbove a)) (nhds 0)
        (nhds (extendODE n hn v 0 (Γ₀ 0) (j₀'.succAbove a))) :=
      (continuous_apply (j₀'.succAbove a)).continuousAt.tendsto.comp hv_tendsto
    have hvj : Tendsto (fun η => v_of η j₀') (nhds 0) (nhds (extendODE n hn v 0 (Γ₀ 0) j₀')) :=
      (continuous_apply j₀').continuousAt.tendsto.comp hv_tendsto
    exact (hM_tendsto (j₀'.succAbove a) (j₀'.succAbove b)).sub
      ((hvi.div hvj hv_ext0_ne).mul (hM_tendsto j₀' (j₀'.succAbove b)))
  have hhyp_ev : ∀ᶠ η in nhds (0 : ℝ), NoUnitCircleEigenvalue (A_of η) := by
    have hopen : ∀ᶠ A in nhds A₀, NoUnitCircleEigenvalue A :=
      noUnitCircleEigenvalue_eventually (id : Mat n → Mat n)
        (fun a b => (continuous_apply b).comp (continuous_apply a)) hA0_hyp
    exact hA_tendsto.eventually hopen
  have hU_tendsto : Tendsto (fun η => U (p_sol η)) (nhds 0) (nhds (U p₀)) :=
    hU_cont₀.tendsto.comp hp_sol_tendsto
  -- Uniform positivity on `[0, 1]`
  have hpos_coord : ∀ a : Fin (n + 1),
      ∀ᶠ η in nhds (0 : ℝ), ∀ s : Set.Icc (0 : ℝ) 1, 0 < U (p_sol η) s a := fun a => by
    have hcont_a : ContinuousOn (fun s : ℝ => Γ₀ (T₀ * s) a) (Set.Icc 0 1) :=
      ((continuous_apply a).comp (hΓ₀_cont.comp (continuous_const.mul continuous_id))).continuousOn
    obtain ⟨smin, _, hmin⟩ :=
      isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one) hcont_a
    have hm_pos : 0 < Γ₀ (T₀ * smin) a := by
      refine Fin.lastCases ?_ (fun i => ?_) a
      · simp [Γ₀]
      · simp only [Γ₀, Fin.snoc_castSucc]
        exact horb.positive (T₀ * smin) i
    have hclose : ∀ᶠ η in nhds (0 : ℝ), dist (U (p_sol η)) (U p₀) < Γ₀ (T₀ * smin) a / 2 :=
      (Metric.tendsto_nhds.mp hU_tendsto) (Γ₀ (T₀ * smin) a / 2) (by linarith)
    filter_upwards [hclose] with η hη s
    have hd : |U (p_sol η) s a - Γ₀ (T₀ * s.1) a| < Γ₀ (T₀ * smin) a / 2 := by
      have hu0s : U p₀ s a = Γ₀ (T₀ * s.1) a := congrFun (hU₀_val s) a
      rw [← hu0s]
      have h1 : ‖U (p_sol η) s - U p₀ s‖ ≤ ‖U (p_sol η) - U p₀‖ :=
        BoundedContinuousFunction.norm_coe_le_norm (U (p_sol η) - U p₀) s
      have h2 : |U (p_sol η) s a - U p₀ s a| ≤ ‖U (p_sol η) s - U p₀ s‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (U (p_sol η) s - U p₀ s) a
      rw [dist_eq_norm] at hη
      exact lt_of_le_of_lt (le_trans h2 h1) hη
    have hle : Γ₀ (T₀ * smin) a ≤ Γ₀ (T₀ * s.1) a := hmin s.2
    linarith [(abs_lt.mp hd).1]
  have hpos_ev : ∀ᶠ η in nhds (0 : ℝ), ∀ s : Set.Icc (0 : ℝ) 1, ∀ a : Fin (n + 1),
      0 < U (p_sol η) s a := by
    have hall : ∀ᶠ η in nhds (0 : ℝ), ∀ a : Fin (n + 1), ∀ s : Set.Icc (0 : ℝ) 1,
        0 < U (p_sol η) s a := eventually_all.mpr hpos_coord
    filter_upwards [hall] with η h s a using h a s
  -- Nonconstancy of the first `n` coordinates
  have hnc_coord : ∀ i : Fin n, ∀ᶠ η in nhds (0 : ℝ),
      ∃ s₁ s₂ : Set.Icc (0 : ℝ) 1, U (p_sol η) s₁ i.castSucc ≠ U (p_sol η) s₂ i.castSucc :=
    fun i => by
      obtain ⟨t₁, t₂, hne⟩ := horb.allSpeciesNonconstant i
      let r₁ := periodRem horb.periodPos t₁
      let r₂ := periodRem horb.periodPos t₂
      let s₁ : Set.Icc (0 : ℝ) 1 := ⟨r₁.1 / T₀,
        ⟨div_nonneg r₁.2.1 horb.periodPos.le, (div_le_one horb.periodPos).mpr r₁.2.2⟩⟩
      let s₂ : Set.Icc (0 : ℝ) 1 := ⟨r₂.1 / T₀,
        ⟨div_nonneg r₂.2.1 horb.periodPos.le, (div_le_one horb.periodPos).mpr r₂.2.2⟩⟩
      have hu₁ : U p₀ s₁ i.castSucc = γ t₁ i := by
        rw [hU₀_val s₁]
        have hmul : T₀ * s₁.1 = r₁.1 := mul_div_cancel₀ r₁.1 horb.periodPos.ne'
        have hshift : r₁.1 = t₁ + ((-(⌊t₁ / T₀⌋) : ℤ) : ℝ) * T₀ := by
          change t₁ - (⌊t₁ / T₀⌋ : ℝ) * T₀ = _; push_cast; ring
        rw [hmul, hshift]
        simp only [Fin.snoc_castSucc]
        exact congrFun (periodic_add_int_mul horb.periodic (-(⌊t₁ / T₀⌋)) t₁) i
      have hu₂ : U p₀ s₂ i.castSucc = γ t₂ i := by
        rw [hU₀_val s₂]
        have hmul : T₀ * s₂.1 = r₂.1 := mul_div_cancel₀ r₂.1 horb.periodPos.ne'
        have hshift : r₂.1 = t₂ + ((-(⌊t₂ / T₀⌋) : ℤ) : ℝ) * T₀ := by
          change t₂ - (⌊t₂ / T₀⌋ : ℝ) * T₀ = _; push_cast; ring
        rw [hmul, hshift]
        simp only [Fin.snoc_castSucc]
        exact congrFun (periodic_add_int_mul horb.periodic (-(⌊t₂ / T₀⌋)) t₂) i
      have hgap : 0 < |γ t₁ i - γ t₂ i| := abs_pos.mpr (sub_ne_zero.mpr hne)
      have hclose : ∀ᶠ η in nhds (0 : ℝ), dist (U (p_sol η)) (U p₀) < |γ t₁ i - γ t₂ i| / 4 :=
        (Metric.tendsto_nhds.mp hU_tendsto) (|γ t₁ i - γ t₂ i| / 4) (by linarith)
      filter_upwards [hclose] with η hη
      refine ⟨s₁, s₂, fun heq => ?_⟩
      have hd₁ : |U (p_sol η) s₁ i.castSucc - γ t₁ i| < |γ t₁ i - γ t₂ i| / 4 := by
        conv_lhs => rw [← hu₁]
        have h1 : ‖U (p_sol η) s₁ - U p₀ s₁‖ ≤ ‖U (p_sol η) - U p₀‖ :=
          BoundedContinuousFunction.norm_coe_le_norm (U (p_sol η) - U p₀) s₁
        have h2 : |U (p_sol η) s₁ i.castSucc - U p₀ s₁ i.castSucc| ≤ ‖U (p_sol η) s₁ - U p₀ s₁‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (U (p_sol η) s₁ - U p₀ s₁) i.castSucc
        rw [dist_eq_norm] at hη
        exact lt_of_le_of_lt (le_trans h2 h1) hη
      have hd₂ : |U (p_sol η) s₂ i.castSucc - γ t₂ i| < |γ t₁ i - γ t₂ i| / 4 := by
        conv_lhs => rw [← hu₂]
        have h1 : ‖U (p_sol η) s₂ - U p₀ s₂‖ ≤ ‖U (p_sol η) - U p₀‖ :=
          BoundedContinuousFunction.norm_coe_le_norm (U (p_sol η) - U p₀) s₂
        have h2 : |U (p_sol η) s₂ i.castSucc - U p₀ s₂ i.castSucc| ≤ ‖U (p_sol η) s₂ - U p₀ s₂‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (U (p_sol η) s₂ - U p₀ s₂) i.castSucc
        rw [dist_eq_norm] at hη
        exact lt_of_le_of_lt (le_trans h2 h1) hη
      have htri : |γ t₁ i - γ t₂ i| ≤
          |U (p_sol η) s₁ i.castSucc - γ t₁ i| + |U (p_sol η) s₂ i.castSucc - γ t₂ i| := by
        have hsp : γ t₁ i - γ t₂ i =
            -(U (p_sol η) s₁ i.castSucc - γ t₁ i) + (U (p_sol η) s₂ i.castSucc - γ t₂ i) := by
          rw [heq]; ring
        rw [hsp]
        calc |-(U (p_sol η) s₁ i.castSucc - γ t₁ i) + (U (p_sol η) s₂ i.castSucc - γ t₂ i)|
            ≤ |-(U (p_sol η) s₁ i.castSucc - γ t₁ i)| + |U (p_sol η) s₂ i.castSucc - γ t₂ i| :=
              abs_add_le _ _
          _ = |U (p_sol η) s₁ i.castSucc - γ t₁ i| + |U (p_sol η) s₂ i.castSucc - γ t₂ i| := by
              rw [abs_neg]
      linarith
  have hnc_ev : ∀ᶠ η in nhds (0 : ℝ), ∀ i : Fin n,
      ∃ s₁ s₂ : Set.Icc (0 : ℝ) 1, U (p_sol η) s₁ i.castSucc ≠ U (p_sol η) s₂ i.castSucc :=
    eventually_all.mpr hnc_coord
  -- Step 4: Pick a single small `η > 0` satisfying all conditions
  have hall_ev := hcurve_ev.and (hT_pos_ev.and (hv_ne_ev.and (hhyp_ev.and (hpos_ev.and hnc_ev))))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hall_ev
  have hmem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  obtain ⟨⟨hp1, hclose, hU_sol, hL_sol⟩, hT_pos, hv_ne, hhyp, hpos, hnc⟩ := hδ hmem
  set η : ℝ := δ / 2
  have hη_pos : 0 < η := by positivity
  have hp_eq : p_sol η = (η, (p_sol η).2.1, (p_sol η).2.2) := Prod.ext hp1 rfl
  have hU_sol' : ∀ t : Set.Icc (0 : ℝ) 1,
      U (p_sol η) t = (p_sol η).2.2 + ∫ s in (0 : ℝ)..(t : ℝ),
        (p_sol η).2.1 • extendODE n hn v η
          (U (p_sol η) (Set.projIcc 0 1 zero_le_one s)) := by
    intro t
    have ht := hU_sol t
    rw [hp1] at ht
    exact ht
  have hL_sol' : ∀ (dp : ParamExt n) (t : Set.Icc (0 : ℝ) 1),
      L (p_sol η) dp t = dp.2.2 + ∫ s in (0 : ℝ)..(t : ℝ),
        fderiv ℝ (contVecField n hn v)
          ((η, (p_sol η).2.1, (p_sol η).2.2), U (p_sol η) (Set.projIcc 0 1 zero_le_one s))
          (dp, L (p_sol η) dp (Set.projIcc 0 1 zero_le_one s)) := by
    intro dp t
    have hcongr :
        (∫ s in (0 : ℝ)..(t : ℝ),
          fderiv ℝ (contVecField n hn v)
            ((η, (p_sol η).2.1, (p_sol η).2.2), U (p_sol η) (Set.projIcc 0 1 zero_le_one s))
            (dp, L (p_sol η) dp (Set.projIcc 0 1 zero_le_one s))) =
        ∫ s in (0 : ℝ)..(t : ℝ),
          fderiv ℝ (contVecField n hn v)
            (p_sol η, U (p_sol η) (Set.projIcc 0 1 zero_le_one s))
            (dp, L (p_sol η) dp (Set.projIcc 0 1 zero_le_one s)) :=
      intervalIntegral.integral_congr fun s _ => by rw [hp_eq]
    rw [hcongr]
    exact hL_sol dp t
  have hv_ne' : extendODE n hn v η (p_sol η).2.2 j₀' ≠ 0 := by
    have h1 : extendODE n hn v (p_sol η).1 (p_sol η).2.2 j₀' ≠ 0 := hv_ne
    rw [hp1] at h1
    exact h1
  have hhyp' : NoUnitCircleEigenvalue (reducedMonodromy j₀' (extendODE n hn v η (p_sol η).2.2)
      (fun i j => L (p_sol η) (0, 0, Pi.single j 1) ⟨1, ⟨zero_le_one, le_rfl⟩⟩ i)) := by
    have h1 : NoUnitCircleEigenvalue (reducedMonodromy j₀'
        (extendODE n hn v (p_sol η).1 (p_sol η).2.2)
        (fun i j => L (p_sol η) (0, 0, Pi.single j 1) ⟨1, ⟨zero_le_one, le_rfl⟩⟩ i)) := hhyp
    rw [hp1] at h1
    exact h1
  exact ⟨η, (p_sol η).2.1, (p_sol η).2.2, U (p_sol η), L (p_sol η), hη_pos, hT_pos,
    hU_sol', hclose, hL_sol', hv_ne', hhyp', hpos, hnc⟩

/-! ### Part 5: Global Extension and Assembly of `hyperbolic_continuation_step` -/

/-- Build the global fundamental matrix `Φ_u_ext` on `ℝ` for the rescaled `[0, 1]` flow from
the linearized Volterra operator `L_p`. -/
private theorem build_continuation_monodromy {n : ℕ} (hn : 1 ≤ n)
    {v : PathRxn n → Vec n → ℝ} (hv : IsSmoothGeneralKinetics (pathNetwork n) v)
    (η T' : ℝ) (x₀' : Vec (n + 1)) (u_path : PathSpace 1 (n + 1))
    (L_p : ParamExt n →L[ℝ] PathSpace 1 (n + 1))
    (u_ext : ℝ → Vec (n + 1))
    (hu_ext_per : ∀ s : ℝ, u_ext (s + 1) = u_ext s)
    (hu_ext_on : ∀ (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1), u_ext s = u_path ⟨s, hs⟩)
    (hu_ext_cont : Continuous u_ext)
    (hL_sol : ∀ (dp : ParamExt n) (t : Set.Icc (0 : ℝ) 1),
      L_p dp t = dp.2.2 + ∫ s in (0 : ℝ)..(t : ℝ),
        fderiv ℝ (contVecField n hn v)
          ((η, T', x₀'), u_path (Set.projIcc 0 1 zero_le_one s))
          (dp, L_p dp (Set.projIcc 0 1 zero_le_one s))) :
    ∃ Φ_u_ext : ℝ → Mat (n + 1),
      Φ_u_ext 0 = 1 ∧
      (∀ s : ℝ, ∀ i j : Fin (n + 1),
        HasDerivAt (fun r => Φ_u_ext r i j)
          (((T' • jacobian (extendODE n hn v η) (u_ext s)) * Φ_u_ext s) i j) s) ∧
      Φ_u_ext 1 = fun i j => L_p (0, 0, Pi.single j 1) ⟨1, ⟨zero_le_one, le_rfl⟩⟩ i := by
  let dw_path : Fin (n + 1) → PathSpace 1 (n + 1) := fun j => L_p (0, 0, Pi.single j 1)
  let integrand : Fin (n + 1) → ℝ → Vec (n + 1) := fun j σ =>
    fderiv ℝ (contVecField n hn v)
      ((η, T', x₀'), u_path (Set.projIcc 0 1 zero_le_one σ))
      ((0, 0, Pi.single j 1), dw_path j (Set.projIcc 0 1 zero_le_one σ))
  have hint_cont : ∀ j : Fin (n + 1), Continuous (integrand j) := fun j => by
    have hfd_c : Continuous (fderiv ℝ (contVecField n hn v)) :=
      (contDiff1_contVecField hn hv).continuous_fderiv (by decide)
    exact (hfd_c.comp (continuous_const.prodMk (u_path.continuous.comp continuous_projIcc))).clm_apply
      (continuous_const.prodMk ((dw_path j).continuous.comp continuous_projIcc))
  let dw_ext : Fin (n + 1) → ℝ → Vec (n + 1) := fun j s =>
    Pi.single j 1 + ∫ σ in (0 : ℝ)..s, integrand j σ
  have hdw_cont : ∀ j : Fin (n + 1), Continuous (dw_ext j) := fun j =>
    continuous_const.add (continuous_primitive_of_continuous (hint_cont j))
  have hdw_eq : ∀ (j : Fin (n + 1)) (s : Set.Icc (0 : ℝ) 1), dw_ext j s.1 = dw_path j s :=
    fun j s => (hL_sol (0, 0, Pi.single j 1) s).symm
  let Φ_smooth : ℝ → Mat (n + 1) := fun s i j => dw_ext j s i
  let A_u : ℝ → Mat (n + 1) := fun s => T' • jacobian (extendODE n hn v η) (u_ext s)
  have hA_cont : ∀ i j : Fin (n + 1), Continuous (fun s => A_u s i j) := fun i j => by
    have hfd_c : Continuous (fderiv ℝ (extendODE n hn v η)) :=
      (contDiff1_extendODE_fixed hn hv η).continuous_fderiv (by decide)
    simp only [A_u, Matrix.smul_apply, smul_eq_mul, jacobian_apply]
    exact continuous_const.mul ((continuous_apply i).comp
      ((hfd_c.comp hu_ext_cont).clm_apply continuous_const))
  have hA_per : ∀ s : ℝ, A_u (s + 1) = A_u s := fun s => by simp only [A_u, hu_ext_per]
  have hΦ_cont : ∀ i j : Fin (n + 1), Continuous (fun s => Φ_smooth s i j) := fun i j =>
    (continuous_apply i).comp (hdw_cont j)
  have hΦ0 : Φ_smooth 0 = 1 := by
    ext i j
    simp [Φ_smooth, dw_ext, Matrix.one_apply, Pi.single_apply]
  have hΦ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i j : Fin (n + 1),
      HasDerivAt (fun r => Φ_smooth r i j) ((A_u s * Φ_smooth s) i j) s := fun s hs i j => by
    have h1 := hasDerivAt_coord
      ((hasDerivAt_integral_of_continuous (hint_cont j) s).const_add (Pi.single j 1)) i
    have hp : Set.projIcc 0 1 zero_le_one s = ⟨s, hs⟩ := Set.projIcc_of_mem zero_le_one hs
    have hrhs : integrand j s i = (A_u s * Φ_smooth s) i j := by
      simp only [integrand, hp]
      rw [fderiv_contVecField_zero_deta hn hv η T' x₀' (u_path ⟨s, hs⟩) 0 (Pi.single j 1)
        (dw_path j ⟨s, hs⟩), zero_smul, zero_add, ← hu_ext_on s hs, ← hdw_eq j ⟨s, hs⟩]
      rw [Matrix.mul_apply]
      change (T' • (jacobian (extendODE n hn v η) (u_ext s)).mulVec (dw_ext j s)) i = _
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, A_u, Matrix.smul_apply,
        Φ_smooth]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rwa [hrhs] at h1
  let Φ₀ : Set.Icc (0 : ℝ) 1 → Mat (n + 1) := fun s => Φ_smooth s.1
  have hΦ₀_int : ∀ t : Set.Icc (0 : ℝ) 1, ∀ i j : Fin (n + 1),
      Φ₀ t i j = (1 : Mat (n + 1)) i j +
        ∫ s in (0 : ℝ)..(t : ℝ), (A_u s * Φ₀ (Set.projIcc 0 1 zero_le_one s)) i j := by
    intro t i j
    have hcongr : (∫ s in (0 : ℝ)..t.1, (A_u s * Φ₀ (Set.projIcc 0 1 zero_le_one s)) i j) =
        ∫ s in (0 : ℝ)..t.1, (A_u s * Φ_smooth s) i j := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le t.2.1] at hs
      rw [Set.projIcc_of_mem zero_le_one ⟨hs.1, le_trans hs.2 t.2.2⟩]
    rw [hcongr]
    have hprod_cont : Continuous (fun s => (A_u s * Φ_smooth s) i j) := by
      simp only [Matrix.mul_apply]
      exact continuous_finsetSum _ fun k _ => (hA_cont i k).mul (hΦ_cont k j)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => Φ_smooth s i j) (f' := fun s => (A_u s * Φ_smooth s) i j)
      (a := 0) (b := t.1)
      (fun s hs => by
        rw [Set.uIcc_of_le t.2.1] at hs
        exact hΦ_deriv s ⟨hs.1, le_trans hs.2 t.2.2⟩ i j)
      (hprod_cont.intervalIntegrable 0 t.1)
    have h0ij : Φ_smooth 0 i j = (1 : Mat (n + 1)) i j := congrFun (congrFun hΦ0 i) j
    rw [hftc, h0ij]
    change Φ_smooth t.1 i j = _
    ring
  obtain ⟨Φ_u_ext, hΦu0, hΦu1, hΦud⟩ := fundamental_extend zero_lt_one A_u hA_cont hA_per Φ₀ hΦ0
    (fun i j => (hΦ_cont i j).comp continuous_subtypeVal) hΦ₀_int
  refine ⟨Φ_u_ext, hΦu0, hΦud, ?_⟩
  rw [hΦu1]
  ext i j
  change dw_ext j 1 i = _
  rw [hdw_eq j ⟨1, ⟨zero_le_one, le_rfl⟩⟩]

/-- **Inductive step (`n → n + 1`) of Theorem 1(b):**
If `pathNetwork n` (`n ≥ 1`) admits a complete smooth general kinetics with a positive hyperbolic
periodic orbit, then so does `pathNetwork (n + 1)`. -/
theorem hyperbolic_continuation_step (n : ℕ) (hn : 1 ≤ n)
    (v : PathRxn n → Vec n → ℝ) (hv : IsSmoothGeneralKinetics (pathNetwork n) v)
    (γ_in : ℝ → Vec n) (T₀ : ℝ)
    (horb_in : IsPositiveHyperbolicPeriodicOrbit (networkODE (pathNetwork n) v) γ_in T₀) :
    ∃ v', IsSmoothGeneralKinetics (pathNetwork (n + 1)) v' ∧
      ∃ (γ' : ℝ → Vec (n + 1)) (T' : ℝ),
        IsPositiveHyperbolicPeriodicOrbit (networkODE (pathNetwork (n + 1)) v') γ' T' := by
  have hF_old_c1 : ContDiff ℝ 1 (networkODE (pathNetwork n) v) :=
    (contDiff_networkODE hv).of_le (by simp)
  obtain ⟨γ, horb, hv₀⟩ := orbit_shift_nonzero_velocity hn (networkODE (pathNetwork n) v)
    hF_old_c1 γ_in T₀ horb_in
  let j₀ : Fin n := ⟨0, by omega⟩
  let j₀' : Fin (n + 1) := j₀.castSucc
  obtain ⟨η, T', x₀', u_path, L_p, hη_pos, hT'_pos, hu_sol, hu_close, hL_sol,
    hv_ne, hA_hyp, hu_pos, hu_nc⟩ := exists_continuation_param hn hv horb j₀ hv₀
  have hu0 : u_path ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = x₀' := by
    simpa using hu_sol ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  let u_ext : ℝ → Vec (n + 1) := periodicExtend zero_lt_one u_path
  have hu_ext_per : ∀ s : ℝ, u_ext (s + 1) = u_ext s :=
    periodicExtend_periodic zero_lt_one u_path
  have hu_ext_on : ∀ (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1), u_ext s = u_path ⟨s, hs⟩ :=
    fun _ hs => periodicExtend_eq_on_Icc zero_lt_one u_path (hu_close.trans hu0.symm) hs
  have hu_ext_deriv : ∀ s : ℝ, HasDerivAt u_ext (T' • extendODE n hn v η (u_ext s)) s :=
    periodicExtend_hasDerivAt zero_lt_one (fun x => T' • extendODE n hn v η x)
      ((contDiff1_extendODE_fixed hn hv η).continuous.const_smul T')
      u_path (fun t => by rw [hu0]; simpa using hu_sol t) (hu_close.trans hu0.symm)
  have hu_ext_cont : Continuous u_ext :=
    continuous_iff_continuousAt.mpr fun s => (hu_ext_deriv s).continuousAt
  obtain ⟨Φ_u_ext, hΦu0, hΦud, hΦu1⟩ := build_continuation_monodromy hn hv η T' x₀' u_path L_p
    u_ext hu_ext_per hu_ext_on hu_ext_cont hL_sol
  let γ' : ℝ → Vec (n + 1) := fun t => u_ext (t / T')
  let Φ' : ℝ → Mat (n + 1) := fun t => Φ_u_ext (t / T')
  have hγ'_sol : ∀ t : ℝ, HasDerivAt γ' (extendODE n hn v η (γ' t)) t := fun t => by
    have hdiv : HasDerivAt (fun r : ℝ => r / T') (1 / T') t := by
      simpa using (hasDerivAt_id t).div_const T'
    have hc := (hu_ext_deriv (t / T')).scomp t hdiv
    have hsc : (1 / T') • (T' • extendODE n hn v η (u_ext (t / T'))) =
        extendODE n hn v η (γ' t) := by
      rw [smul_smul, one_div_mul_cancel hT'_pos.ne', one_smul]
    simpa only [Function.comp_def, hsc, γ'] using hc
  have hγ'_per : ∀ t : ℝ, γ' (t + T') = γ' t := fun t => by
    have hdiv : (t + T') / T' = t / T' + 1 := by field_simp [hT'_pos.ne']
    simp only [γ', hdiv, hu_ext_per]
  have hγ'_pos : ∀ t : ℝ, γ' t ∈ PosOrthant (n + 1) := fun t a =>
    hu_pos (periodRem zero_lt_one (t / T')) a
  have hγ'_nc_cast : ∀ i : Fin n, ∃ t₁ t₂ : ℝ, γ' t₁ i.castSucc ≠ γ' t₂ i.castSucc := fun i => by
    obtain ⟨s₁, s₂, hne⟩ := hu_nc i
    refine ⟨T' * s₁.1, T' * s₂.1, ?_⟩
    have h1 : (T' * s₁.1) / T' = s₁.1 := mul_div_cancel_left₀ s₁.1 hT'_pos.ne'
    have h2 : (T' * s₂.1) / T' = s₂.1 := mul_div_cancel_left₀ s₂.1 hT'_pos.ne'
    simpa only [γ', h1, h2, hu_ext_on s₁.1 s₁.2, hu_ext_on s₂.1 s₂.2] using hne
  have hγ'_nc : ∀ a : Fin (n + 1), ∃ t₁ t₂ : ℝ, γ' t₁ a ≠ γ' t₂ a := fun a => by
    refine Fin.lastCases ?_ hγ'_nc_cast a
    by_contra hall
    push Not at hall
    -- If `γ' t (Fin.last n)` were constant `c > 0`, its ODE forces `γ' t ⟨n - 1, _⟩` to be constant
    set c : ℝ := γ' 0 (Fin.last n)
    have hc_pos : 0 < c := hγ'_pos 0 (Fin.last n)
    have hconst : ∀ t : ℝ, γ' t (Fin.last n) = c := fun t => hall t 0
    have hprev_const : ∀ t : ℝ, γ' t (⟨n - 1, by omega⟩ : Fin n).castSucc = (1 - c) / (η * c) :=
      fun t => by
        have hd0 : HasDerivAt (fun s => γ' s (Fin.last n)) 0 t := by
          have hfn : (fun s => γ' s (Fin.last n)) = fun _ => c := funext hconst
          rw [hfn]; exact hasDerivAt_const t c
        have hd1 : HasDerivAt (fun s => γ' s (Fin.last n))
            (extendODE n hn v η (γ' t) (Fin.last n)) t :=
          hasDerivAt_coord (hγ'_sol t) (Fin.last n)
        have hzero : extendODE n hn v η (γ' t) (Fin.last n) = 0 := hd1.unique hd0
        rw [extendODE_last, hconst t] at hzero
        have hηc : η * c ≠ 0 := mul_ne_zero hη_pos.ne' hc_pos.ne'
        have heq : (η * c) * γ' t (⟨n - 1, by omega⟩ : Fin n).castSucc = 1 - c := by
          change (η * c) * γ' t ⟨n - 1, by omega⟩ = 1 - c
          linarith
        exact eq_div_of_mul_eq hηc (by linarith)
    obtain ⟨t₁, t₂, hne⟩ := hγ'_nc_cast ⟨n - 1, by omega⟩
    exact hne ((hprev_const t₁).trans (hprev_const t₂).symm)
  have hΦ'_deriv : ∀ t : ℝ, ∀ i j : Fin (n + 1),
      HasDerivAt (fun s => Φ' s i j) ((jacobian (extendODE n hn v η) (γ' t) * Φ' t) i j) t :=
    fun t i j => by
      have hdiv : HasDerivAt (fun r : ℝ => r / T') (1 / T') t := by
        simpa using (hasDerivAt_id t).div_const T'
      have hc := (hΦud (t / T') i j).comp t hdiv
      have hval : ((T' • jacobian (extendODE n hn v η) (u_ext (t / T'))) * Φ_u_ext (t / T')) i j *
          (1 / T') = (jacobian (extendODE n hn v η) (γ' t) * Φ' t) i j := by
        simp only [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, γ', Φ']
        field_simp [hT'_pos.ne']
      simpa only [Function.comp_def, hval, Φ'] using hc
  have hγ'_0 : γ' 0 = x₀' := by
    simp only [γ', zero_div, hu_ext_on 0 ⟨le_rfl, zero_le_one⟩, hu0]
  let M_end : Mat (n + 1) := fun i j => L_p (0, 0, Pi.single j 1) ⟨1, ⟨zero_le_one, le_rfl⟩⟩ i
  have hΦ'_T' : Φ' T' = M_end := by
    change Φ_u_ext (T' / T') = M_end
    rw [div_self hT'_pos.ne', hΦu1]
  have hM_tan : M_end.mulVec (extendODE n hn v η x₀') = extendODE n hn v η x₀' := by
    have htan := monodromy_mulVec_tangent hT'_pos.le (extendODE n hn v η)
      (contDiff1_extendODE_fixed hn hv η) γ' hγ'_sol (by simpa using hγ'_per 0) Φ'
      (by simp [Φ', zero_div, hΦu0]) (fun t _ i j => hΦ'_deriv t i j)
    rw [hγ'_0, hΦ'_T'] at htan
    exact htan
  refine ⟨extendRates n hn v η, extendRates_isSmoothGeneral hn hv hη_pos, γ', T', ?_⟩
  refine
    { periodPos := hT'_pos
      isSol := hγ'_sol
      periodic := hγ'_per
      positive := hγ'_pos
      allSpeciesNonconstant := hγ'_nc
      hyperbolic := ⟨Φ', ((reducedMonodromy j₀' (extendODE n hn v η x₀') M_end).map
        (algebraMap ℝ ℂ)).charpoly, by simp [Φ', zero_div, hΦu0], hΦ'_deriv, ?_, hA_hyp⟩ }
  rw [hΦ'_T']
  exact charpoly_monodromy_eq j₀' (extendODE n hn v η x₀') hv_ne M_end hM_tan

end BanajiCRN
