module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The Minimally Bistable ERK Network Has at Most Three Positive Steady States per Compatibility Class

Challenge interface for Theorems 1 and 2 of
[Zenodo DOI 10.5281/zenodo.25002165](https://doi.org/10.5281/zenodo.25002165),
settling Conjecture 6.2 of Conradi, Obatake, Shiu, and Tang (*J. Math. Biol.* 82, 2021),
improving the full 18-rate ERK upper bound from 7 to 5, and proving sharp three-steady-state
and at-most-two exponentially stable steady-state bounds (Conjecture 5.10 of Obatake, Shiu,
Tang, and Torres, *J. Math. Biol.* 79, 2019).
-/

@[expose] public section

namespace ConradiErk

open Matrix

/-- All 18 mass-action rate constants of the full ERK phosphorylation network
(Obatake, Shiu, Tang, and Torres 2019, eq. (10)). -/
structure ErkRates where
  k1 : ℝ
  k2 : ℝ
  k3 : ℝ
  kc : ℝ
  kon : ℝ
  koff : ℝ
  l1 : ℝ
  l2 : ℝ
  l3 : ℝ
  lc : ℝ
  lon : ℝ
  loff : ℝ
  m1 : ℝ
  m2 : ℝ
  m3 : ℝ
  n1 : ℝ
  n2 : ℝ
  n3 : ℝ

/-- Core positivity regime (`k_on > 0` and all 12 core catalytic/binding rates positive;
optional reverse/rebinding rates `k2, l2, lon, m1, n2 ≥ 0`). -/
structure ErkRates.IsCorePos (R : ErkRates) : Prop where
  hk1 : 0 < R.k1
  hk2 : 0 ≤ R.k2
  hk3 : 0 < R.k3
  hkc : 0 < R.kc
  hkon : 0 < R.kon
  hkoff : 0 < R.koff
  hl1 : 0 < R.l1
  hl2 : 0 ≤ R.l2
  hl3 : 0 < R.l3
  hlc : 0 < R.lc
  hlon : 0 ≤ R.lon
  hloff : 0 < R.loff
  hm1 : 0 ≤ R.m1
  hm2 : 0 < R.m2
  hm3 : 0 < R.m3
  hn1 : 0 < R.n1
  hn2 : 0 ≤ R.n2
  hn3 : 0 < R.n3

/-- Minimally bistable ERK subnetwork (Conradi, Obatake, Shiu, and Tang 2021, eq. (4)):
the 13 core rates are positive and `k2 = l2 = lon = m1 = n2 = 0`. -/
structure ErkRates.IsMinimal (R : ErkRates) : Prop extends R.IsCorePos where
  hk2_zero : R.k2 = 0
  hl2_zero : R.l2 = 0
  hlon_zero : R.lon = 0
  hm1_zero : R.m1 = 0
  hn2_zero : R.n2 = 0

/-- Full 18-rate ERK network (Obatake, Shiu, Tang, and Torres 2019, eq. (10)):
all 18 rates are strictly positive. -/
structure ErkRates.IsFull (R : ErkRates) : Prop where
  hk1 : 0 < R.k1
  hk2 : 0 < R.k2
  hk3 : 0 < R.k3
  hkc : 0 < R.kc
  hkon : 0 < R.kon
  hkoff : 0 < R.koff
  hl1 : 0 < R.l1
  hl2 : 0 < R.l2
  hl3 : 0 < R.l3
  hlc : 0 < R.lc
  hlon : 0 < R.lon
  hloff : 0 < R.loff
  hm1 : 0 < R.m1
  hm2 : 0 < R.m2
  hm3 : 0 < R.m3
  hn1 : 0 < R.n1
  hn2 : 0 < R.n2
  hn3 : 0 < R.n3

/-- Full ERK network with `l_on = 0` and all other 17 rates strictly positive. -/
structure ErkRates.IsFullNoLon (R : ErkRates) : Prop where
  hk1 : 0 < R.k1
  hk2 : 0 < R.k2
  hk3 : 0 < R.k3
  hkc : 0 < R.kc
  hkon : 0 < R.kon
  hkoff : 0 < R.koff
  hl1 : 0 < R.l1
  hl2 : 0 < R.l2
  hl3 : 0 < R.l3
  hlc : 0 < R.lc
  hlon_zero : R.lon = 0
  hloff : 0 < R.loff
  hm1 : 0 < R.m1
  hm2 : 0 < R.m2
  hm3 : 0 < R.m3
  hn1 : 0 < R.n1
  hn2 : 0 < R.n2
  hn3 : 0 < R.n3

/-- Full ERK network with `k_on = 0` and all other 17 rates strictly positive
(Obatake, Shiu, Tang, and Torres 2019, Conjecture 5.10). -/
structure ErkRates.IsFullNoKon (R : ErkRates) : Prop where
  hk1 : 0 < R.k1
  hk2 : 0 < R.k2
  hk3 : 0 < R.k3
  hkc : 0 < R.kc
  hkon_zero : R.kon = 0
  hkoff : 0 < R.koff
  hl1 : 0 < R.l1
  hl2 : 0 < R.l2
  hl3 : 0 < R.l3
  hlc : 0 < R.lc
  hlon : 0 < R.lon
  hloff : 0 < R.loff
  hm1 : 0 < R.m1
  hm2 : 0 < R.m2
  hm3 : 0 < R.m3
  hn1 : 0 < R.n1
  hn2 : 0 < R.n2
  hn3 : 0 < R.n3

/-- Literal 12-species mass-action ODE right-hand side of OSTT (2019) eq. (10), which
specializes directly to COST (2021) eq. (4) when `k2 = l2 = lon = m1 = n2 = 0`.
Species indices `0..11` correspond to `x_1..x_12`. -/
def erkVectorField (R : ErkRates) (x : Fin 12 → ℝ) : Fin 12 → ℝ :=
  ![-R.k1 * x 0 * x 1 + R.k2 * x 10 + R.lc * x 4 + R.n3 * x 5,
    -R.k1 * x 0 * x 1 - R.kon * x 1 * x 8 - R.m2 * x 1 * x 9 + R.k2 * x 10 +
      (R.kc + R.koff) * x 6 + (R.m1 + R.m3) * x 7,
    -R.l1 * x 2 * x 11 - R.lon * x 2 * x 9 - R.n1 * x 2 * x 8 + R.l2 * x 3 +
      (R.lc + R.loff) * x 4 + (R.n2 + R.n3) * x 5,
    R.l1 * x 2 * x 11 - (R.l2 + R.l3) * x 3,
    R.lon * x 2 * x 9 + R.l3 * x 3 - (R.lc + R.loff) * x 4,
    R.n1 * x 2 * x 8 - (R.n2 + R.n3) * x 5,
    R.kon * x 1 * x 8 + R.k3 * x 10 - (R.kc + R.koff) * x 6,
    R.m2 * x 1 * x 9 - (R.m1 + R.m3) * x 7,
    -R.kon * x 1 * x 8 - R.n1 * x 2 * x 8 + R.koff * x 6 + R.n2 * x 5,
    -R.lon * x 2 * x 9 - R.m2 * x 1 * x 9 + R.loff * x 4 + R.m1 * x 7,
    R.k1 * x 0 * x 1 - (R.k2 + R.k3) * x 10,
    -R.l1 * x 2 * x 11 + R.kc * x 6 + R.l2 * x 3 + R.m3 * x 7]

/-- Conserved total substrate `S = x_1 + x_4 + ... + x_12`. -/
def substrateTotal (x : Fin 12 → ℝ) : ℝ :=
  x 0 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8 + x 9 + x 10 + x 11

/-- Conserved total kinase `E = x_2 + x_7 + x_8 + x_11`. -/
def kinaseTotal (x : Fin 12 → ℝ) : ℝ :=
  x 1 + x 6 + x 7 + x 10

/-- Conserved total phosphatase `F = x_3 + x_4 + x_5 + x_6`. -/
def phosphataseTotal (x : Fin 12 → ℝ) : ℝ :=
  x 2 + x 3 + x 4 + x 5

/-- Predicate for a positive steady state in the stoichiometric compatibility class `(S, E, F)`. -/
def IsErkPosSteadyState (R : ErkRates) (S E F : ℝ) (x : Fin 12 → ℝ) : Prop :=
  (∀ i, 0 < x i) ∧
  (∀ i, erkVectorField R x i = 0) ∧
  substrateTotal x = S ∧
  kinaseTotal x = E ∧
  phosphataseTotal x = F

/-- The set of all positive steady states in compatibility class `(S, E, F)`. -/
def erkPosSteadyStates (R : ErkRates) (S E F : ℝ) : Set (Fin 12 → ℝ) :=
  {x | IsErkPosSteadyState R S E F x}

/-- Exact rational rates from OSTT eq. (28) for the minimally bistable ERK subnetwork
attaining 3 distinct positive steady states at `(S, E, F) = (46, 13, 13)`. -/
noncomputable def minimalWitnessRates : ErkRates where
  k1 := 2; k2 := 0; k3 := 11 / 10; kc := 1; kon := 5; koff := 15
  l1 := 2; l2 := 0; l3 := 11 / 10; lc := 1; lon := 0; loff := 10
  m1 := 0; m2 := 20; m3 := 10; n1 := 20; n2 := 0; n3 := 10

/-- Exact `12 × 12` Jacobian matrix `∂f_i / ∂x_j` of the literal ERK mass-action ODE vector
field `erkVectorField R` at state `x`. -/
def erkJacobian (R : ErkRates) (x : Fin 12 → ℝ) : Matrix (Fin 12) (Fin 12) ℝ :=
  fun i j =>
  match i.val with
  | 0 => match j.val with
    | 0 => -R.k1 * x 1 | 1 => -R.k1 * x 0 | 4 => R.lc | 5 => R.n3 | 10 => R.k2 | _ => 0
  | 1 => match j.val with
    | 0 => -R.k1 * x 1 | 1 => -R.k1 * x 0 - R.kon * x 8 - R.m2 * x 9
    | 6 => R.kc + R.koff | 7 => R.m1 + R.m3 | 8 => -R.kon * x 1 | 9 => -R.m2 * x 1
    | 10 => R.k2 | _ => 0
  | 2 => match j.val with
    | 2 => -R.l1 * x 11 - R.lon * x 9 - R.n1 * x 8 | 3 => R.l2 | 4 => R.lc + R.loff
    | 5 => R.n2 + R.n3 | 8 => -R.n1 * x 2 | 9 => -R.lon * x 2 | 11 => -R.l1 * x 2 | _ => 0
  | 3 => match j.val with
    | 2 => R.l1 * x 11 | 3 => -(R.l2 + R.l3) | 11 => R.l1 * x 2 | _ => 0
  | 4 => match j.val with
    | 2 => R.lon * x 9 | 3 => R.l3 | 4 => -(R.lc + R.loff) | 9 => R.lon * x 2 | _ => 0
  | 5 => match j.val with
    | 2 => R.n1 * x 8 | 5 => -(R.n2 + R.n3) | 8 => R.n1 * x 2 | _ => 0
  | 6 => match j.val with
    | 1 => R.kon * x 8 | 6 => -(R.kc + R.koff) | 8 => R.kon * x 1 | 10 => R.k3 | _ => 0
  | 7 => match j.val with
    | 1 => R.m2 * x 9 | 7 => -(R.m1 + R.m3) | 9 => R.m2 * x 1 | _ => 0
  | 8 => match j.val with
    | 1 => -R.kon * x 8 | 2 => -R.n1 * x 8 | 5 => R.n2 | 6 => R.koff
    | 8 => -R.kon * x 1 - R.n1 * x 2 | _ => 0
  | 9 => match j.val with
    | 1 => -R.m2 * x 9 | 2 => -R.lon * x 9 | 4 => R.loff | 7 => R.m1
    | 9 => -R.lon * x 2 - R.m2 * x 1 | _ => 0
  | 10 => match j.val with
    | 0 => R.k1 * x 1 | 1 => R.k1 * x 0 | 10 => -(R.k2 + R.k3) | _ => 0
  | _ => match j.val with
    | 2 => -R.l1 * x 11 | 3 => R.l2 | 6 => R.kc | 7 => R.m3 | 11 => -R.l1 * x 2 | _ => 0

/-- The 9-dimensional complexified stoichiometric subspace `ker W ⊆ ℂ^12`. -/
def InStoichSubspace (v : Fin 12 → ℂ) : Prop :=
  v 0 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8 + v 9 + v 10 + v 11 = 0 ∧
  v 1 + v 6 + v 7 + v 10 = 0 ∧
  v 2 + v 3 + v 4 + v 5 = 0

/-- Exponential stability relative to the stoichiometric compatibility class (OSTT §2.1):
every complex eigenvalue of the Jacobian restricted to the 9D stoichiometric subspace
`ker W` has strictly negative real part. -/
def IsExpStable (R : ErkRates) (x : Fin 12 → ℝ) : Prop :=
  ∀ (μ : ℂ) (v : Fin 12 → ℂ),
    v ≠ 0 → InStoichSubspace v →
    (erkJacobian R x).map Complex.ofReal *ᵥ v = μ • v →
    μ.re < 0

/-- The set of exponentially stable positive steady states in compatibility class `(S, E, F)`. -/
def erkExpStableSteadyStates (R : ErkRates) (S E F : ℝ) : Set (Fin 12 → ℝ) :=
  {x ∈ erkPosSteadyStates R S E F | IsExpStable R x}

end ConradiErk

open ConradiErk

set_option warn.sorry false

/-- **Theorem 1 (Upper Bound, Conjecture 6.2 of Conradi, Obatake, Shiu, and Tang 2021):**
Every stoichiometric compatibility class `(S, E, F)` of the minimally bistable ERK subnetwork
has at most 3 distinct positive steady states. -/
theorem conradi_erk_conj_6_2_upper_bound {R : ErkRates} (h : R.IsMinimal) (S E F : ℝ) :
    let X := erkPosSteadyStates R S E F
    X.Finite ∧ X.ncard ≤ 3 := by sorry

/-- **Theorem 1 (Attainment, Conjecture 6.2 Sharpness):**
The minimally bistable ERK subnetwork with exact rational rates `minimalWitnessRates` and
totals `(S, E, F) = (46, 13, 13)` satisfies `IsMinimal`, admits 3 pairwise distinct positive
steady states, and has exact cardinality `3`. -/
theorem conradi_erk_conj_6_2_attained :
    minimalWitnessRates.IsMinimal ∧
    let X := erkPosSteadyStates minimalWitnessRates 46 13 13
    (∃ x₁ x₂ x₃ : Fin 12 → ℝ, x₁ ∈ X ∧ x₂ ∈ X ∧ x₃ ∈ X ∧
      x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃) ∧
    X.Finite ∧ X.ncard = 3 := by sorry

/-- **Theorem 2 (Full ERK Network Upper Bound `7 -> 5`):**
Every stoichiometric compatibility class `(S, E, F)` of the full 18-rate ERK network has at
most 5 distinct positive steady states. -/
theorem full_erk_at_most_five {R : ErkRates} (h : R.IsFull) (S E F : ℝ) :
    let X := erkPosSteadyStates R S E F
    X.Finite ∧ X.ncard ≤ 5 := by sorry

/-- **Theorem 2 (`k_on = 0` and `l_on = 0` Sharp Three-Steady-State Bound, Conjecture 5.10):**
Every stoichiometric compatibility class of the full ERK network with `k_on = 0` or `l_on = 0`
has at most 3 distinct positive steady states, and there exist 17-positive-rate `k_on = 0`
parameters attaining 3 distinct positive steady states at `(S, E, F) = (46, 13, 13)`. -/
theorem full_erk_no_kon_sharp_three :
    (∀ {R : ErkRates}, R.IsFullNoKon → ∀ S E F : ℝ,
      let X := erkPosSteadyStates R S E F
      X.Finite ∧ X.ncard ≤ 3) ∧
    (∀ {R : ErkRates}, R.IsFullNoLon → ∀ S E F : ℝ,
      let X := erkPosSteadyStates R S E F
      X.Finite ∧ X.ncard ≤ 3) ∧
    (∃ R : ErkRates, R.IsFullNoKon ∧
      let X := erkPosSteadyStates R 46 13 13
      (∃ x₁ x₂ x₃ : Fin 12 → ℝ, x₁ ∈ X ∧ x₂ ∈ X ∧ x₃ ∈ X ∧
        x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃) ∧
      X.Finite ∧ X.ncard = 3) := by sorry

/-- **Theorem 2 (Unconditional Literal-Jacobian Exponential Stability Bound):**
`erkJacobian R x` is the literal Fréchet derivative of `erkVectorField R` at every `x`,
and every stoichiometric compatibility class of the minimally bistable ERK subnetwork and
of the full ERK network with `k_on = 0` or `l_on = 0` has at most 2 exponentially stable
positive steady states. -/
theorem erk_at_most_two_exp_stable :
    (∀ (R : ErkRates) (x : Fin 12 → ℝ),
      HasFDerivAt (erkVectorField R)
        (Matrix.toLin' (erkJacobian R x)).toContinuousLinearMap x) ∧
    (∀ {R : ErkRates}, R.IsMinimal → ∀ S E F : ℝ,
      let X_stab := erkExpStableSteadyStates R S E F
      X_stab.Finite ∧ X_stab.ncard ≤ 2) ∧
    (∀ {R : ErkRates}, R.IsFullNoLon → ∀ S E F : ℝ,
      let X_stab := erkExpStableSteadyStates R S E F
      X_stab.Finite ∧ X_stab.ncard ≤ 2) ∧
    (∀ {R : ErkRates}, R.IsFullNoKon → ∀ S E F : ℝ,
      let X_stab := erkExpStableSteadyStates R S E F
      X_stab.Finite ∧ X_stab.ncard ≤ 2) := by sorry
