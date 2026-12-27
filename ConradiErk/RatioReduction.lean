module

public import ConradiErk.PolyRootCore
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic.FieldSimp

/-!
# RatioReduction: Literal ERK Mass-Action Equations and Exact Enzyme-Ratio Bijection

This module formalizes Sections 2 and 4 of `RESULT.md` directly from the literal 12-species,
18-rate mass-action ERK ODE system of Obatake, Shiu, Tang, and Torres (2019, eqs. (10)-(11))
and its minimally bistable subnetwork of Conradi, Obatake, Shiu, and Tang (2021, eqs. (4)-(5)):

1. Literal 12-species mass-action vector field `erkVectorField` and 3 conservation laws
   `substrateTotal`, `kinaseTotal`, `phosphataseTotal`.
2. Kinase-phosphatase involution `swapRates` / `swapSpecies` proving exact isomorphism
   between the `k_on = 0` and `l_on = 0` full ERK networks.
3. Exact algebraic equivalence between the 12 mass-action steady-state equations and the
   9 effective steady-state equations (`IsEffectiveSteadyState`, OSTT eq. (12)).
4. Explicit ratio polynomials `ratioD`, `ratioA`, `ratioB`, `ratioC` with exact degree,
   leading-coefficient, and positivity properties for both `a6 = 0` (`m = 1`) and `a6 > 0`
   (`m = 2`).
5. Exact bijection `erk_ratio_bijOn` between positive ERK steady states in a compatibility
   class `(S, E, F)` and positive solutions `(s, r, z)` of system (1) (`RatioSystem`).
-/

@[expose] public section


namespace ConradiErk

open Polynomial Matrix

/-! ## 1. Literal 12-Species ERK Network, Conservation Laws, and Regimes -/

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

lemma ErkRates.IsFull.toCorePos {R : ErkRates} (h : R.IsFull) : R.IsCorePos where
  hk1 := h.hk1; hk2 := h.hk2.le; hk3 := h.hk3; hkc := h.hkc; hkon := h.hkon; hkoff := h.hkoff
  hl1 := h.hl1; hl2 := h.hl2.le; hl3 := h.hl3; hlc := h.hlc; hlon := h.hlon.le; hloff := h.hloff
  hm1 := h.hm1.le; hm2 := h.hm2; hm3 := h.hm3; hn1 := h.hn1; hn2 := h.hn2.le; hn3 := h.hn3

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

lemma ErkRates.IsFullNoLon.toCorePos {R : ErkRates} (h : R.IsFullNoLon) : R.IsCorePos where
  hk1 := h.hk1; hk2 := h.hk2.le; hk3 := h.hk3; hkc := h.hkc; hkon := h.hkon; hkoff := h.hkoff
  hl1 := h.hl1; hl2 := h.hl2.le; hl3 := h.hl3; hlc := h.hlc; hlon := h.hlon_zero.symm.le
  hloff := h.hloff; hm1 := h.hm1.le; hm2 := h.hm2; hm3 := h.hm3
  hn1 := h.hn1; hn2 := h.hn2.le; hn3 := h.hn3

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

/-- Exact `12 × 12` Jacobian matrix `∂f_i / ∂x_j` of the literal ERK mass-action ODE vector
field `erkVectorField R` at state `x` (nested row-first `match` for O(1) definitional reduction). -/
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

lemma totals_pos_of_mem_erkPosSteadyStates {R : ErkRates} {S E F : ℝ} {x : Fin 12 → ℝ}
    (hx : x ∈ erkPosSteadyStates R S E F) :
    0 < S ∧ 0 < E ∧ 0 < F := by
  rcases hx with ⟨hpos, -, hS, hE, hF⟩
  have h0 := hpos 0; have h1 := hpos 1; have h2 := hpos 2; have h3 := hpos 3
  have h4 := hpos 4; have h5 := hpos 5; have h6 := hpos 6; have h7 := hpos 7
  have h8 := hpos 8; have h9 := hpos 9; have h10 := hpos 10; have h11 := hpos 11
  rw [← hS, ← hE, ← hF]
  unfold substrateTotal kinaseTotal phosphataseTotal
  exact ⟨by linarith, by linarith, by linarith⟩

/-! ## 2. Kinase-Phosphatase Symmetry Involution -/

/-- Species involution swapping `(x_1, x_2, x_9, x_11, x_7, x_8) <-> (x_12, x_3, x_10, x_4, x_5, x_6)`. -/
def swapSpecies (x : Fin 12 → ℝ) : Fin 12 → ℝ :=
  ![x 11, x 2, x 1, x 10, x 6, x 7, x 4, x 5, x 9, x 8, x 3, x 0]

/-- Rate involution swapping kinase and phosphatase constants (`k_on <-> l_on`, etc.). -/
def swapRates (R : ErkRates) : ErkRates where
  k1 := R.l1; k2 := R.l2; k3 := R.l3; kc := R.lc; kon := R.lon; koff := R.loff
  l1 := R.k1; l2 := R.k2; l3 := R.k3; lc := R.kc; lon := R.kon; loff := R.koff
  m1 := R.n2; m2 := R.n1; m3 := R.n3
  n1 := R.m2; n2 := R.m1; n3 := R.m3

lemma swapSpecies_involutive : Function.Involutive swapSpecies := by
  intro x
  ext i
  fin_cases i <;> rfl

lemma swapRates_involutive : Function.Involutive swapRates := by
  intro R
  cases R
  rfl

lemma swapRates_isFullNoLon_of_isFullNoKon {R : ErkRates} (h : R.IsFullNoKon) :
    (swapRates R).IsFullNoLon where
  hk1 := h.hl1; hk2 := h.hl2; hk3 := h.hl3; hkc := h.hlc; hkon := h.hlon; hkoff := h.hloff
  hl1 := h.hk1; hl2 := h.hk2; hl3 := h.hk3; hlc := h.hkc; hlon_zero := h.hkon_zero; hloff := h.hkoff
  hm1 := h.hn2; hm2 := h.hn1; hm3 := h.hn3; hn1 := h.hm2; hn2 := h.hm1; hn3 := h.hm3

lemma swapRates_isFullNoKon_of_isFullNoLon {R : ErkRates} (h : R.IsFullNoLon) :
    (swapRates R).IsFullNoKon where
  hk1 := h.hl1; hk2 := h.hl2; hk3 := h.hl3; hkc := h.hlc; hkon_zero := h.hlon_zero; hkoff := h.hloff
  hl1 := h.hk1; hl2 := h.hk2; hl3 := h.hk3; hlc := h.hkc; hlon := h.hkon; hloff := h.hkoff
  hm1 := h.hn2; hm2 := h.hn1; hm3 := h.hn3; hn1 := h.hm2; hn2 := h.hm1; hn3 := h.hm3

lemma erkVectorField_swap (R : ErkRates) (x : Fin 12 → ℝ) :
    erkVectorField (swapRates R) (swapSpecies x) = swapSpecies (erkVectorField R x) := by
  ext i
  fin_cases i <;>
    simp [erkVectorField, swapRates, swapSpecies] <;> ring

lemma substrateTotal_swap (x : Fin 12 → ℝ) :
    substrateTotal (swapSpecies x) = substrateTotal x := by
  simp only [substrateTotal, swapSpecies, Matrix.cons_val_zero, Matrix.cons_val]
  ring

lemma kinaseTotal_swap (x : Fin 12 → ℝ) :
    kinaseTotal (swapSpecies x) = phosphataseTotal x := by
  simp only [kinaseTotal, phosphataseTotal, swapSpecies, Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma phosphataseTotal_swap (x : Fin 12 → ℝ) :
    phosphataseTotal (swapSpecies x) = kinaseTotal x := by
  simp only [kinaseTotal, phosphataseTotal, swapSpecies, Matrix.cons_val]
  ring

lemma swapSpecies_pos_iff {x : Fin 12 → ℝ} :
    (∀ i, 0 < swapSpecies x i) ↔ (∀ i, 0 < x i) := by
  have hfwd : ∀ y : Fin 12 → ℝ, (∀ i, 0 < y i) → ∀ i, 0 < swapSpecies y i := by
    intro y hy i
    fin_cases i
    · exact hy 11
    · exact hy 2
    · exact hy 1
    · exact hy 10
    · exact hy 6
    · exact hy 7
    · exact hy 4
    · exact hy 5
    · exact hy 9
    · exact hy 8
    · exact hy 3
    · exact hy 0
  exact ⟨fun h i => by simpa [swapSpecies_involutive x] using hfwd _ h i, hfwd x⟩

lemma erkPosSteadyStates_swap_bijOn (R : ErkRates) (S E F : ℝ) :
    Set.BijOn swapSpecies (erkPosSteadyStates R S E F)
      (erkPosSteadyStates (swapRates R) S F E) := by
  refine ⟨?_, swapSpecies_involutive.injective.injOn, ?_⟩
  · intro x ⟨hpos, hf, hS, hE, hF⟩
    refine ⟨swapSpecies_pos_iff.mpr hpos, ?_, ?_, ?_, ?_⟩
    · intro i
      rw [erkVectorField_swap]
      fin_cases i <;> simp [swapSpecies, hf]
    · rw [substrateTotal_swap, hS]
    · rw [kinaseTotal_swap, hF]
    · rw [phosphataseTotal_swap, hE]
  · intro y ⟨hpos, hf, hS, hF, hE⟩
    refine ⟨swapSpecies y, ?_, swapSpecies_involutive y⟩
    refine ⟨swapSpecies_pos_iff.mpr hpos, ?_, ?_, ?_, ?_⟩
    · intro i
      have h' : erkVectorField (swapRates (swapRates R)) (swapSpecies y) i = 0 := by
        rw [erkVectorField_swap]
        fin_cases i <;> simp [swapSpecies, hf]
      rwa [swapRates_involutive] at h'
    · rw [substrateTotal_swap, hS]
    · rw [kinaseTotal_swap, hE]
    · rw [phosphataseTotal_swap, hF]

/-! ## 3. Effective Steady-State Equations (OSTT eq. (12) / RESULT.md Section 2) -/

/-- The 13 effective parameters `(a_1, ..., a_13)` of OSTT Proposition 3.1, eq. (14). -/
structure EffParams where
  a1 : ℝ
  a2 : ℝ
  a3 : ℝ
  a4 : ℝ
  a5 : ℝ
  a6 : ℝ
  a7 : ℝ
  a8 : ℝ
  a9 : ℝ
  a10 : ℝ
  a11 : ℝ
  a12 : ℝ
  a13 : ℝ
  ha1 : 0 < a1
  ha2 : 0 < a2
  ha3 : 0 < a3
  ha4 : 0 < a4
  ha5 : 0 < a5
  ha6 : 0 ≤ a6
  ha7 : 0 < a7
  ha8 : 0 < a8
  ha9 : 0 < a9
  ha10 : 0 < a10
  ha11 : 0 < a11
  ha12 : 0 < a12
  ha13 : 0 < a13

/-- Map from physical ERK rates (with `R.IsCorePos`) to effective parameters (OSTT eq. (14)). -/
noncomputable def ErkRates.toEffParams (R : ErkRates) (h : R.IsCorePos) : EffParams where
  a1 := R.lc / R.kc
  a2 := R.m3 / R.lc
  a3 := R.l3 / R.lc
  a4 := R.n3 / R.kc
  a5 := R.k3 / R.kc
  a6 := R.lon / R.m3
  a7 := R.loff / R.m3
  a8 := R.kon / R.n3
  a9 := R.koff / R.n3
  a10 := R.k1 / (R.k2 + R.k3)
  a11 := R.m2 / (R.m1 + R.m3)
  a12 := R.l1 / (R.l2 + R.l3)
  a13 := R.n1 / (R.n2 + R.n3)
  ha1 := div_pos h.hlc h.hkc
  ha2 := div_pos h.hm3 h.hlc
  ha3 := div_pos h.hl3 h.hlc
  ha4 := div_pos h.hn3 h.hkc
  ha5 := div_pos h.hk3 h.hkc
  ha6 := div_nonneg h.hlon h.hm3.le
  ha7 := div_pos h.hloff h.hm3
  ha8 := div_pos h.hkon h.hn3
  ha9 := div_pos h.hkoff h.hn3
  ha10 := div_pos h.hk1 (by linarith [h.hk2, h.hk3])
  ha11 := div_pos h.hm2 (by linarith [h.hm1, h.hm3])
  ha12 := div_pos h.hl1 (by linarith [h.hl2, h.hl3])
  ha13 := div_pos h.hn1 (by linarith [h.hn2, h.hn3])

/-- The 9 effective steady-state equations of OSTT Proposition 3.1, eq. (12) / `RESULT.md` §2. -/
def IsEffectiveSteadyState (a : EffParams) (x : Fin 12 → ℝ) : Prop :=
  x 3 = a.a12 * x 2 * x 11 ∧
  a.a3 * x 3 = x 4 + a.a2 * x 7 ∧
  x 5 = a.a13 * x 2 * x 8 ∧
  a.a5 * x 10 = x 6 + a.a4 * x 5 ∧
  x 7 = a.a11 * x 1 * x 9 ∧
  a.a9 * x 6 = a.a8 * x 1 * x 8 + x 5 ∧
  a.a7 * x 4 = a.a6 * x 2 * x 9 + x 7 ∧
  x 10 = a.a10 * x 0 * x 1 ∧
  x 6 = a.a1 * x 4

/-- Exact equivalence between the 12 literal mass-action ODE steady-state equations and the
9 effective steady-state equations (OSTT Proposition 3.1, proved unconditionally). -/
theorem erkVectorField_zero_iff_effective {R : ErkRates} (h : R.IsCorePos) (x : Fin 12 → ℝ) :
    (∀ i, erkVectorField R x i = 0) ↔ IsEffectiveSteadyState (R.toEffParams h) x := by
  have hkc : R.kc ≠ 0 := h.hkc.ne'
  have hlc : R.lc ≠ 0 := h.hlc.ne'
  have hm3 : R.m3 ≠ 0 := h.hm3.ne'
  have hn3 : R.n3 ≠ 0 := h.hn3.ne'
  have hk23 : R.k2 + R.k3 ≠ 0 := by linarith [h.hk2, h.hk3]
  have hm13 : R.m1 + R.m3 ≠ 0 := by linarith [h.hm1, h.hm3]
  have hl23 : R.l2 + R.l3 ≠ 0 := by linarith [h.hl2, h.hl3]
  have hn23 : R.n2 + R.n3 ≠ 0 := by linarith [h.hn2, h.hn3]
  constructor
  · intro hf
    have f3 : R.l1 * x 2 * x 11 - (R.l2 + R.l3) * x 3 = 0 := hf 3
    have f4 : R.lon * x 2 * x 9 + R.l3 * x 3 - (R.lc + R.loff) * x 4 = 0 := hf 4
    have f5 : R.n1 * x 2 * x 8 - (R.n2 + R.n3) * x 5 = 0 := hf 5
    have f6 : R.kon * x 1 * x 8 + R.k3 * x 10 - (R.kc + R.koff) * x 6 = 0 := hf 6
    have f7 : R.m2 * x 1 * x 9 - (R.m1 + R.m3) * x 7 = 0 := hf 7
    have f8 : -R.kon * x 1 * x 8 - R.n1 * x 2 * x 8 + R.koff * x 6 + R.n2 * x 5 = 0 := hf 8
    have f9 : -R.lon * x 2 * x 9 - R.m2 * x 1 * x 9 + R.loff * x 4 + R.m1 * x 7 = 0 := hf 9
    have f10 : R.k1 * x 0 * x 1 - (R.k2 + R.k3) * x 10 = 0 := hf 10
    have f11 : -R.l1 * x 2 * x 11 + R.kc * x 6 + R.l2 * x 3 + R.m3 * x 7 = 0 := hf 11
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      dsimp only [ErkRates.toEffParams] <;> field_simp <;> linarith
  · rintro ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩
    dsimp only [ErkRates.toEffParams] at e1 e2 e3 e4 e5 e6 e7 e8 e9
    have g1 : (R.l2 + R.l3) * x 3 = R.l1 * x 2 * x 11 := by
      have := congr_arg (· * (R.l2 + R.l3)) e1; field_simp at this; linarith
    have g2 : R.l3 * x 3 = R.lc * x 4 + R.m3 * x 7 := by
      have := congr_arg (· * R.lc) e2; field_simp at this; linarith
    have g3 : (R.n2 + R.n3) * x 5 = R.n1 * x 2 * x 8 := by
      have := congr_arg (· * (R.n2 + R.n3)) e3; field_simp at this; linarith
    have g4 : R.k3 * x 10 = R.kc * x 6 + R.n3 * x 5 := by
      have := congr_arg (· * R.kc) e4; field_simp at this; linarith
    have g5 : (R.m1 + R.m3) * x 7 = R.m2 * x 1 * x 9 := by
      have := congr_arg (· * (R.m1 + R.m3)) e5; field_simp at this; linarith
    have g6 : R.koff * x 6 = R.kon * x 1 * x 8 + R.n3 * x 5 := by
      have := congr_arg (· * R.n3) e6; field_simp at this; linarith
    have g7 : R.loff * x 4 = R.lon * x 2 * x 9 + R.m3 * x 7 := by
      have := congr_arg (· * R.m3) e7; field_simp at this; linarith
    have g8 : (R.k2 + R.k3) * x 10 = R.k1 * x 0 * x 1 := by
      have := congr_arg (· * (R.k2 + R.k3)) e8; field_simp at this; linarith
    have g9 : R.kc * x 6 = R.lc * x 4 := by
      have := congr_arg (· * R.kc) e9; field_simp at this; linarith
    intro i
    fin_cases i <;> simp [erkVectorField] <;> linarith

/-- Two `IsCorePos` rate vectors with identical effective parameters have the exact same
positive steady-state set in every stoichiometric compatibility class. -/
lemma erkPosSteadyStates_eq_of_toEffParams_eq {R₁ R₂ : ErkRates}
    (h₁ : R₁.IsCorePos) (h₂ : R₂.IsCorePos)
    (heq : R₁.toEffParams h₁ = R₂.toEffParams h₂) (S E F : ℝ) :
    erkPosSteadyStates R₁ S E F = erkPosSteadyStates R₂ S E F := by
  ext x
  simp only [erkPosSteadyStates, Set.mem_ofPred_eq, IsErkPosSteadyState,
    erkVectorField_zero_iff_effective h₁, erkVectorField_zero_iff_effective h₂, heq]

/-! ## 4. Explicit Ratio Polynomials and Positivity / Degree Lemmas -/

/-- Helper for linear polynomial `C c0 + C c1 * X` with `c0, c1 > 0`. -/
lemma poly_linear_props {c0 c1 : ℝ} (h0 : 0 < c0) (h1 : 0 < c1) :
    let p : Polynomial ℝ := C c0 + C c1 * X
    p.natDegree = 1 ∧ p.leadingCoeff = c1 ∧ (∀ r ≥ 0, 0 < p.eval r) := by
  intro p
  have hdeg : p.natDegree = 1 := by
    have hlt : (C c0).natDegree < (C c1 * X).natDegree := by
      rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul_X _ h1.ne']
      exact Nat.zero_lt_one
    rw [show p = C c0 + C c1 * X from rfl, Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt,
      Polynomial.natDegree_C_mul_X _ h1.ne']
  have hlead : p.leadingCoeff = c1 := by
    rw [Polynomial.leadingCoeff, hdeg]
    simp [p, Polynomial.coeff_C]
  refine ⟨hdeg, hlead, fun r hr => ?_⟩
  simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  nlinarith

/-- Helper for quadratic polynomial `C c0 + C c1 * X + C c2 * X ^ 2` with `c0, c1, c2 > 0`. -/
lemma poly_quad_props {c0 c1 c2 : ℝ} (h0 : 0 < c0) (h1 : 0 < c1) (h2 : 0 < c2) :
    let p : Polynomial ℝ := C c0 + C c1 * X + C c2 * X ^ 2
    p.natDegree = 2 ∧ p.leadingCoeff = c2 ∧ (∀ r ≥ 0, 0 < p.eval r) := by
  intro p
  have hdeg2 : (C c2 * X ^ 2).natDegree = 2 := by
    rw [Polynomial.natDegree_C_mul_X_pow 2 c2 h2.ne']
  have hlt : (C c0 + C c1 * X).natDegree < (C c2 * X ^ 2).natDegree := by
    rw [hdeg2, (poly_linear_props h0 h1).1]
    omega
  have hdeg : p.natDegree = 2 := by
    rw [show p = (C c0 + C c1 * X) + C c2 * X ^ 2 from rfl,
      Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt, hdeg2]
  have hlead : p.leadingCoeff = c2 := by
    rw [Polynomial.leadingCoeff, hdeg]
    simp [p]
  refine ⟨hdeg, hlead, fun r hr => ?_⟩
  simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow]
  nlinarith [sq_nonneg r]

/-- Helper for cubic polynomial `C c0 + C c1 * X + C c2 * X ^ 2 + C c3 * X ^ 3`
with `c0, c1, c2, c3 > 0`. -/
lemma poly_cubic_props {c0 c1 c2 c3 : ℝ} (h0 : 0 < c0) (h1 : 0 < c1) (h2 : 0 < c2) (h3 : 0 < c3) :
    let p : Polynomial ℝ := C c0 + C c1 * X + C c2 * X ^ 2 + C c3 * X ^ 3
    p.natDegree = 3 ∧ p.leadingCoeff = c3 ∧ (∀ r ≥ 0, 0 < p.eval r) := by
  intro p
  have hdeg3 : (C c3 * X ^ 3).natDegree = 3 := by
    rw [Polynomial.natDegree_C_mul_X_pow 3 c3 h3.ne']
  have hlt : (C c0 + C c1 * X + C c2 * X ^ 2).natDegree < (C c3 * X ^ 3).natDegree := by
    rw [hdeg3, (poly_quad_props h0 h1 h2).1]
    omega
  have hdeg : p.natDegree = 3 := by
    rw [show p = (C c0 + C c1 * X + C c2 * X ^ 2) + C c3 * X ^ 3 from rfl,
      Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt, hdeg3]
  have hlead : p.leadingCoeff = c3 := by
    rw [Polynomial.leadingCoeff, hdeg]
    simp [p]
  refine ⟨hdeg, hlead, fun r hr => ?_⟩
  simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow]
  have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
  have hr3 : 0 ≤ r ^ 3 := pow_nonneg hr 3
  nlinarith

/-- Auxiliary polynomials `D_0, N, V` from `RESULT.md` §2. -/
noncomputable def ratioD0 (a : EffParams) : Polynomial ℝ :=
  C (a.a13 + a.a4 * a.a9 * a.a13) + C a.a8 * X

noncomputable def ratioN (a : EffParams) : Polynomial ℝ :=
  C (a.a5 * a.a10 * a.a13) + C (a.a5 * a.a10 * a.a8) * X

def ratioV (a : EffParams) : ℝ :=
  a.a5 * a.a9 * a.a10

/-- Regime-dependent auxiliary polynomials `(U, T, W)` from `RESULT.md` §2. -/
noncomputable def ratioU (a : EffParams) : Polynomial ℝ :=
  if a.a6 = 0 then 1 else C a.a6 + C a.a11 * X

noncomputable def ratioT (a : EffParams) : Polynomial ℝ :=
  if a.a6 = 0 then C a.a7 else C (a.a7 * a.a11) * X

noncomputable def ratioW (a : EffParams) : Polynomial ℝ :=
  if a.a6 = 0 then C (a.a7 / a.a11) else C a.a7 * X

/-- Exact ratio polynomials `D, A, B, C` of `RESULT.md` §2. -/
noncomputable def ratioD (a : EffParams) : Polynomial ℝ :=
  ratioD0 a * ratioU a

noncomputable def ratioA (a : EffParams) : Polynomial ℝ :=
  (ratioN a + C a.a10 * ratioD0 a) * ratioU a + C (1 / a.a1) * (ratioN a * ratioT a)

noncomputable def ratioB (a : EffParams) : Polynomial ℝ :=
  C (a.a13 * ratioV a) * ratioU a +
    C (1 / (a.a1 * a.a3)) * (ratioN a * (C (1 + a.a3) * ratioU a + C a.a2 * ratioT a))

noncomputable def ratioC (a : EffParams) : Polynomial ℝ :=
  ratioD0 a * ratioU a + X * (C (ratioV a) * ratioU a) +
    C (1 / a.a1) * (ratioN a * ratioW a) +
    C (1 / (a.a1 * a.a3 * a.a12)) * (X * (ratioN a * (ratioU a + C a.a2 * ratioT a)))

lemma ratioD0_pos (a : EffParams) {r : ℝ} (hr : 0 ≤ r) : 0 < (ratioD0 a).eval r := by
  have h0 : 0 < a.a13 + a.a4 * a.a9 * a.a13 := by
    have := a.ha13; have := a.ha4; have := a.ha9; positivity
  exact (poly_linear_props h0 a.ha8).2.2 r hr

lemma ratioN_pos (a : EffParams) {r : ℝ} (hr : 0 ≤ r) : 0 < (ratioN a).eval r := by
  have h0 : 0 < a.a5 * a.a10 * a.a13 := by have := a.ha5; have := a.ha10; have := a.ha13; positivity
  have h1 : 0 < a.a5 * a.a10 * a.a8 := by have := a.ha5; have := a.ha10; have := a.ha8; positivity
  exact (poly_linear_props h0 h1).2.2 r hr

lemma ratioV_pos (a : EffParams) : 0 < ratioV a := by
  unfold ratioV; have := a.ha5; have := a.ha9; have := a.ha10; positivity

/-- Exact degree, leading coefficient, and positivity properties of `D, A, B, C` when `a6 = 0`
(`m = 1`: `deg D = deg A = deg B = 1`, `deg C = 2`). -/
lemma ratioPolys_props_m1 (a : EffParams) (ha6 : a.a6 = 0) :
    (∀ r ≥ 0, 0 < (ratioD a).eval r) ∧
    (∀ r ≥ 0, 0 < (ratioA a).eval r) ∧
    (∀ r ≥ 0, 0 < (ratioB a).eval r) ∧
    (∀ r ≥ 0, 0 < (ratioC a).eval r) ∧
    (ratioA a).natDegree ≤ 1 ∧
    (ratioB a).natDegree = 1 ∧
    (ratioC a).natDegree = 2 ∧
    0 < (ratioB a).leadingCoeff ∧
    0 < (ratioC a).leadingCoeff := by
  have hD_eq : ratioD a = C (a.a13 + a.a4 * a.a9 * a.a13) + C a.a8 * X := by
    simp [ratioD, ratioD0, ratioU, ha6]
  have hA_eq : ratioA a =
      C (a.a5 * a.a10 * a.a13 + a.a10 * (a.a13 + a.a4 * a.a9 * a.a13) +
          a.a5 * a.a10 * a.a13 * a.a7 / a.a1) +
      C (a.a5 * a.a10 * a.a8 + a.a10 * a.a8 + a.a5 * a.a10 * a.a8 * a.a7 / a.a1) * X := by
    simp only [ratioA, ratioN, ratioD0, ratioU, ratioT, ha6, ↓reduceIte, mul_one,
      div_eq_mul_inv, one_mul, map_add, map_mul]
    ring
  have hB_eq : ratioB a =
      C (a.a13 * ratioV a + a.a5 * a.a10 * a.a13 * (1 + a.a3 + a.a2 * a.a7) / (a.a1 * a.a3)) +
      C (a.a5 * a.a10 * a.a8 * (1 + a.a3 + a.a2 * a.a7) / (a.a1 * a.a3)) * X := by
    simp only [ratioB, ratioN, ratioU, ratioT, ha6, ↓reduceIte, mul_one,
      div_eq_mul_inv, one_mul, map_add, map_mul, map_one]
    ring
  have hC_eq : ratioC a =
      C (a.a13 + a.a4 * a.a9 * a.a13 + a.a5 * a.a10 * a.a13 * (a.a7 / a.a11) / a.a1) +
      C (a.a8 + ratioV a + a.a5 * a.a10 * a.a8 * (a.a7 / a.a11) / a.a1 +
          a.a5 * a.a10 * a.a13 * (1 + a.a2 * a.a7) / (a.a1 * a.a3 * a.a12)) * X +
      C (a.a5 * a.a10 * a.a8 * (1 + a.a2 * a.a7) / (a.a1 * a.a3 * a.a12)) * X ^ 2 := by
    simp only [ratioC, ratioD0, ratioN, ratioU, ratioT, ratioW, ha6, ↓reduceIte, mul_one,
      div_eq_mul_inv, one_mul, map_add, map_mul, map_one]
    ring
  have h1 := a.ha1; have h2 := a.ha2; have h3 := a.ha3; have h4 := a.ha4; have h5 := a.ha5
  have h7 := a.ha7; have h8 := a.ha8; have h9 := a.ha9; have h10 := a.ha10
  have h11 := a.ha11; have h12 := a.ha12; have h13 := a.ha13; have hV := ratioV_pos a
  have pD := poly_linear_props (c0 := a.a13 + a.a4 * a.a9 * a.a13) (c1 := a.a8) (by positivity) h8
  have pA := poly_linear_props
    (c0 := a.a5 * a.a10 * a.a13 + a.a10 * (a.a13 + a.a4 * a.a9 * a.a13) +
      a.a5 * a.a10 * a.a13 * a.a7 / a.a1)
    (c1 := a.a5 * a.a10 * a.a8 + a.a10 * a.a8 + a.a5 * a.a10 * a.a8 * a.a7 / a.a1)
    (by positivity) (by positivity)
  have pB := poly_linear_props
    (c0 := a.a13 * ratioV a + a.a5 * a.a10 * a.a13 * (1 + a.a3 + a.a2 * a.a7) / (a.a1 * a.a3))
    (c1 := a.a5 * a.a10 * a.a8 * (1 + a.a3 + a.a2 * a.a7) / (a.a1 * a.a3))
    (by positivity) (by positivity)
  have pC := poly_quad_props
    (c0 := a.a13 + a.a4 * a.a9 * a.a13 + a.a5 * a.a10 * a.a13 * (a.a7 / a.a11) / a.a1)
    (c1 := a.a8 + ratioV a + a.a5 * a.a10 * a.a8 * (a.a7 / a.a11) / a.a1 +
      a.a5 * a.a10 * a.a13 * (1 + a.a2 * a.a7) / (a.a1 * a.a3 * a.a12))
    (c2 := a.a5 * a.a10 * a.a8 * (1 + a.a2 * a.a7) / (a.a1 * a.a3 * a.a12))
    (by positivity) (by positivity) (by positivity)
  rw [hD_eq, hA_eq, hB_eq, hC_eq]
  refine ⟨pD.2.2, pA.2.2, pB.2.2, pC.2.2, pA.1.le, pB.1, pC.1, ?_, ?_⟩
  · rw [pB.2.1]; positivity
  · rw [pC.2.1]; positivity

/-- Exact degree, leading coefficient, and positivity properties of `D, A, B, C` when `a6 > 0`
(`m = 2`: `deg D = deg A = deg B = 2`, `deg C = 3`). -/
lemma ratioPolys_props_m2 (a : EffParams) (ha6 : 0 < a.a6) :
    (∀ r ≥ 0, 0 < (ratioD a).eval r) ∧
    (∀ r ≥ 0, 0 < (ratioA a).eval r) ∧
    (∀ r ≥ 0, 0 < (ratioB a).eval r) ∧
    (∀ r ≥ 0, 0 < (ratioC a).eval r) ∧
    (ratioA a).natDegree ≤ 2 ∧
    (ratioB a).natDegree = 2 ∧
    (ratioC a).natDegree = 3 ∧
    0 < (ratioB a).leadingCoeff ∧
    0 < (ratioC a).leadingCoeff := by
  have ha6_ne : a.a6 ≠ 0 := ha6.ne'
  set d0 := a.a13 + a.a4 * a.a9 * a.a13
  set n0 := a.a5 * a.a10 * a.a13
  set n1 := a.a5 * a.a10 * a.a8
  have h1 := a.ha1; have h2 := a.ha2; have h3 := a.ha3; have h4 := a.ha4; have h5 := a.ha5
  have h7 := a.ha7; have h8 := a.ha8; have h9 := a.ha9; have h10 := a.ha10
  have h11 := a.ha11; have h12 := a.ha12; have h13 := a.ha13; have hV := ratioV_pos a
  have hd0 : 0 < d0 := by positivity
  have hn0 : 0 < n0 := by positivity
  have hn1 : 0 < n1 := by positivity
  have hD_eq : ratioD a =
      C (d0 * a.a6) + C (d0 * a.a11 + a.a8 * a.a6) * X + C (a.a8 * a.a11) * X ^ 2 := by
    simp only [ratioD, ratioD0, ratioU, ha6_ne, ↓reduceIte, d0, map_add, map_mul]
    ring
  have hA_eq : ratioA a =
      C ((n0 + a.a10 * d0) * a.a6) +
      C ((n0 + a.a10 * d0) * a.a11 + (n1 + a.a10 * a.a8) * a.a6 +
          n0 * a.a7 * a.a11 / a.a1) * X +
      C ((n1 + a.a10 * a.a8) * a.a11 + n1 * a.a7 * a.a11 / a.a1) * X ^ 2 := by
    simp only [ratioA, ratioN, ratioD0, ratioU, ratioT, ha6_ne, ↓reduceIte, d0, n0, n1,
      div_eq_mul_inv, one_mul, map_add, map_mul]
    ring
  have hB_eq : ratioB a =
      C (a.a13 * ratioV a * a.a6 + n0 * (1 + a.a3) * a.a6 / (a.a1 * a.a3)) +
      C (a.a13 * ratioV a * a.a11 + n0 * ((1 + a.a3) * a.a11 + a.a2 * a.a7 * a.a11) / (a.a1 * a.a3) +
          n1 * (1 + a.a3) * a.a6 / (a.a1 * a.a3)) * X +
      C (n1 * ((1 + a.a3) * a.a11 + a.a2 * a.a7 * a.a11) / (a.a1 * a.a3)) * X ^ 2 := by
    simp only [ratioB, ratioN, ratioU, ratioT, ha6_ne, ↓reduceIte, n0, n1,
      div_eq_mul_inv, one_mul, map_add, map_mul, map_one]
    ring
  have hC_eq : ratioC a =
      C (d0 * a.a6) +
      C (d0 * a.a11 + a.a8 * a.a6 + ratioV a * a.a6 + n0 * a.a7 / a.a1 +
          n0 * a.a6 / (a.a1 * a.a3 * a.a12)) * X +
      C (a.a8 * a.a11 + ratioV a * a.a11 + n1 * a.a7 / a.a1 +
          (n0 * (a.a11 + a.a2 * a.a7 * a.a11) + n1 * a.a6) / (a.a1 * a.a3 * a.a12)) * X ^ 2 +
      C (n1 * (a.a11 + a.a2 * a.a7 * a.a11) / (a.a1 * a.a3 * a.a12)) * X ^ 3 := by
    simp only [ratioC, ratioD0, ratioN, ratioU, ratioT, ratioW, ha6_ne, ↓reduceIte, d0, n0, n1,
      div_eq_mul_inv, one_mul, map_add, map_mul]
    ring
  have pD := poly_quad_props (c0 := d0 * a.a6) (c1 := d0 * a.a11 + a.a8 * a.a6)
    (c2 := a.a8 * a.a11) (by positivity) (by positivity) (by positivity)
  have pA := poly_quad_props
    (c0 := (n0 + a.a10 * d0) * a.a6)
    (c1 := (n0 + a.a10 * d0) * a.a11 + (n1 + a.a10 * a.a8) * a.a6 + n0 * a.a7 * a.a11 / a.a1)
    (c2 := (n1 + a.a10 * a.a8) * a.a11 + n1 * a.a7 * a.a11 / a.a1)
    (by positivity) (by positivity) (by positivity)
  have pB := poly_quad_props
    (c0 := a.a13 * ratioV a * a.a6 + n0 * (1 + a.a3) * a.a6 / (a.a1 * a.a3))
    (c1 := a.a13 * ratioV a * a.a11 + n0 * ((1 + a.a3) * a.a11 + a.a2 * a.a7 * a.a11) / (a.a1 * a.a3) +
      n1 * (1 + a.a3) * a.a6 / (a.a1 * a.a3))
    (c2 := n1 * ((1 + a.a3) * a.a11 + a.a2 * a.a7 * a.a11) / (a.a1 * a.a3))
    (by positivity) (by positivity) (by positivity)
  have pC := poly_cubic_props
    (c0 := d0 * a.a6)
    (c1 := d0 * a.a11 + a.a8 * a.a6 + ratioV a * a.a6 + n0 * a.a7 / a.a1 +
      n0 * a.a6 / (a.a1 * a.a3 * a.a12))
    (c2 := a.a8 * a.a11 + ratioV a * a.a11 + n1 * a.a7 / a.a1 +
      (n0 * (a.a11 + a.a2 * a.a7 * a.a11) + n1 * a.a6) / (a.a1 * a.a3 * a.a12))
    (c3 := n1 * (a.a11 + a.a2 * a.a7 * a.a11) / (a.a1 * a.a3 * a.a12))
    (by positivity) (by positivity) (by positivity) (by positivity)
  rw [hD_eq, hA_eq, hB_eq, hC_eq]
  refine ⟨pD.2.2, pA.2.2, pB.2.2, pC.2.2, pA.1.le, pB.1, pC.1, ?_, ?_⟩
  · rw [pB.2.1]; positivity
  · rw [pC.2.1]; positivity

lemma ratioU_pos (a : EffParams) {r : ℝ} (hr : 0 < r) : 0 < (ratioU a).eval r := by
  by_cases ha6 : a.a6 = 0
  · simp [ratioU, ha6]
  · have h6 : 0 < a.a6 := lt_of_le_of_ne a.ha6 (Ne.symm ha6)
    have h11 := a.ha11
    simp only [ratioU, ha6, ↓reduceIte, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    nlinarith

lemma ratioT_pos (a : EffParams) {r : ℝ} (hr : 0 < r) : 0 < (ratioT a).eval r := by
  by_cases ha6 : a.a6 = 0
  · simp [ratioT, ha6, a.ha7]
  · have h7 := a.ha7; have h11 := a.ha11
    simp only [ratioT, ha6, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    positivity

lemma ratioW_pos (a : EffParams) {r : ℝ} (hr : 0 < r) : 0 < (ratioW a).eval r := by
  by_cases ha6 : a.a6 = 0
  · simp [ratioW, ha6, div_pos a.ha7 a.ha11]
  · have h7 := a.ha7
    simp only [ratioW, ha6, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    positivity

lemma ratioU_T_W_identities (a : EffParams) (r : ℝ) :
    a.a7 * r * (ratioU a).eval r = a.a6 * (ratioW a).eval r + r * (ratioT a).eval r ∧
    r * (ratioT a).eval r = a.a11 * r * (ratioW a).eval r := by
  by_cases ha6 : a.a6 = 0
  · have h11 : a.a11 ≠ 0 := a.ha11.ne'
    simp only [ratioU, ratioT, ratioW, ha6, ↓reduceIte, Polynomial.eval_one, Polynomial.eval_C]
    constructor
    · ring
    · field_simp
  · simp only [ratioU, ratioT, ratioW, ha6, ↓reduceIte, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    constructor <;> ring

/-! ## 5. System (1) and Exact Bijection from ERK Steady States -/

/-- General polynomial-ratio system (1) from `RESULT.md` §2-§3 for positive `(s, r, z)`. -/
def RatioSystem (D A B C : Polynomial ℝ) (S E F : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧
    E = p.2.1 * p.2.2 * (1 + p.1 * A.eval p.2.1 / D.eval p.2.1) ∧
    F = p.2.2 * (1 + p.2.1 * p.1 * B.eval p.2.1 / D.eval p.2.1) ∧
    S - E - F = p.1 * C.eval p.2.1 / D.eval p.2.1 - (p.2.1 + 1) * p.2.2}

/-- Unique positive reconstruction of all 12 ERK species from `(s, r, z)` (with
`x_1 = s`, `x_2 = r * z`, `x_3 = z`) via the explicit formulas of `RESULT.md` §2. -/
noncomputable def reconstructSpecies (a : EffParams) (s r z : ℝ) : Fin 12 → ℝ :=
  let d0 := (ratioD0 a).eval r
  let n := (ratioN a).eval r
  let v := ratioV a
  let u := (ratioU a).eval r
  let t := (ratioT a).eval r
  let w := (ratioW a).eval r
  let x7 := s * (r * z) * n / d0
  let x5 := x7 / a.a1
  let x8 := x5 * t / u
  let x4 := (x5 + a.a2 * x8) / a.a3
  ![s, r * z, z,
    x4,
    x5,
    s * (r * z) * a.a13 * v / d0,
    x7,
    x8,
    s * r * v / d0,
    s * n * w / (a.a1 * d0 * u),
    a.a10 * s * (r * z),
    x4 / (a.a12 * z)]

lemma reconstructSpecies_pos (a : EffParams) {s r z : ℝ}
    (hs : 0 < s) (hr : 0 < r) (hz : 0 < z) :
    ∀ i, 0 < reconstructSpecies a s r z i := by
  have hd0 : 0 < (ratioD0 a).eval r := ratioD0_pos a hr.le
  have hn : 0 < (ratioN a).eval r := ratioN_pos a hr.le
  have hv : 0 < ratioV a := ratioV_pos a
  have hu : 0 < (ratioU a).eval r := ratioU_pos a hr
  have ht : 0 < (ratioT a).eval r := ratioT_pos a hr
  have hw : 0 < (ratioW a).eval r := ratioW_pos a hr
  have h1 := a.ha1; have h2 := a.ha2; have h3 := a.ha3; have h10 := a.ha10
  have h12 := a.ha12; have h13 := a.ha13
  intro i
  fin_cases i <;>
    (show 0 < _; dsimp [reconstructSpecies]; positivity)

lemma reconstructSpecies_effective (a : EffParams) {s r z : ℝ}
    (hr : 0 < r) (hz : 0 < z) :
    IsEffectiveSteadyState a (reconstructSpecies a s r z) := by
  have hd0 : (ratioD0 a).eval r ≠ 0 := (ratioD0_pos a hr.le).ne'
  have hu : (ratioU a).eval r ≠ 0 := (ratioU_pos a hr).ne'
  have h1 : a.a1 ≠ 0 := a.ha1.ne'
  have h3 : a.a3 ≠ 0 := a.ha3.ne'
  have h12 : a.a12 ≠ 0 := a.ha12.ne'
  have hz_ne : z ≠ 0 := hz.ne'
  have hr_ne : r ≠ 0 := hr.ne'
  have ⟨hUTW1, hUTW2⟩ := ratioU_T_W_identities a r
  have hD0_ev : (ratioD0 a).eval r = a.a13 + a.a4 * a.a9 * a.a13 + a.a8 * r := by
    simp [ratioD0]
  have hN_ev : (ratioN a).eval r = a.a5 * a.a10 * a.a13 + a.a5 * a.a10 * a.a8 * r := by
    simp [ratioN]
  have hV_ev : ratioV a = a.a5 * a.a9 * a.a10 := rfl
  have hd0' : a.a13 + a.a4 * a.a9 * a.a13 + a.a8 * r ≠ 0 := by rwa [← hD0_ev]
  have hT : (ratioT a).eval r = a.a11 * (ratioW a).eval r :=
    mul_left_cancel₀ hr_ne (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [reconstructSpecies, Matrix.cons_val]; field_simp
  · dsimp only [reconstructSpecies, Matrix.cons_val]; field_simp
  · dsimp only [reconstructSpecies, Matrix.cons_val]; field_simp
  · dsimp only [reconstructSpecies, Matrix.cons_val]
    rw [hD0_ev, hN_ev, hV_ev, mul_div_assoc', ← add_div, eq_div_iff hd0']
    ring
  · dsimp only [reconstructSpecies, Matrix.cons_val_one, Matrix.cons_val]
    rw [hT]; field_simp
  · dsimp only [reconstructSpecies, Matrix.cons_val_one, Matrix.cons_val]
    rw [hD0_ev, hN_ev, hV_ev]; field_simp [hd0']; ring
  · dsimp only [reconstructSpecies, Matrix.cons_val]
    field_simp
    have hmul := congr_arg (fun y => s * (ratioN a).eval r * y) hUTW1
    linarith
  · rfl
  · dsimp only [reconstructSpecies, Matrix.cons_val]; field_simp

lemma reconstructSpecies_totals (a : EffParams) {s r z : ℝ}
    (hr : 0 < r) (hz : 0 < z) :
    let x := reconstructSpecies a s r z
    kinaseTotal x = r * z * (1 + s * (ratioA a).eval r / (ratioD a).eval r) ∧
    phosphataseTotal x = z * (1 + r * s * (ratioB a).eval r / (ratioD a).eval r) ∧
    substrateTotal x - kinaseTotal x - phosphataseTotal x =
      s * (ratioC a).eval r / (ratioD a).eval r - (r + 1) * z := by
  have hd0 : (ratioD0 a).eval r ≠ 0 := (ratioD0_pos a hr.le).ne'
  have hu : (ratioU a).eval r ≠ 0 := (ratioU_pos a hr).ne'
  have hD : (ratioD a).eval r ≠ 0 := by
    rw [ratioD, Polynomial.eval_mul]; exact mul_ne_zero hd0 hu
  have h1 : a.a1 ≠ 0 := a.ha1.ne'
  have h3 : a.a3 ≠ 0 := a.ha3.ne'
  have h12 : a.a12 ≠ 0 := a.ha12.ne'
  have hz_ne : z ≠ 0 := hz.ne'
  have hDev : (ratioD a).eval r = (ratioD0 a).eval r * (ratioU a).eval r := by
    simp [ratioD]
  have hAev : (ratioA a).eval r =
      ((ratioN a).eval r + a.a10 * (ratioD0 a).eval r) * (ratioU a).eval r +
        (1 / a.a1) * ((ratioN a).eval r * (ratioT a).eval r) := by
    simp [ratioA]
  have hBev : (ratioB a).eval r =
      a.a13 * ratioV a * (ratioU a).eval r +
        (1 / (a.a1 * a.a3)) * ((ratioN a).eval r *
          ((1 + a.a3) * (ratioU a).eval r + a.a2 * (ratioT a).eval r)) := by
    simp [ratioB]
  have hCev : (ratioC a).eval r =
      (ratioD0 a).eval r * (ratioU a).eval r + r * (ratioV a * (ratioU a).eval r) +
        (1 / a.a1) * ((ratioN a).eval r * (ratioW a).eval r) +
        (1 / (a.a1 * a.a3 * a.a12)) *
          (r * ((ratioN a).eval r * ((ratioU a).eval r + a.a2 * (ratioT a).eval r))) := by
    simp [ratioC]
  refine ⟨?_, ?_, ?_⟩
  · simp only [kinaseTotal, reconstructSpecies, Matrix.cons_val_one, Matrix.cons_val, hDev, hAev]
    field_simp; ring
  · simp only [phosphataseTotal, reconstructSpecies, Matrix.cons_val, hDev, hBev]
    field_simp; ring
  · simp only [substrateTotal, kinaseTotal, phosphataseTotal, reconstructSpecies,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hDev, hCev]
    field_simp; ring

/-- Any positive solution of the 9 effective equations is uniquely determined by `(x_1, x_2/x_3, x_3)`
and equals `reconstructSpecies`. -/
lemma eq_reconstructSpecies_of_effective {a : EffParams} {x : Fin 12 → ℝ}
    (hpos : ∀ i, 0 < x i) (heff : IsEffectiveSteadyState a x) :
    x = reconstructSpecies a (x 0) (x 1 / x 2) (x 2) := by
  rcases heff with ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩
  set s := x 0
  set z := x 2
  set r := x 1 / x 2
  have hz : 0 < z := hpos 2
  have hr : 0 < r := div_pos (hpos 1) hz
  have hz_ne : z ≠ 0 := hz.ne'
  have hr_ne : r ≠ 0 := hr.ne'
  have hx1_eq : x 1 = r * z := by simp [r, z, div_mul_cancel₀ _ hz_ne]
  have hd0 : (ratioD0 a).eval r ≠ 0 := (ratioD0_pos a hr.le).ne'
  have hu : (ratioU a).eval r ≠ 0 := (ratioU_pos a hr).ne'
  have h1 : a.a1 ≠ 0 := a.ha1.ne'
  have h3 : a.a3 ≠ 0 := a.ha3.ne'
  have h11 : a.a11 ≠ 0 := a.ha11.ne'
  have h12 : a.a12 ≠ 0 := a.ha12.ne'
  have hD0_ev : (ratioD0 a).eval r = a.a13 + a.a4 * a.a9 * a.a13 + a.a8 * r := by
    simp [ratioD0]
  have hN_ev : (ratioN a).eval r = a.a5 * a.a10 * a.a13 + a.a5 * a.a10 * a.a8 * r := by
    simp [ratioN]
  -- Step 1: `x 10 = a10 * s * (r * z)`.
  have hx10 : x 10 = a.a10 * s * (r * z) := by rw [e8, hx1_eq]
  -- Step 2: solve linear system for `x 8` and `x 6` (`x 9` and `x 7` in 1-indexing).
  have hx8_eq : (ratioD0 a).eval r * x 8 = s * r * ratioV a := by
    rw [hD0_ev, ratioV]
    have h6' : a.a9 * x 6 = (a.a8 * r + a.a13) * z * x 8 := by
      rw [e6, e3, hx1_eq]; ring
    have h4' : a.a5 * (a.a10 * s * (r * z)) = x 6 + a.a4 * (a.a13 * z * x 8) := by
      rw [← hx10, e4, e3]
    have hcomb : a.a9 * (x 6 + a.a4 * (a.a13 * z * x 8)) =
        a.a9 * (a.a5 * (a.a10 * s * (r * z))) := congr_arg (a.a9 * ·) h4'.symm
    have hmul : z * ((a.a13 + a.a4 * a.a9 * a.a13 + a.a8 * r) * x 8) =
        z * (s * r * (a.a5 * a.a9 * a.a10)) := by linarith
    exact mul_left_cancel₀ hz_ne hmul
  have hx8 : x 8 = s * r * ratioV a / (ratioD0 a).eval r :=
    eq_div_of_mul_eq hd0 (by linarith)
  have hx5 : x 5 = s * (r * z) * a.a13 * ratioV a / (ratioD0 a).eval r := by
    rw [e3, hx8]; ring
  have hx6 : x 6 = s * (r * z) * (ratioN a).eval r / (ratioD0 a).eval r := by
    have h4' : x 6 = a.a5 * x 10 - a.a4 * x 5 := by linarith [e4]
    rw [h4', hx10, hx5, eq_div_iff hd0, sub_mul, mul_assoc a.a4, div_mul_cancel₀ _ hd0,
      hD0_ev, hN_ev, ratioV]
    ring
  have hx4 : x 4 = x 6 / a.a1 := by
    rw [e9]; field_simp
  -- Step 3: solve for `x 9` and `x 7` (`x 10` and `x 8` in 1-indexing).
  have hx9 : x 9 = s * (ratioN a).eval r * (ratioW a).eval r /
      (a.a1 * (ratioD0 a).eval r * (ratioU a).eval r) := by
    have h7' : a.a7 * x 4 = (a.a6 + a.a11 * r) * z * x 9 := by
      rw [e7, e5, hx1_eq]; ring
    by_cases ha6 : a.a6 = 0
    · have h7'' : a.a11 * r * z * x 9 = a.a7 * x 4 := by rw [ha6] at h7'; linarith
      have hden : a.a11 * r * z ≠ 0 := mul_ne_zero (mul_ne_zero h11 hr_ne) hz_ne
      have hx9' : x 9 = a.a7 * x 4 / (a.a11 * r * z) := eq_div_of_mul_eq hden (by linarith)
      rw [hx9', hx4, hx6]
      simp only [ratioU, ratioW, ha6, ↓reduceIte, Polynomial.eval_one, Polynomial.eval_C]
      field_simp
    · have hden : (a.a6 + a.a11 * r) * z ≠ 0 := by
        have hU : (ratioU a).eval r = a.a6 + a.a11 * r := by simp [ratioU, ha6]
        rw [← hU]
        exact mul_ne_zero hu hz_ne
      have hx9' : x 9 = a.a7 * x 4 / ((a.a6 + a.a11 * r) * z) :=
        eq_div_of_mul_eq hden (by linarith)
      rw [hx9', hx4, hx6]
      simp only [ratioU, ratioW, ha6, ↓reduceIte, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      field_simp
  have hx7 : x 7 = x 4 * (ratioT a).eval r / (ratioU a).eval r := by
    have ⟨_, hUTW2⟩ := ratioU_T_W_identities a r
    have hT : (ratioT a).eval r = a.a11 * (ratioW a).eval r :=
      mul_left_cancel₀ hr_ne (by linarith)
    rw [e5, hx1_eq, hx9, hx4, hx6, hT]
    field_simp
  have hx3 : x 3 = (x 4 + a.a2 * x 7) / a.a3 := by
    rw [← e2]; field_simp
  have hx11 : x 11 = x 3 / (a.a12 * z) := by
    have hden : a.a12 * z ≠ 0 := mul_ne_zero h12 hz_ne
    exact eq_div_of_mul_eq hden (by linarith [e1])
  ext i
  fin_cases i
  · rfl
  · exact hx1_eq
  · rfl
  · change x 3 = _; rw [hx3, hx7, hx4, hx6]; rfl
  · change x 4 = _; rw [hx4, hx6]; rfl
  · exact hx5
  · exact hx6
  · change x 7 = _; rw [hx7, hx4, hx6]; rfl
  · exact hx8
  · exact hx9
  · exact hx10
  · change x 11 = _; rw [hx11, hx3, hx7, hx4, hx6]; rfl

/-- Exact bijection between literal positive steady states of the 12-species ERK network
and positive solutions `(s, r, z)` of the enzyme-ratio system (1). -/
theorem erk_ratio_bijOn {R : ErkRates} (h : R.IsCorePos) (S E F : ℝ) :
    let a := R.toEffParams h
    Set.BijOn (fun x : Fin 12 → ℝ => (x 0, x 1 / x 2, x 2))
      (erkPosSteadyStates R S E F)
      (RatioSystem (ratioD a) (ratioA a) (ratioB a) (ratioC a) S E F) := by
  intro a
  refine ⟨?_, ?_, ?_⟩
  · intro x ⟨hpos, hf, hS, hE, hF⟩
    have heff : IsEffectiveSteadyState a x := (erkVectorField_zero_iff_effective h x).mp hf
    have hrec : x = reconstructSpecies a (x 0) (x 1 / x 2) (x 2) :=
      eq_reconstructSpecies_of_effective hpos heff
    have hr : 0 < x 1 / x 2 := div_pos (hpos 1) (hpos 2)
    have htot := reconstructSpecies_totals a (s := x 0) hr (hpos 2)
    rw [← hrec] at htot
    refine ⟨hpos 0, hr, hpos 2, ?_, ?_, ?_⟩
    · rw [← hE]; exact htot.1
    · rw [← hF]; exact htot.2.1
    · rw [← hS, ← hE, ← hF]; exact htot.2.2
  · intro x hx y hy hxy
    have hrx := eq_reconstructSpecies_of_effective hx.1
      ((erkVectorField_zero_iff_effective h x).mp hx.2.1)
    have hry := eq_reconstructSpecies_of_effective hy.1
      ((erkVectorField_zero_iff_effective h y).mp hy.2.1)
    have h0 : x 0 = y 0 := congr_arg Prod.fst hxy
    have h12 : x 1 / x 2 = y 1 / y 2 := congr_arg (fun p => p.2.1) hxy
    have h2 : x 2 = y 2 := congr_arg (fun p => p.2.2) hxy
    rw [hrx, hry, h0, h12, h2]
  · rintro ⟨s, r, z⟩ ⟨hs, hr, hz, hE, hF, hDelta⟩
    let x := reconstructSpecies a s r z
    have hpos : ∀ i, 0 < x i := reconstructSpecies_pos a hs hr hz
    have heff : IsEffectiveSteadyState a x := reconstructSpecies_effective a hr hz
    have htot := reconstructSpecies_totals a (s := s) hr hz
    have hEx : kinaseTotal x = E := htot.1.trans hE.symm
    have hFx : phosphataseTotal x = F := htot.2.1.trans hF.symm
    have hSx : substrateTotal x = S := by linarith [htot.2.2, hDelta, hEx, hFx]
    refine ⟨x, ⟨hpos, (erkVectorField_zero_iff_effective h x).mpr heff, hSx, hEx, hFx⟩, ?_⟩
    have hz_ne : z ≠ 0 := hz.ne'
    simp [x, reconstructSpecies, mul_div_cancel_right₀ _ hz_ne]

end ConradiErk
