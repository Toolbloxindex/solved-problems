module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Data.Fintype.Sum

/-!
# Positive hyperbolic periodic orbits in fully open reaction paths with everywhere Hurwitz Jacobians

Statements of Theorem 1 and the sharp `n = 1` control from
[the manuscript](https://doi.org/10.5281/zenodo.25071422), disproving Conjecture 5.2
of Murad Banaji (Appl. Math. Comput. 325, 2018) for every species count `n ≥ 4`.
-/

@[expose] public section

set_option warn.sorry false

namespace BanajiCRN

open scoped BigOperators Matrix

/-- Concentration vector space `ℝ^n`. -/
abbrev Vec (n : ℕ) := Fin n → ℝ

/-- Real `n × n` matrices. -/
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- Open positive orthant `ℝ_{>0}^n`. -/
def PosOrthant (n : ℕ) : Set (Vec n) := {x | ∀ i, 0 < x i}

/-- Closed nonnegative orthant `ℝ_{≥0}^n`. -/
def NonnegOrthant (n : ℕ) : Set (Vec n) := {x | ∀ i, 0 ≤ x i}

/-- Abstract chemical reaction network on `n` species with finite reaction index type `R`. -/
structure ReactionNetwork (n : ℕ) where
  R : Type
  [fintypeR : Fintype R]
  [decEqR : DecidableEq R]
  reactants : R → Finset (Fin n)
  stoich : R → Vec n

attribute [instance] ReactionNetwork.fintypeR ReactionNetwork.decEqR

/-- Reaction index type for the fully open path network on `n` species (`2n + 2(n - 1)` reactions). -/
inductive PathRxn (n : ℕ) : Type
  | inflow (i : Fin n)
  | outflow (i : Fin n)
  | catProd (k : Fin (n - 1))   -- X_{k+1} -> X_{k+1} + X_k
  | mixedSink (k : Fin (n - 1)) -- X_k + X_{k+1} -> X_k
  deriving DecidableEq

/-- Explicit `Fintype` instance for `PathRxn n`. -/
def pathRxnEquiv (n : ℕ) : PathRxn n ≃ (Fin n ⊕ Fin n) ⊕ (Fin (n - 1) ⊕ Fin (n - 1)) where
  toFun
    | .inflow i => Sum.inl (Sum.inl i)
    | .outflow i => Sum.inl (Sum.inr i)
    | .catProd k => Sum.inr (Sum.inl k)
    | .mixedSink k => Sum.inr (Sum.inr k)
  invFun
    | Sum.inl (Sum.inl i) => .inflow i
    | Sum.inl (Sum.inr i) => .outflow i
    | Sum.inr (Sum.inl k) => .catProd k
    | Sum.inr (Sum.inr k) => .mixedSink k
  left_inv r := by cases r <;> rfl
  right_inv s := by rcases s with (i | i) | (k | k) <;> rfl

instance instFintypePathRxn (n : ℕ) : Fintype (PathRxn n) :=
  Fintype.ofEquiv _ (pathRxnEquiv n).symm

/-- Lower endpoint `k` of edge `k` in `pathNetwork n`. -/
def pathLo {n : ℕ} (k : Fin (n - 1)) : Fin n := ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le n 1)⟩

/-- Upper endpoint `k + 1` of edge `k` in `pathNetwork n`. -/
def pathHi {n : ℕ} (k : Fin (n - 1)) : Fin n := ⟨k.1 + 1, Nat.lt_sub_iff_add_lt.mp k.2⟩

/-- The fully open reaction path network of Theorem 1 (`2n + 2(n - 1)` reactions). -/
def pathNetwork (n : ℕ) : ReactionNetwork n where
  R := PathRxn n
  reactants
    | .inflow _ => ∅
    | .outflow i => {i}
    | .catProd k => {pathHi k}
    | .mixedSink k => {pathLo k, pathHi k}
  stoich
    | .inflow i => Pi.single i 1
    | .outflow i => Pi.single i (-1)
    | .catProd k => Pi.single (pathLo k) 1
    | .mixedSink k => Pi.single (pathHi k) (-1)

/-- Banaji (2018) Definition 3.4: positive general kinetics for a reaction with reactants `S`. -/
structure IsPositiveGeneralRate {n : ℕ} (S : Finset (Fin n)) (v : Vec n → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ 1 v (PosOrthant n)
  pos : ∀ x ∈ PosOrthant n, 0 < v x
  dependsOnly : ∀ x ∈ PosOrthant n, ∀ y ∈ PosOrthant n, (∀ j ∈ S, x j = y j) → v x = v y
  partialPos : ∀ x ∈ PosOrthant n, ∀ j ∈ S, 0 < fderiv ℝ v x (Pi.single j 1)

/-- Banaji (2018) Definition 3.5 + global smooth extension to `ℝ^n` (Theorem 1(b)). -/
structure IsSmoothGeneralRate {n : ℕ} (S : Finset (Fin n)) (v : Vec n → ℝ) : Prop
    extends IsPositiveGeneralRate S v where
  smooth : ContDiff ℝ (⊤ : ℕ∞) v
  vanishIff : ∀ x ∈ NonnegOrthant n, v x = 0 ↔ ∃ j ∈ S, x j = 0
  nonnegOnClosed : ∀ x ∈ NonnegOrthant n, 0 ≤ v x

/-- Complete positive general kinetics for a reaction network `N`. -/
def IsPositiveGeneralKinetics {n : ℕ} (N : ReactionNetwork n)
    (v : N.R → Vec n → ℝ) : Prop :=
  ∀ r, IsPositiveGeneralRate (N.reactants r) (v r)

/-- Complete smooth general kinetics for a reaction network `N`. -/
def IsSmoothGeneralKinetics {n : ℕ} (N : ReactionNetwork n)
    (v : N.R → Vec n → ℝ) : Prop :=
  ∀ r, IsSmoothGeneralRate (N.reactants r) (v r)

/-- Induced ODE vector field `F(x) = ∑ r, v r x • N.stoich r`. -/
def networkODE {n : ℕ} (N : ReactionNetwork n) (v : N.R → Vec n → ℝ) (x : Vec n) : Vec n :=
  ∑ r : N.R, v r x • N.stoich r

/-- Exact Jacobian matrix `J_F(x)` in the standard basis of `Fin n → ℝ`. -/
noncomputable def jacobian {n : ℕ} (F : Vec n → Vec n) (x : Vec n) : Mat n :=
  LinearMap.toMatrix' (fderiv ℝ F x).toLinearMap

/-- Real matrix is Hurwitz: every complex eigenpair has strictly negative real part. -/
def IsHurwitz {n : ℕ} (J : Mat n) : Prop :=
  ∀ (μ : ℂ) (w : Fin n → ℂ), w ≠ 0 →
    (J.map (algebraMap ℝ ℂ)).mulVec w = μ • w → μ.re < 0

/-- Coordinate-free definition of a positive hyperbolic periodic orbit via the global
fundamental matrix `Φ(t)` of the linear variational equation `Φ'(t) = J_F(γ(t)) Φ(t)`. -/
structure IsPositiveHyperbolicPeriodicOrbit {n : ℕ} (F : Vec n → Vec n)
    (γ : ℝ → Vec n) (T : ℝ) : Prop where
  periodPos : 0 < T
  isSol : ∀ t : ℝ, HasDerivAt γ (F (γ t)) t
  periodic : ∀ t : ℝ, γ (t + T) = γ t
  positive : ∀ t : ℝ, γ t ∈ PosOrthant n
  allSpeciesNonconstant : ∀ i : Fin n, ∃ t₁ t₂ : ℝ, γ t₁ i ≠ γ t₂ i
  hyperbolic :
    ∃ (Φ : ℝ → Mat n) (q : Polynomial ℂ),
      Φ 0 = 1 ∧
      (∀ t : ℝ, ∀ i j : Fin n, HasDerivAt (fun s => Φ s i j) ((jacobian F (γ t) * Φ t) i j) t) ∧
      ((Φ T).map (algebraMap ℝ ℂ)).charpoly = (Polynomial.X - 1) * q ∧
      (∀ μ : ℂ, ‖μ‖ = 1 → q.eval μ ≠ 0)

end BanajiCRN

open BanajiCRN

/-- Theorem 1(a): For every species count `n`, every complete positive general rate vector `v`
on `pathNetwork n`, and every positive concentration `x ∈ PosOrthant n`, the Jacobian of
`networkODE (pathNetwork n) v` at `x` is Hurwitz (all eigenvalues have strictly negative real part). -/
theorem banaji_path_jacobian_everywhere_hurwitz (n : ℕ)
    (v : (pathNetwork n).R → Vec n → ℝ)
    (hv : IsPositiveGeneralKinetics (pathNetwork n) v)
    (x : Vec n) (hx : x ∈ PosOrthant n) :
    IsHurwitz (jacobian (networkODE (pathNetwork n) v) x) := by
  sorry

/-- Theorem 1 (Disproof of Banaji 2018 Conjecture 5.2 for all `n ≥ 4`):
for every `n ≥ 4`, every Jacobian of `pathNetwork n` under positive general kinetics is
everywhere Hurwitz on `PosOrthant n`, yet there exists a complete smooth general kinetics
admitting a positive hyperbolic periodic orbit with every species nonconstant. -/
theorem banaji_path_disproves_conjecture_5_2 (n : ℕ) (hn : 4 ≤ n) :
    (∀ v, IsPositiveGeneralKinetics (pathNetwork n) v →
      ∀ x ∈ PosOrthant n, IsHurwitz (jacobian (networkODE (pathNetwork n) v) x)) ∧
    (∃ v, IsSmoothGeneralKinetics (pathNetwork n) v ∧
      ∃ (γ : ℝ → Vec n) (T : ℝ),
        IsPositiveHyperbolicPeriodicOrbit (networkODE (pathNetwork n) v) γ T) := by
  sorry

/-- Direct realizing witness corollary: for every `n ≥ 4`, there exists a rate vector `v` on
`pathNetwork n` that is simultaneously smooth general and positive general kinetics, has an
everywhere-Hurwitz Jacobian on `PosOrthant n`, and generates a positive hyperbolic periodic
orbit along which every species is nonconstant. -/
theorem banaji_smooth_orbit_everywhere_hurwitz (n : ℕ) (hn : 4 ≤ n) :
    ∃ v, IsSmoothGeneralKinetics (pathNetwork n) v ∧
      IsPositiveGeneralKinetics (pathNetwork n) v ∧
      (∀ x ∈ PosOrthant n, IsHurwitz (jacobian (networkODE (pathNetwork n) v) x)) ∧
      (∃ (γ : ℝ → Vec n) (T : ℝ),
        IsPositiveHyperbolicPeriodicOrbit (networkODE (pathNetwork n) v) γ T) := by
  sorry

/-- Sharp dimension control: for `n = 1`, `pathNetwork 1` admits no positive hyperbolic
periodic orbit under any complete positive general kinetics. -/
theorem banaji_one_species_path_impossible (v : PathRxn 1 → Vec 1 → ℝ)
    (hv : IsPositiveGeneralKinetics (pathNetwork 1) v) :
    ¬ ∃ (γ : ℝ → Vec 1) (T : ℝ),
      IsPositiveHyperbolicPeriodicOrbit (networkODE (pathNetwork 1) v) γ T := by
  sorry
