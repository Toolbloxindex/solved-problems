module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Data.Fintype.Sum

/-!
# Core Definitions for Fully Open Reaction Paths

This module defines the primary objects of Theorem 1 of Correia (2026), disproving Conjecture 5.2
of Murad Banaji (2018) (*Appl. Math. Comput.* 325, 191-209):

* `Vec n`, `Mat n`, `PosOrthant n`, `NonnegOrthant n`
* `ReactionNetwork n`, `PathRxn n`, `pathNetwork n`
* `IsPositiveGeneralRate`, `IsSmoothGeneralRate` (Banaji 2018 Definitions 3.4 and 3.5)
* `IsPositiveGeneralKinetics`, `IsSmoothGeneralKinetics`
* `networkODE`, `jacobian`, `IsHurwitz`, `IsPositiveHyperbolicPeriodicOrbit`
-/

@[expose] public section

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

theorem isOpen_posOrthant (n : ℕ) : IsOpen (PosOrthant n) := by
  have h : PosOrthant n = ⋂ i : Fin n, (fun x : Vec n => x i) ⁻¹' Set.Ioi (0 : ℝ) := by
    ext x
    simp [PosOrthant]
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioi.preimage (continuous_apply i)

theorem posOrthant_subset_nonnegOrthant (n : ℕ) : PosOrthant n ⊆ NonnegOrthant n :=
  fun _ hx i => le_of_lt (hx i)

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

theorem pathLo_ne_pathHi {n : ℕ} (k : Fin (n - 1)) : pathLo k ≠ pathHi k := by
  intro h
  have := congrArg Fin.val h
  simp [pathLo, pathHi] at this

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

theorem IsSmoothGeneralKinetics.toPositive {n : ℕ} {N : ReactionNetwork n}
    {v : N.R → Vec n → ℝ} (hv : IsSmoothGeneralKinetics N v) :
    IsPositiveGeneralKinetics N v :=
  fun r => (hv r).toIsPositiveGeneralRate

/-- Induced ODE vector field `F(x) = ∑ r, v r x • N.stoich r`. -/
def networkODE {n : ℕ} (N : ReactionNetwork n) (v : N.R → Vec n → ℝ) (x : Vec n) : Vec n :=
  ∑ r : N.R, v r x • N.stoich r

/-- Exact Jacobian matrix `J_F(x)` in the standard basis of `Fin n → ℝ`. -/
noncomputable def jacobian {n : ℕ} (F : Vec n → Vec n) (x : Vec n) : Mat n :=
  LinearMap.toMatrix' (fderiv ℝ F x).toLinearMap

theorem jacobian_apply {n : ℕ} (F : Vec n → Vec n) (x : Vec n) (i j : Fin n) :
    jacobian F x i j = fderiv ℝ F x (Pi.single j 1) i := by
  simp [jacobian, LinearMap.toMatrix'_apply]

theorem jacobian_mulVec {n : ℕ} (F : Vec n → Vec n) (x : Vec n) (v : Vec n) :
    (jacobian F x).mulVec v = fderiv ℝ F x v := by
  simp [jacobian]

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

/-- Sum over `PathRxn n` decomposed into its four reaction families. -/
theorem sum_pathRxn {n : ℕ} {M : Type*} [AddCommMonoid M] (f : PathRxn n → M) :
    (∑ r : PathRxn n, f r) =
      (∑ i : Fin n, f (.inflow i)) +
      (∑ i : Fin n, f (.outflow i)) +
      (∑ k : Fin (n - 1), f (.catProd k)) +
      (∑ k : Fin (n - 1), f (.mixedSink k)) := by
  have h := Fintype.sum_equiv (pathRxnEquiv n) f
    (fun s => match s with
      | Sum.inl (Sum.inl i) => f (.inflow i)
      | Sum.inl (Sum.inr i) => f (.outflow i)
      | Sum.inr (Sum.inl k) => f (.catProd k)
      | Sum.inr (Sum.inr k) => f (.mixedSink k))
    (fun r => by cases r <;> rfl)
  rw [h, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [add_assoc]

/-- Coordinatewise formula for `networkODE (pathNetwork n) v x i`. -/
theorem networkODE_pathNetwork_apply {n : ℕ} (v : PathRxn n → Vec n → ℝ)
    (x : Vec n) (i : Fin n) :
    networkODE (pathNetwork n) v x i =
      v (.inflow i) x - v (.outflow i) x +
      (∑ k : Fin (n - 1), if i = pathLo k then v (.catProd k) x else 0) -
      (∑ k : Fin (n - 1), if i = pathHi k then v (.mixedSink k) x else 0) := by
  unfold networkODE
  rw [Finset.sum_apply]
  change (∑ r : PathRxn n, (v r x • (pathNetwork n).stoich r) i) = _
  rw [sum_pathRxn]
  simp only [Pi.smul_apply, smul_eq_mul, pathNetwork, Pi.single_apply, mul_ite, mul_one,
    mul_neg, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hneg : (∑ k : Fin (n - 1), if i = pathHi k then -v (.mixedSink k) x else 0) =
      -(∑ k : Fin (n - 1), if i = pathHi k then v (.mixedSink k) x else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  rw [hneg]
  ring

end BanajiCRN
