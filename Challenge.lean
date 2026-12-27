module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-!
# Three-Spin Centralizers: Askey-Wilson and Classical Racah Challenge Statements

Self-contained literal `FreeAlgebra` quotient presentations, explicit tridiagonal centralizer
matrices, and the five headline theorems settling Conjectures 4.1 and 4.2 of Crampe, Vinet,
and Zaimi (*Ann. Henri Poincare* 22, 2021) and Conjecture 2.1 of Crampe, Poulain d'Andecy,
and Vinet (*Trans. Amer. Math. Soc.* 373, 2020), formalizing
[the manuscript](https://doi.org/10.5281/zenodo.25004900).
-/

@[expose] public section

set_option warn.sorry false

open scoped BigOperators
open Polynomial

namespace CrampeVinetZaimi.AlgebraCore

/-- Monic split polynomial `∏ i ∈ s, (X - C (v i))` over a field `K`. -/
noncomputable def splitPoly.{u_1, u_3} {K : Type u_1} [Field K] {ι : Type u_3}
    (s : Finset ι) (v : ι → K) : K[X] :=
  ∏ i ∈ s, (X - C (v i))

/-- Explicit tridiagonal matrix with diagonal `d`, superdiagonal `sup`, and subdiagonal `sub`. -/
def tridiagMatrix {K : Type*} [Field K] {m : ℕ} (d : ℕ → K) (sup sub : ℕ → K) :
    Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i j =>
    if i.val = j.val then d i.val
    else if i.val + 1 = j.val then sup i.val
    else if j.val + 1 = i.val then sub j.val
    else 0

end CrampeVinetZaimi.AlgebraCore

namespace CrampeVinetZaimi

open CrampeVinetZaimi.AlgebraCore

/-! ## Spin Combinatorics -/

/-- Absolute difference of two natural numbers. -/
def absDiff (a b : ℕ) : ℕ := max a b - min a b

/-- Doubled-spin Clebsch-Gordan coupling interval `J(a/2, b/2)` in doubled units. -/
def couple (a b : ℕ) : Finset ℕ :=
  (Finset.Icc (absDiff a b) (a + b)).filter (fun r => (r + a + b) % 2 = 0)

/-- Admissible intermediate-to-total spin pairs `(r, k)` for `(a, b; c)`. -/
def admissiblePairs (a b c : ℕ) : Finset (ℕ × ℕ) :=
  (couple a b).biUnion (fun r => (couple r c).image (fun k => (r, k)))

/-- Set of admissible total doubled spins `J(a/2, b/2, c/2)`. -/
def totalSpins (a b c : ℕ) : Finset ℕ :=
  (couple a b).biUnion (fun r => couple r c)

/-- Lower and upper endpoints of the `A`-channel intermediate spin interval `S_A`. -/
def lowA (a b c k : ℕ) : ℕ := max (absDiff a b) (absDiff c k)
def highA (a b c k : ℕ) : ℕ := min (a + b) (c + k)

/-- Intermediate spin interval `S_A` for channel `(12)3`. -/
def channelA (a b c k : ℕ) : Finset ℕ :=
  (couple a b).filter (fun r => k ∈ couple r c)

/-- Intermediate spin interval `S_B` for channel `(23)1`. -/
def channelB (a b c k : ℕ) : Finset ℕ := channelA b c a k

/-- Intermediate spin interval `S_D` for channel `(13)2`. -/
def channelD (a b c k : ℕ) : Finset ℕ := channelA a c b k

/-- Multiplicity `d_k` of total spin `k/2` in `V_{a/2} ⊗ V_{b/2} ⊗ V_{c/2}`. -/
def blockDim (a b c k : ℕ) : ℕ := (highA a b c k - lowA a b c k) / 2 + 1

/-! ## Quantum Askey-Wilson Parameters, Quotients, and Matrices -/

section QuantumDefs

variable {K : Type*} [Field K]

/-- `q : Kˣ` is not a root of unity: `q^n ≠ 1` for every positive integer `n`. -/
def NotRootOfUnity (q : Kˣ) : Prop :=
  ∀ n : ℕ, 0 < n → (q : K) ^ n ≠ 1

/-- Symmetric quantum sum `μ(n) = q^n + q^(-n)` for `n : ℤ`. -/
def mu (q : Kˣ) (n : ℤ) : K := (q : K) ^ n + (q : K) ^ (-n)

/-- Symmetric quantum difference `[n]_q = q^n - q^(-n)` for `n : ℤ`. -/
def qBrZ (q : Kˣ) (n : ℤ) : K := (q : K) ^ n - (q : K) ^ (-n)

/-- Symmetric quantum difference `[n]_q = q^n - q^(-n)` for `n : ℕ`. -/
def qBr (q : Kˣ) (n : ℕ) : K := qBrZ q (n : ℤ)

/-- Quantum `U_q(sl_2)` Casimir eigenvalue `χ_j = q^(2j+1) + q^(-2j-1)` in doubled-spin `tj = 2j`. -/
def chi (q : Kˣ) (tj : ℕ) : K := mu q ((tj : ℤ) + 1)

/-- `T = χ_0 = q + q⁻¹`. -/
def T (q : Kˣ) : K := chi q 0

/-- `Δ = q² - q⁻²`. -/
def Delta (q : Kˣ) : K := qBr q 2

/-- Structure constants `a_0, b_0, c_0` of `AW(3)` in sector `(tj₁, tj₂, tj₃, tk)`. -/
def awA0 (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) : K :=
  chi q tj₁ * chi q tj₂ + chi q tj₃ * chi q tk

def awB0 (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) : K :=
  chi q tj₂ * chi q tj₃ + chi q tj₁ * chi q tk

def awC0 (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) : K :=
  chi q tj₁ * chi q tj₃ + chi q tj₂ * chi q tk

/-- Prescribed Casimir scalar `ω_k` of equation (4.17) in `arXiv:2008.04905`. -/
def awOmegaVal (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) : K :=
  chi q tj₁ ^ 2 + chi q tj₂ ^ 2 + chi q tj₃ ^ 2 + chi q tk ^ 2 +
    chi q tj₁ * chi q tj₂ * chi q tj₃ * chi q tk - T q ^ 2

/-- Quantum `q`-commutator `[X, Y]_q = q X Y - q⁻¹ Y X`. -/
def qComm {R : Type*} [Ring R] [Algebra K R] (q : Kˣ) (X Y : R) : R :=
  (q : K) • (X * Y) - (q : K)⁻¹ • (Y * X)

/-- Askey-Wilson Casimir element `Ω` of equation (2.20) in `arXiv:2008.04905`. -/
def awOmega {R : Type*} [Ring R] [Algebra K R] (q : Kˣ) (a₀ b₀ c₀ : K) (A B D : R) : R :=
  ((q : K) * a₀) • A + ((q : K)⁻¹ * b₀) • B + ((q : K) * c₀) • D -
    ((q : K) ^ 2) • (A * A) - (((q : K) ^ 2)⁻¹) • (B * B) - ((q : K) ^ 2) • (D * D) -
    (q : K) • (A * B * D)

end QuantumDefs

section LiteralPresentations

variable (K : Type*) [Field K]

/-- Generators `A, B, D, D'` of the block presentations (`AWBlock`, `AWBlockRepaired`). -/
noncomputable def awGenA : FreeAlgebra K (Fin 4) := FreeAlgebra.ι K 0
noncomputable def awGenB : FreeAlgebra K (Fin 4) := FreeAlgebra.ι K 1
noncomputable def awGenD : FreeAlgebra K (Fin 4) := FreeAlgebra.ι K 2
noncomputable def awGenDp : FreeAlgebra K (Fin 4) := FreeAlgebra.ι K 3

/-- Literal defining relations of Definition 4.2 (`(2.16)-(2.19)` and `(4.28)-(4.30)`). -/
noncomputable def relSetAWBlock (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) : Set (FreeAlgebra K (Fin 4)) :=
  let A := awGenA K; let B := awGenB K; let D := awGenD K; let Dp := awGenDp K
  let a₀ := awA0 q tj₁ tj₂ tj₃ tk
  let b₀ := awB0 q tj₁ tj₂ tj₃ tk
  let c₀ := awC0 q tj₁ tj₂ tj₃ tk
  { A + (Delta q)⁻¹ • qComm q B D - (a₀ / T q) • 1,
    B + (Delta q)⁻¹ • qComm q D A - (b₀ / T q) • 1,
    D + (Delta q)⁻¹ • qComm q A B - (c₀ / T q) • 1,
    Dp + (Delta q)⁻¹ • qComm q B A - (c₀ / T q) • 1,
    Polynomial.aeval A (splitPoly (channelA tj₁ tj₂ tj₃ tk) (chi q)),
    Polynomial.aeval B (splitPoly (channelB tj₁ tj₂ tj₃ tk) (chi q)),
    Polynomial.aeval D (splitPoly (channelD tj₁ tj₂ tj₃ tk) (chi q)),
    Polynomial.aeval Dp (splitPoly (channelD tj₁ tj₂ tj₃ tk) (chi q)) }

/-- Literal Definition 4.2 block quotient algebra. -/
abbrev AWBlock (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) :=
  FreeAlgebra K (Fin 4) ⧸ (TwoSidedIdeal.span (relSetAWBlock K q tj₁ tj₂ tj₃ tk)).asIdeal

noncomputable def mkAWBlock (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) :
    FreeAlgebra K (Fin 4) →ₐ[K] AWBlock K q tj₁ tj₂ tj₃ tk :=
  Ideal.Quotient.mkₐ K (TwoSidedIdeal.span (relSetAWBlock K q tj₁ tj₂ tj₃ tk)).asIdeal

noncomputable def awbA (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) : AWBlock K q tj₁ tj₂ tj₃ tk :=
  mkAWBlock K q tj₁ tj₂ tj₃ tk (awGenA K)
noncomputable def awbB (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) : AWBlock K q tj₁ tj₂ tj₃ tk :=
  mkAWBlock K q tj₁ tj₂ tj₃ tk (awGenB K)
noncomputable def awbD (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) : AWBlock K q tj₁ tj₂ tj₃ tk :=
  mkAWBlock K q tj₁ tj₂ tj₃ tk (awGenD K)
noncomputable def awbDp (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) : AWBlock K q tj₁ tj₂ tj₃ tk :=
  mkAWBlock K q tj₁ tj₂ tj₃ tk (awGenDp K)

/-- Defining relations of the repaired block presentation: Definition 4.2 plus `(4.17)`. -/
noncomputable def relSetAWBlockRepaired (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) :
    Set (FreeAlgebra K (Fin 4)) :=
  insert
    (awOmega q (awA0 q tj₁ tj₂ tj₃ tk) (awB0 q tj₁ tj₂ tj₃ tk) (awC0 q tj₁ tj₂ tj₃ tk)
      (awGenA K) (awGenB K) (awGenD K) - awOmegaVal q tj₁ tj₂ tj₃ tk • 1)
    (relSetAWBlock K q tj₁ tj₂ tj₃ tk)

/-- Repaired block quotient algebra (Definition 4.2 with `(4.17)` adjoined). -/
abbrev AWBlockRepaired (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) :=
  FreeAlgebra K (Fin 4) ⧸
    (TwoSidedIdeal.span (relSetAWBlockRepaired K q tj₁ tj₂ tj₃ tk)).asIdeal

noncomputable def mkAWBlockRepaired (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) :
    FreeAlgebra K (Fin 4) →ₐ[K] AWBlockRepaired K q tj₁ tj₂ tj₃ tk :=
  Ideal.Quotient.mkₐ K
    (TwoSidedIdeal.span (relSetAWBlockRepaired K q tj₁ tj₂ tj₃ tk)).asIdeal

noncomputable def awrA (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) : AWBlockRepaired K q tj₁ tj₂ tj₃ tk :=
  mkAWBlockRepaired K q tj₁ tj₂ tj₃ tk (awGenA K)
noncomputable def awrB (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) : AWBlockRepaired K q tj₁ tj₂ tj₃ tk :=
  mkAWBlockRepaired K q tj₁ tj₂ tj₃ tk (awGenB K)
noncomputable def awrD (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) : AWBlockRepaired K q tj₁ tj₂ tj₃ tk :=
  mkAWBlockRepaired K q tj₁ tj₂ tj₃ tk (awGenD K)
noncomputable def awrDp (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) : AWBlockRepaired K q tj₁ tj₂ tj₃ tk :=
  mkAWBlockRepaired K q tj₁ tj₂ tj₃ tk (awGenDp K)

/-- Generators `A, B, D, D', K` of the full Definition 4.1 quotient `AWFull`. -/
noncomputable def awfGenA : FreeAlgebra K (Fin 5) := FreeAlgebra.ι K 0
noncomputable def awfGenB : FreeAlgebra K (Fin 5) := FreeAlgebra.ι K 1
noncomputable def awfGenD : FreeAlgebra K (Fin 5) := FreeAlgebra.ι K 2
noncomputable def awfGenDp : FreeAlgebra K (Fin 5) := FreeAlgebra.ι K 3
noncomputable def awfGenK : FreeAlgebra K (Fin 5) := FreeAlgebra.ι K 4

open Classical in
/-- Joint-difference eigenvalue set `{χ_k - χ_j | (j, k) ∈ admissiblePairs a b c}` for `(4.14)-(4.16)`. -/
noncomputable def awDiffSet {K : Type*} [Field K] (q : Kˣ) (a b c : ℕ) : Finset K :=
  (admissiblePairs a b c).image (fun p => chi q p.2 - chi q p.1)

/-- Literal defining relations of Definition 4.1. -/
noncomputable def relSetAWFull (q : Kˣ) (tj₁ tj₂ tj₃ : ℕ) : Set (FreeAlgebra K (Fin 5)) :=
  let A := awfGenA K; let B := awfGenB K; let D := awfGenD K
  let Dp := awfGenDp K; let fK := awfGenK K
  let α₁ := chi q tj₁; let α₂ := chi q tj₂; let α₃ := chi q tj₃
  let fA0 := (α₁ * α₂) • (1 : FreeAlgebra K (Fin 5)) + α₃ • fK
  let fB0 := (α₂ * α₃) • (1 : FreeAlgebra K (Fin 5)) + α₁ • fK
  let fC0 := (α₁ * α₃) • (1 : FreeAlgebra K (Fin 5)) + α₂ • fK
  let fOm := (q : K) • (fA0 * A) + (q : K)⁻¹ • (fB0 * B) + (q : K) • (fC0 * D) -
    ((q : K) ^ 2) • (A * A) - (((q : K) ^ 2)⁻¹) • (B * B) - ((q : K) ^ 2) • (D * D) -
    (q : K) • (A * B * D)
  let fOmVal := (α₁ ^ 2 + α₂ ^ 2 + α₃ ^ 2 - T q ^ 2) • (1 : FreeAlgebra K (Fin 5)) +
    fK * fK + (α₁ * α₂ * α₃) • fK
  { fK * A - A * fK,
    fK * B - B * fK,
    fK * D - D * fK,
    fK * Dp - Dp * fK,
    A + (Delta q)⁻¹ • qComm q B D - (T q)⁻¹ • fA0,
    B + (Delta q)⁻¹ • qComm q D A - (T q)⁻¹ • fB0,
    D + (Delta q)⁻¹ • qComm q A B - (T q)⁻¹ • fC0,
    Dp + (Delta q)⁻¹ • qComm q B A - (T q)⁻¹ • fC0,
    fOm - fOmVal,
    Polynomial.aeval fK (splitPoly (totalSpins tj₁ tj₂ tj₃) (chi q)),
    Polynomial.aeval A (splitPoly (couple tj₁ tj₂) (chi q)),
    Polynomial.aeval B (splitPoly (couple tj₂ tj₃) (chi q)),
    Polynomial.aeval D (splitPoly (couple tj₁ tj₃) (chi q)),
    Polynomial.aeval Dp (splitPoly (couple tj₁ tj₃) (chi q)),
    Polynomial.aeval (fK - A) (splitPoly (awDiffSet q tj₁ tj₂ tj₃) id),
    Polynomial.aeval (fK - B) (splitPoly (awDiffSet q tj₂ tj₃ tj₁) id),
    Polynomial.aeval (fK - D) (splitPoly (awDiffSet q tj₁ tj₃ tj₂) id),
    Polynomial.aeval (fK - Dp) (splitPoly (awDiffSet q tj₁ tj₃ tj₂) id) }

/-- Literal Definition 4.1 full quotient algebra. -/
abbrev AWFull (q : Kˣ) (tj₁ tj₂ tj₃ : ℕ) :=
  FreeAlgebra K (Fin 5) ⧸ (TwoSidedIdeal.span (relSetAWFull K q tj₁ tj₂ tj₃)).asIdeal

noncomputable def mkAWFull (q : Kˣ) (tj₁ tj₂ tj₃ : ℕ) :
    FreeAlgebra K (Fin 5) →ₐ[K] AWFull K q tj₁ tj₂ tj₃ :=
  Ideal.Quotient.mkₐ K (TwoSidedIdeal.span (relSetAWFull K q tj₁ tj₂ tj₃)).asIdeal

noncomputable def awfA (q : Kˣ) (tj₁ tj₂ tj₃ : ℕ) : AWFull K q tj₁ tj₂ tj₃ :=
  mkAWFull K q tj₁ tj₂ tj₃ (awfGenA K)
noncomputable def awfB (q : Kˣ) (tj₁ tj₂ tj₃ : ℕ) : AWFull K q tj₁ tj₂ tj₃ :=
  mkAWFull K q tj₁ tj₂ tj₃ (awfGenB K)
noncomputable def awfD (q : Kˣ) (tj₁ tj₂ tj₃ : ℕ) : AWFull K q tj₁ tj₂ tj₃ :=
  mkAWFull K q tj₁ tj₂ tj₃ (awfGenD K)
noncomputable def awfDp (q : Kˣ) (tj₁ tj₂ tj₃ : ℕ) : AWFull K q tj₁ tj₂ tj₃ :=
  mkAWFull K q tj₁ tj₂ tj₃ (awfGenDp K)
noncomputable def awfK (q : Kˣ) (tj₁ tj₂ tj₃ : ℕ) : AWFull K q tj₁ tj₂ tj₃ :=
  mkAWFull K q tj₁ tj₂ tj₃ (awfGenK K)

end LiteralPresentations

section QuantumMatrices

variable {K : Type*} [Field K]

/-- Diagonal entry `β_j` of `awBmat` at doubled intermediate spin `j`. -/
def awDiagB (q : Kˣ) (tj₁ tj₂ tj₃ tk j : ℕ) : K :=
  if j = 0 then chi q tj₁ * chi q tj₃ / T q
  else (awC0 q tj₁ tj₂ tj₃ tk * chi q j - T q * awB0 q tj₁ tj₂ tj₃ tk) /
    (chi q j ^ 2 - T q ^ 2)

/-- Four-factor quadratic polynomial in `μ(M)` for the pair `(a, b)`. -/
def awP4 (q : Kˣ) (a b : ℕ) (M : ℤ) : K :=
  (mu q ((a : ℤ) + b + 2) - mu q M) * (mu q M - mu q ((a : ℤ) - b))

/-- Numerator of `awRho` evaluated at integer midpoint `M`. -/
def awRhoNum (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) (M : ℤ) : K :=
  awP4 q tj₁ tj₂ M * awP4 q tj₃ tk M

/-- Subdiagonal entry `ρ_j` of `awBmat` for the edge `j → j + 2`. -/
def awRho (q : Kˣ) (tj₁ tj₂ tj₃ tk j : ℕ) : K :=
  awRhoNum q tj₁ tj₂ tj₃ tk ((j : ℤ) + 2) /
    (qBr q (j + 2) ^ 2 * qBr q (j + 1) * qBr q (j + 3))

/-- Explicit diagonal matrix `A` on sector `(tj₁, tj₂, tj₃, tk)`. -/
def awAmat (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) :
    Matrix (Fin (blockDim tj₁ tj₂ tj₃ tk)) (Fin (blockDim tj₁ tj₂ tj₃ tk)) K :=
  Matrix.diagonal fun i => chi q (lowA tj₁ tj₂ tj₃ tk + 2 * i.val)

/-- Explicit tridiagonal matrix `B` on sector `(tj₁, tj₂, tj₃, tk)`. -/
def awBmat (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) :
    Matrix (Fin (blockDim tj₁ tj₂ tj₃ tk)) (Fin (blockDim tj₁ tj₂ tj₃ tk)) K :=
  tridiagMatrix
    (fun i => awDiagB q tj₁ tj₂ tj₃ tk (lowA tj₁ tj₂ tj₃ tk + 2 * i))
    (fun _ => 1)
    (fun i => awRho q tj₁ tj₂ tj₃ tk (lowA tj₁ tj₂ tj₃ tk + 2 * i))

/-- Explicit matrix `D = (c_0 / T) • 1 - [A, B]_q / Δ` on sector `(tj₁, tj₂, tj₃, tk)`. -/
def awDmat (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) :
    Matrix (Fin (blockDim tj₁ tj₂ tj₃ tk)) (Fin (blockDim tj₁ tj₂ tj₃ tk)) K :=
  (awC0 q tj₁ tj₂ tj₃ tk / T q) • 1 -
    (Delta q)⁻¹ • qComm q (awAmat q tj₁ tj₂ tj₃ tk) (awBmat q tj₁ tj₂ tj₃ tk)

/-- Explicit matrix `D' = (c_0 / T) • 1 - [B, A]_q / Δ` on sector `(tj₁, tj₂, tj₃, tk)`. -/
def awDpmat (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) :
    Matrix (Fin (blockDim tj₁ tj₂ tj₃ tk)) (Fin (blockDim tj₁ tj₂ tj₃ tk)) K :=
  (awC0 q tj₁ tj₂ tj₃ tk / T q) • 1 -
    (Delta q)⁻¹ • qComm q (awBmat q tj₁ tj₂ tj₃ tk) (awAmat q tj₁ tj₂ tj₃ tk)

end QuantumMatrices

/-- The indeterminate `q = X` as a unit in the rational function field `RatFunc ℂ`. -/
noncomputable def qRF : (RatFunc ℂ)ˣ :=
  Units.mk0 (algebraMap ℂ[X] (RatFunc ℂ) Polynomial.X)
    (RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero)

/-- Embed a real `q > 1` as a unit in `ℂˣ`. -/
noncomputable def realUnits {q : ℝ} (hq : 1 < q) : ℂˣ :=
  Units.mk0 (q : ℂ) (Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_trans zero_lt_one hq)))

/-! ## Classical Racah Quotient, Matrices, and Pell Sequence -/

/-- Classical `su(2)` Casimir eigenvalue `j(j+1)` in doubled-spin units `tj = 2j`. -/
noncomputable def clEig (tj : ℕ) : ℂ := ((tj : ℂ) * ((tj : ℂ) + 2)) / 4

/-- Joint-difference eigenvalue set `M_{abc}` of equation (5) in CPV (`arXiv:1905.06346`). -/
noncomputable def clDiffSet (a b c : ℕ) : Finset ℂ :=
  (admissiblePairs a b c).image (fun p => clEig p.2 - clEig p.1)

/-- Free-algebra generators `A, B, C` of the universal Racah presentation. -/
noncomputable def rGenA : FreeAlgebra ℂ (Fin 3) := FreeAlgebra.ι ℂ 0
noncomputable def rGenB : FreeAlgebra ℂ (Fin 3) := FreeAlgebra.ι ℂ 1
noncomputable def rGenC : FreeAlgebra ℂ (Fin 3) := FreeAlgebra.ι ℂ 2

/-- Ring commutator `[x, y] = x * y - y * x`. -/
def ringComm {R : Type*} [Ring R] (x y : R) : R := x * y - y * x

/-- Literal defining relations of Conjecture 2.1. -/
noncomputable def relSetRacah (tj₁ tj₂ tj₃ : ℕ) : Set (FreeAlgebra ℂ (Fin 3)) :=
  let α₁ := clEig tj₁
  let α₂ := clEig tj₂
  let α₃ := clEig tj₃
  let σ := α₁ + α₂ + α₃
  let fD := rGenC + σ • (1 : FreeAlgebra ℂ (Fin 3)) - rGenA - rGenB
  { rGenC * rGenA - rGenA * rGenC,
    rGenC * rGenB - rGenB * rGenC,
    ringComm rGenA (ringComm rGenB rGenA) -
      ((-2 : ℂ) • (rGenA * rGenA) - (2 : ℂ) • (rGenA * rGenB + rGenB * rGenA) +
        (2 : ℂ) • ((σ • (1 : FreeAlgebra ℂ (Fin 3)) + rGenC) * rGenA) +
        (2 * (α₁ - α₂)) • (α₃ • (1 : FreeAlgebra ℂ (Fin 3)) - rGenC)),
    ringComm rGenB (ringComm rGenA rGenB) -
      ((-2 : ℂ) • (rGenB * rGenB) - (2 : ℂ) • (rGenA * rGenB + rGenB * rGenA) +
        (2 : ℂ) • ((σ • (1 : FreeAlgebra ℂ (Fin 3)) + rGenC) * rGenB) +
        (2 * (α₃ - α₂)) • (α₁ • (1 : FreeAlgebra ℂ (Fin 3)) - rGenC)),
    Polynomial.aeval rGenC (splitPoly (totalSpins tj₁ tj₂ tj₃) clEig),
    Polynomial.aeval rGenA (splitPoly (couple tj₁ tj₂) clEig),
    Polynomial.aeval rGenB (splitPoly (couple tj₂ tj₃) clEig),
    Polynomial.aeval fD (splitPoly (couple tj₁ tj₃) clEig),
    Polynomial.aeval (rGenC - rGenA) (splitPoly (clDiffSet tj₁ tj₂ tj₃) id),
    Polynomial.aeval (rGenC - rGenB) (splitPoly (clDiffSet tj₂ tj₃ tj₁) id),
    Polynomial.aeval (rGenA + rGenB - σ • (1 : FreeAlgebra ℂ (Fin 3)))
      (splitPoly (clDiffSet tj₁ tj₃ tj₂) id) }

/-- The literal Conjecture 2.1 quotient algebra. -/
abbrev RacahQuotient (tj₁ tj₂ tj₃ : ℕ) :=
  FreeAlgebra ℂ (Fin 3) ⧸ (TwoSidedIdeal.span (relSetRacah tj₁ tj₂ tj₃)).asIdeal

noncomputable def mkRacah (tj₁ tj₂ tj₃ : ℕ) :
    FreeAlgebra ℂ (Fin 3) →ₐ[ℂ] RacahQuotient tj₁ tj₂ tj₃ :=
  Ideal.Quotient.mkₐ ℂ (TwoSidedIdeal.span (relSetRacah tj₁ tj₂ tj₃)).asIdeal

noncomputable def rqA (tj₁ tj₂ tj₃ : ℕ) : RacahQuotient tj₁ tj₂ tj₃ := mkRacah tj₁ tj₂ tj₃ rGenA
noncomputable def rqB (tj₁ tj₂ tj₃ : ℕ) : RacahQuotient tj₁ tj₂ tj₃ := mkRacah tj₁ tj₂ tj₃ rGenB
noncomputable def rqC (tj₁ tj₂ tj₃ : ℕ) : RacahQuotient tj₁ tj₂ tj₃ := mkRacah tj₁ tj₂ tj₃ rGenC

/-- Total-spin-`s` block of the equal-spin classical Racah quotient (`C = s(s+1)`). -/
abbrev RacahBlock (s : ℕ) :=
  RacahQuotient (2 * s) (2 * s) (2 * s) ⧸
    (TwoSidedIdeal.span ({rqC (2 * s) (2 * s) (2 * s) - clEig (2 * s) • 1} :
      Set (RacahQuotient (2 * s) (2 * s) (2 * s)))).asIdeal

noncomputable def mkRacahBlock (s : ℕ) :
    RacahQuotient (2 * s) (2 * s) (2 * s) →ₐ[ℂ] RacahBlock s :=
  Ideal.Quotient.mkₐ ℂ
    (TwoSidedIdeal.span ({rqC (2 * s) (2 * s) (2 * s) - clEig (2 * s) • 1} :
      Set (RacahQuotient (2 * s) (2 * s) (2 * s)))).asIdeal

noncomputable def rbA (s : ℕ) : RacahBlock s := mkRacahBlock s (rqA (2 * s) (2 * s) (2 * s))
noncomputable def rbB (s : ℕ) : RacahBlock s := mkRacahBlock s (rqB (2 * s) (2 * s) (2 * s))
noncomputable def rbC (s : ℕ) : RacahBlock s := mkRacahBlock s (rqC (2 * s) (2 * s) (2 * s))

/-- Diagonal entry of the classical Racah matrix `B` at doubled intermediate spin `j`. -/
noncomputable def clDiagB (tj₁ tj₂ tj₃ tk j : ℕ) : ℂ :=
  if j = 0 then clEig tj₁ + clEig tj₃
  else (clEig tj₁ + clEig tj₂ + clEig tj₃ + clEig tk - clEig j) / 2 +
    (clEig tj₁ - clEig tj₂) * (clEig tj₃ - clEig tk) / (2 * clEig j)

/-- Numerator of `clRho` evaluated at midpoint `M : ℂ`. -/
noncomputable def clRhoNum (tj₁ tj₂ tj₃ tk : ℕ) (M : ℂ) : ℂ :=
  ((tj₁ : ℂ) + tj₂ + 2 + M) / 2 * (((tj₁ : ℂ) + tj₂ + 2 - M) / 2) *
  ((M + tj₁ - tj₂) / 2) * ((M - tj₁ + tj₂) / 2) *
  (((tj₃ : ℂ) + tk + 2 + M) / 2) * (((tj₃ : ℂ) + tk + 2 - M) / 2) *
  ((M + tj₃ - tk) / 2) * ((M - tj₃ + tk) / 2)

/-- Subdiagonal entry `ρ_cl(j)` of the classical Racah matrix `B` for the edge `j → j + 2`. -/
noncomputable def clRho (tj₁ tj₂ tj₃ tk j : ℕ) : ℂ :=
  let M : ℂ := (j : ℂ) + 2
  clRhoNum tj₁ tj₂ tj₃ tk M / (M ^ 2 * (M - 1) * (M + 1))

/-- Explicit diagonal matrix `A_cl` on sector `(tj₁, tj₂, tj₃, tk)`. -/
noncomputable def clAmat (tj₁ tj₂ tj₃ tk : ℕ) :
    Matrix (Fin (blockDim tj₁ tj₂ tj₃ tk)) (Fin (blockDim tj₁ tj₂ tj₃ tk)) ℂ :=
  Matrix.diagonal fun i => clEig (lowA tj₁ tj₂ tj₃ tk + 2 * i.val)

/-- Explicit tridiagonal matrix `B_cl` on sector `(tj₁, tj₂, tj₃, tk)`. -/
noncomputable def clBmat (tj₁ tj₂ tj₃ tk : ℕ) :
    Matrix (Fin (blockDim tj₁ tj₂ tj₃ tk)) (Fin (blockDim tj₁ tj₂ tj₃ tk)) ℂ :=
  tridiagMatrix
    (fun i => clDiagB tj₁ tj₂ tj₃ tk (lowA tj₁ tj₂ tj₃ tk + 2 * i))
    (fun _ => 1)
    (fun i => clRho tj₁ tj₂ tj₃ tk (lowA tj₁ tj₂ tj₃ tk + 2 * i))

/-- Pell recurrence `(X_k, Y_k)` giving `(2 + √3)^(2k + 1) = X_k + Y_k √3`. -/
def pellPair : ℕ → ℕ × ℕ
  | 0 => (2, 1)
  | k + 1 =>
    let p := pellPair k
    (7 * p.1 + 12 * p.2, 4 * p.1 + 7 * p.2)

/-- Equal spin `s_k = (X_k - 2) / 4` of the `k`-th member (`n = 2k + 1`). -/
def pellSpin (k : ℕ) : ℕ := ((pellPair k).1 - 2) / 4

/-- Intermediate spin `x_k = (Y_k - 1) / 2` of the `k`-th member (`n = 2k + 1`). -/
def pellInter (k : ℕ) : ℕ := ((pellPair k).2 - 1) / 2

end CrampeVinetZaimi

open CrampeVinetZaimi

/-- Theorem 1 (Generic presentations of Conjectures 4.1 and 4.2): over `RatFunc ℂ` at the
indeterminate `qRF`, and for every complex non-root of unity outside a finite exceptional set,
the unique canonical centralizer homomorphisms out of `AWFull` (Definition 4.1) and every
admissible block `AWBlock` (Definition 4.2) are bijective. -/
theorem theorem_1_generic_presentations (tj₁ tj₂ tj₃ : ℕ) :
    ((∃! φ : AWFull (RatFunc ℂ) qRF tj₁ tj₂ tj₃ →ₐ[RatFunc ℂ]
        ∀ k : totalSpins tj₁ tj₂ tj₃,
          Matrix (Fin (blockDim tj₁ tj₂ tj₃ k.val)) (Fin (blockDim tj₁ tj₂ tj₃ k.val)) (RatFunc ℂ),
        φ (awfA (RatFunc ℂ) qRF tj₁ tj₂ tj₃) = (fun k : totalSpins tj₁ tj₂ tj₃ => awAmat qRF tj₁ tj₂ tj₃ k.val) ∧
        φ (awfB (RatFunc ℂ) qRF tj₁ tj₂ tj₃) = (fun k : totalSpins tj₁ tj₂ tj₃ => awBmat qRF tj₁ tj₂ tj₃ k.val) ∧
        φ (awfD (RatFunc ℂ) qRF tj₁ tj₂ tj₃) = (fun k : totalSpins tj₁ tj₂ tj₃ => awDmat qRF tj₁ tj₂ tj₃ k.val) ∧
        φ (awfDp (RatFunc ℂ) qRF tj₁ tj₂ tj₃) = (fun k : totalSpins tj₁ tj₂ tj₃ => awDpmat qRF tj₁ tj₂ tj₃ k.val) ∧
        φ (awfK (RatFunc ℂ) qRF tj₁ tj₂ tj₃) = (fun k : totalSpins tj₁ tj₂ tj₃ => chi qRF k.val • (1 : Matrix _ _ (RatFunc ℂ))) ∧
        Function.Bijective φ) ∧
      (∀ tk ∈ totalSpins tj₁ tj₂ tj₃,
        ∃! ψ : AWBlock (RatFunc ℂ) qRF tj₁ tj₂ tj₃ tk →ₐ[RatFunc ℂ]
          Matrix (Fin (blockDim tj₁ tj₂ tj₃ tk)) (Fin (blockDim tj₁ tj₂ tj₃ tk)) (RatFunc ℂ),
          ψ (awbA (RatFunc ℂ) qRF tj₁ tj₂ tj₃ tk) = awAmat qRF tj₁ tj₂ tj₃ tk ∧
          ψ (awbB (RatFunc ℂ) qRF tj₁ tj₂ tj₃ tk) = awBmat qRF tj₁ tj₂ tj₃ tk ∧
          ψ (awbD (RatFunc ℂ) qRF tj₁ tj₂ tj₃ tk) = awDmat qRF tj₁ tj₂ tj₃ tk ∧
          ψ (awbDp (RatFunc ℂ) qRF tj₁ tj₂ tj₃ tk) = awDpmat qRF tj₁ tj₂ tj₃ tk ∧
          Function.Bijective ψ)) ∧
    (∃ bad : Finset ℂ, ∀ q : ℂˣ, NotRootOfUnity q → (q : ℂ) ∉ bad →
      (∃! φ : AWFull ℂ q tj₁ tj₂ tj₃ →ₐ[ℂ]
        ∀ k : totalSpins tj₁ tj₂ tj₃,
          Matrix (Fin (blockDim tj₁ tj₂ tj₃ k.val)) (Fin (blockDim tj₁ tj₂ tj₃ k.val)) ℂ,
        φ (awfA ℂ q tj₁ tj₂ tj₃) = (fun k : totalSpins tj₁ tj₂ tj₃ => awAmat q tj₁ tj₂ tj₃ k.val) ∧
        φ (awfB ℂ q tj₁ tj₂ tj₃) = (fun k : totalSpins tj₁ tj₂ tj₃ => awBmat q tj₁ tj₂ tj₃ k.val) ∧
        φ (awfD ℂ q tj₁ tj₂ tj₃) = (fun k : totalSpins tj₁ tj₂ tj₃ => awDmat q tj₁ tj₂ tj₃ k.val) ∧
        φ (awfDp ℂ q tj₁ tj₂ tj₃) = (fun k : totalSpins tj₁ tj₂ tj₃ => awDpmat q tj₁ tj₂ tj₃ k.val) ∧
        φ (awfK ℂ q tj₁ tj₂ tj₃) = (fun k : totalSpins tj₁ tj₂ tj₃ => chi q k.val • (1 : Matrix _ _ ℂ)) ∧
        Function.Bijective φ) ∧
      (∀ tk ∈ totalSpins tj₁ tj₂ tj₃,
        ∃! ψ : AWBlock ℂ q tj₁ tj₂ tj₃ tk →ₐ[ℂ]
          Matrix (Fin (blockDim tj₁ tj₂ tj₃ tk)) (Fin (blockDim tj₁ tj₂ tj₃ tk)) ℂ,
          ψ (awbA ℂ q tj₁ tj₂ tj₃ tk) = awAmat q tj₁ tj₂ tj₃ tk ∧
          ψ (awbB ℂ q tj₁ tj₂ tj₃ tk) = awBmat q tj₁ tj₂ tj₃ tk ∧
          ψ (awbD ℂ q tj₁ tj₂ tj₃ tk) = awDmat q tj₁ tj₂ tj₃ tk ∧
          ψ (awbDp ℂ q tj₁ tj₂ tj₃ tk) = awDpmat q tj₁ tj₂ tj₃ tk ∧
          Function.Bijective ψ)) := by
  sorry

/-- Theorem 2 (Infinite-family disproof of quantum Conjecture 4.2 at real `q > 1`): for every
`m >= 3`, there exists `q > 1` such that for `tj = 2m + 1`, the equal-spin Definition 4.2 block
has `blockDim = 2m + 2`, admits a 1D character sending `A` to `chi q (2m + 2)`, its unique
canonical centralizer map is surjective but NOT injective, and `(2m + 2)^2 < finrank`. -/
theorem theorem_2_quantum_conjecture_4_2_disproof (m : ℕ) (hm : 3 ≤ m) :
    ∃ (q : ℝ) (hq : 1 < q),
      let qU := realUnits hq
      let tj := 2 * m + 1
      blockDim tj tj tj tj = 2 * m + 2 ∧
      (∃ χ : AWBlock ℂ qU tj tj tj tj →ₐ[ℂ] ℂ, χ (awbA ℂ qU tj tj tj tj) = chi qU (2 * m + 2)) ∧
      (∃! φ : AWBlock ℂ qU tj tj tj tj →ₐ[ℂ]
        Matrix (Fin (blockDim tj tj tj tj)) (Fin (blockDim tj tj tj tj)) ℂ,
        φ (awbA ℂ qU tj tj tj tj) = awAmat qU tj tj tj tj ∧
        φ (awbB ℂ qU tj tj tj tj) = awBmat qU tj tj tj tj ∧
        φ (awbD ℂ qU tj tj tj tj) = awDmat qU tj tj tj tj ∧
        φ (awbDp ℂ qU tj tj tj tj) = awDpmat qU tj tj tj tj ∧
        Function.Surjective φ ∧
        ¬ Function.Injective φ) ∧
      (2 * m + 2) ^ 2 < Module.finrank ℂ (AWBlock ℂ qU tj tj tj tj) := by
  sorry

/-- Theorem 3 (Infinite Pell-family disproof of classical Racah Conjecture 2.1): for every odd
`n >= 3`, `(4s + 2) + (2x + 1) sqrt(3) = (2 + sqrt(3))^n` produces positive integers `(s, x)`
starting at `(6, 7)` for `n = 3`, at which both the canonical block map on `RacahBlock s` and
the canonical full map on `RacahQuotient (2s) (2s) (2s)` are surjective but NOT injective, and
`RacahBlock s` is finite-dimensional with `(2s + 1)^2 < finrank ℂ (RacahBlock s)`. -/
theorem theorem_3_classical_racah_conjecture_2_1_disproof (n : ℕ) (hn3 : 3 ≤ n) (hodd : n % 2 = 1) :
    let k := (n - 1) / 2
    let s := pellSpin k
    let x := pellInter k
    0 < s ∧ 0 < x ∧
    (4 * (s : ℝ) + 2) + (2 * (x : ℝ) + 1) * Real.sqrt 3 = (2 + Real.sqrt 3) ^ n ∧
    3 * x * (x + 1) = 4 * s * (s + 1) ∧
    blockDim (2 * s) (2 * s) (2 * s) (2 * s) = 2 * s + 1 ∧
    (∃! φb : RacahBlock s →ₐ[ℂ]
      Matrix (Fin (blockDim (2 * s) (2 * s) (2 * s) (2 * s)))
        (Fin (blockDim (2 * s) (2 * s) (2 * s) (2 * s))) ℂ,
      φb (rbA s) = clAmat (2 * s) (2 * s) (2 * s) (2 * s) ∧
      φb (rbB s) = clBmat (2 * s) (2 * s) (2 * s) (2 * s) ∧
      φb (rbC s) = clEig (2 * s) • 1 ∧
      Function.Surjective φb ∧
      ¬ Function.Injective φb) ∧
    (∃! φf : RacahQuotient (2 * s) (2 * s) (2 * s) →ₐ[ℂ]
      ∀ j : totalSpins (2 * s) (2 * s) (2 * s),
        Matrix (Fin (blockDim (2 * s) (2 * s) (2 * s) j.val))
          (Fin (blockDim (2 * s) (2 * s) (2 * s) j.val)) ℂ,
      φf (rqA (2 * s) (2 * s) (2 * s)) = (fun j : totalSpins (2 * s) (2 * s) (2 * s) => clAmat (2 * s) (2 * s) (2 * s) j.val) ∧
      φf (rqB (2 * s) (2 * s) (2 * s)) = (fun j : totalSpins (2 * s) (2 * s) (2 * s) => clBmat (2 * s) (2 * s) (2 * s) j.val) ∧
      φf (rqC (2 * s) (2 * s) (2 * s)) = (fun j : totalSpins (2 * s) (2 * s) (2 * s) => clEig j.val • (1 : Matrix _ _ ℂ)) ∧
      Function.Surjective φf ∧
      ¬ Function.Injective φf) ∧
    Module.Finite ℂ (RacahBlock s) ∧
    (2 * s + 1) ^ 2 < Module.finrank ℂ (RacahBlock s) := by
  sorry

/-- Theorem 4 Part 1 (Exact Casimir repair at all non-roots of unity): over any field `K`, for
every non-root of unity `q : Kˣ` and every admissible `(tj₁, tj₂, tj₃, tk)`, adjoining the
Casimir relation `(4.17)` to Definition 4.2 gives a unique canonical centralizer homomorphism
`AWBlockRepaired K q tj₁ tj₂ tj₃ tk →ₐ[K] Mat_{d_k}(K)` which is bijective. -/
theorem theorem_4_exact_casimir_repair {K : Type*} [Field K] {q : Kˣ} (hq : NotRootOfUnity q)
    (tj₁ tj₂ tj₃ tk : ℕ) (hk : tk ∈ totalSpins tj₁ tj₂ tj₃) :
    ∃! φ : AWBlockRepaired K q tj₁ tj₂ tj₃ tk →ₐ[K]
      Matrix (Fin (blockDim tj₁ tj₂ tj₃ tk)) (Fin (blockDim tj₁ tj₂ tj₃ tk)) K,
      φ (awrA K q tj₁ tj₂ tj₃ tk) = awAmat q tj₁ tj₂ tj₃ tk ∧
      φ (awrB K q tj₁ tj₂ tj₃ tk) = awBmat q tj₁ tj₂ tj₃ tk ∧
      φ (awrD K q tj₁ tj₂ tj₃ tk) = awDmat q tj₁ tj₂ tj₃ tk ∧
      φ (awrDp K q tj₁ tj₂ tj₃ tk) = awDpmat q tj₁ tj₂ tj₃ tk ∧
      Function.Bijective φ := by
  sorry

/-- Theorem 4 Part 2 (Explicit `j = 7/2` separation of Conjecture 4.1 vs Conjecture 4.2): there
exists `q ∈ (6531/5000, 130621/100000)` at which, for three spin-`7/2` factors (`tj = 7`),
Definition 4.1 (`AWFull`) is bijective, Definition 4.2 (`AWBlock`) fails injectivity with a 1D
character exhibiting explicit Casimir discrepancy `χ(Ω) ≠ Ω_val` and `64 < finrank`, and the
Casimir-repaired block (`AWBlockRepaired`) is bijective. -/
theorem theorem_4_separation_conjecture_4_1_vs_4_2 :
    ∃ (q : ℝ) (hq : 1 < q),
      let qU := realUnits hq
      (6531 / 5000 : ℝ) < q ∧ q < (130621 / 100000 : ℝ) ∧
      (∃ χ : AWBlock ℂ qU 7 7 7 7 →ₐ[ℂ] ℂ,
        χ (awbA ℂ qU 7 7 7 7) = chi qU 8 ∧
        χ (awOmega qU
            (awA0 qU 7 7 7 7) (awB0 qU 7 7 7 7) (awC0 qU 7 7 7 7)
            (awbA ℂ qU 7 7 7 7) (awbB ℂ qU 7 7 7 7) (awbD ℂ qU 7 7 7 7)) ≠
          awOmegaVal qU 7 7 7 7) ∧
      (∃! φf : AWFull ℂ qU 7 7 7 →ₐ[ℂ]
        ∀ k : totalSpins 7 7 7,
          Matrix (Fin (blockDim 7 7 7 k.val)) (Fin (blockDim 7 7 7 k.val)) ℂ,
        φf (awfA ℂ qU 7 7 7) = (fun k : totalSpins 7 7 7 => awAmat qU 7 7 7 k.val) ∧
        φf (awfB ℂ qU 7 7 7) = (fun k : totalSpins 7 7 7 => awBmat qU 7 7 7 k.val) ∧
        φf (awfD ℂ qU 7 7 7) = (fun k : totalSpins 7 7 7 => awDmat qU 7 7 7 k.val) ∧
        φf (awfDp ℂ qU 7 7 7) = (fun k : totalSpins 7 7 7 => awDpmat qU 7 7 7 k.val) ∧
        φf (awfK ℂ qU 7 7 7) = (fun k : totalSpins 7 7 7 => chi qU k.val • (1 : Matrix _ _ ℂ)) ∧
        Function.Bijective φf) ∧
      (∃! φb : AWBlock ℂ qU 7 7 7 7 →ₐ[ℂ]
        Matrix (Fin (blockDim 7 7 7 7)) (Fin (blockDim 7 7 7 7)) ℂ,
        φb (awbA ℂ qU 7 7 7 7) = awAmat qU 7 7 7 7 ∧
        φb (awbB ℂ qU 7 7 7 7) = awBmat qU 7 7 7 7 ∧
        φb (awbD ℂ qU 7 7 7 7) = awDmat qU 7 7 7 7 ∧
        φb (awbDp ℂ qU 7 7 7 7) = awDpmat qU 7 7 7 7 ∧
        ¬ Function.Injective φb) ∧
      64 < Module.finrank ℂ (AWBlock ℂ qU 7 7 7 7) ∧
      (∃! φr : AWBlockRepaired ℂ qU 7 7 7 7 →ₐ[ℂ]
        Matrix (Fin (blockDim 7 7 7 7)) (Fin (blockDim 7 7 7 7)) ℂ,
        φr (awrA ℂ qU 7 7 7 7) = awAmat qU 7 7 7 7 ∧
        φr (awrB ℂ qU 7 7 7 7) = awBmat qU 7 7 7 7 ∧
        φr (awrD ℂ qU 7 7 7 7) = awDmat qU 7 7 7 7 ∧
        φr (awrDp ℂ qU 7 7 7 7) = awDpmat qU 7 7 7 7 ∧
        Function.Bijective φr) := by
  sorry
