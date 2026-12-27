module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-!
# A single quadratic relation presents the threefold equal-spin osp(1|2) centralizer

This challenge module specifies the concrete threefold bosonic `osp(1|2)` centralizer
`C_n = End_{osp(1|2)}(V_n^{⊗ 3})`, the tensor Bannai-Ito generator matrices
`tensorXMat, tensorYMat, tensorZMat, tensorOmegaMat`, the 13-relation spectral quotient `D_n`
of Crampe-Frappat-Vinet Conjecture 4.1 (`arXiv:1906.03936v1`), and the single central
quadratic Casimir relator `F_n`, then states Theorems 1 and 2 and the smallest counterexample
witness `n = 7` from [the manuscript](https://doi.org/10.5281/zenodo.25009459).
-/

@[expose] public section

set_option warn.sorry false

open scoped Kronecker
open Matrix Polynomial

namespace CrampeFrappatVinet

/-- Dimension `q = 2n + 1` of the bosonic irreducible `V_n`. -/
def qVal (n : ℕ) : ℕ := 2 * n + 1

/-- Lower intermediate doubled-spin bound `L(s) = |s - n|`. -/
def LIdx (n s : ℕ) : ℕ := if s ≤ n then n - s else s - n

/-- Upper intermediate doubled-spin bound `U(s) = min(s + n, 2n)`. -/
def UIdx (n s : ℕ) : ℕ := min (s + n) (2 * n)

/-- Integer intermediate Casimir eigenvalue `x_r = (1 - (-1)^r (2r + 1)) / 2`. -/
def xInt (r : ℕ) : ℤ := if Even r then -(r : ℤ) else (r : ℤ) + 1

/-- Complex intermediate Casimir eigenvalue `x_r`. -/
def xVal (r : ℕ) : ℂ := (xInt r : ℂ)

/-- The shifted spectral polynomial (52) for `X, Y, Z`: `∏_{k=-n}^{n} (T - 2k)`. -/
noncomputable def specPolyX (n : ℕ) : ℂ[X] :=
  ∏ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (X - C ((2 * k : ℤ) : ℂ))

/-- Signed odd multiplier `m_s` in `t_s = q * m_s`. -/
def tMult (n s : ℕ) : ℤ :=
  if Even (3 * n - s) then (n : ℤ) + (s : ℤ) + 1 else (n : ℤ) - (s : ℤ)

/-- Integer final Casimir parameter `t_s = (q/2)(q + (-1)^{3n-s}(2s+1))`. -/
def tInt (n s : ℕ) : ℤ := ((2 * n + 1 : ℕ) : ℤ) * tMult n s

/-- Complex final Casimir parameter `t_s`. -/
def tVal (n s : ℕ) : ℂ := (tInt n s : ℂ)

/-- Central spectral polynomial (53) for `ω`: `∏_{s=0}^{3n} (T + 1 - t_s)`. -/
noncomputable def specPolyW (n : ℕ) : ℂ[X] :=
  ∏ s ∈ Finset.range (3 * n + 1), (X - C (tVal n s - 1))

/-- The Bratteli edge set `M_n = { x_r - (t_s - 1) | 0 ≤ s ≤ 3n, L(s) ≤ r ≤ U(s) }`. -/
noncomputable def bratteliSet (n : ℕ) : Finset ℂ :=
  (Finset.range (3 * n + 1)).biUnion fun s =>
    (Finset.Icc (LIdx n s) (UIdx n s)).image fun r => xVal r - (tVal n s - 1)

/-- Bratteli-edge polynomial (54) for `X - ω, Y - ω, Z - ω`. -/
noncomputable def bratteliPoly (n : ℕ) : ℂ[X] :=
  ∏ μ ∈ bratteliSet n, (X - C μ)

/-- Explicit raising coefficients `p_{2a} = -a`, `p_{2a+1} = c - a` for highest weight `c`. -/
def raiseCoeff (c k : ℕ) : ℂ :=
  if k % 2 = 0 then -((k / 2 : ℕ) : ℂ) else (c : ℂ) - (((k - 1) / 2 : ℕ) : ℂ)

/-- Explicit `(2c+1) × (2c+1)` raising matrix `P` for `V_c^ε`. -/
def irredP (c : ℕ) : Matrix (Fin (2 * c + 1)) (Fin (2 * c + 1)) ℂ :=
  Matrix.of fun i j => if i.val + 1 = j.val then raiseCoeff c j.val else 0

/-- Explicit `(2c+1) × (2c+1)` lowering matrix `N` for `V_c^ε`. -/
def irredN (c : ℕ) : Matrix (Fin (2 * c + 1)) (Fin (2 * c + 1)) ℂ :=
  Matrix.of fun i j => if i.val = j.val + 1 then 1 else 0

/-- Explicit `(2c+1) × (2c+1)` grading matrix `R` for `V_c^ε`. -/
def irredR (c : ℕ) (ε : ℂ) : Matrix (Fin (2 * c + 1)) (Fin (2 * c + 1)) ℂ :=
  Matrix.diagonal fun i => ε * (-1 : ℂ) ^ i.val

/-- Explicit `(2c+1) × (2c+1)` Cartan matrix `H2 = 2H` for `V_c^ε`. -/
def irredH2 (c : ℕ) : Matrix (Fin (2 * c + 1)) (Fin (2 * c + 1)) ℂ :=
  Matrix.diagonal fun i => (c : ℂ) - (i.val : ℂ)

/-- Basis index type of `V_n^{⊗ 3}`: `((i, j), k)` with `i, j, k ∈ Fin (2n + 1)`. -/
abbrev TensorIdx3 (n : ℕ) := (Fin (2 * n + 1) × Fin (2 * n + 1)) × Fin (2 * n + 1)

/-- Pure two-site `osp(1|2)` representation matrices on `V_n ⊗ V_n`. -/
def rep12P (n : ℕ) :
    Matrix (Fin (2 * n + 1) × Fin (2 * n + 1)) (Fin (2 * n + 1) × Fin (2 * n + 1)) ℂ :=
  irredP n ⊗ₖ irredR n 1 + 1 ⊗ₖ irredP n

def rep12N (n : ℕ) :
    Matrix (Fin (2 * n + 1) × Fin (2 * n + 1)) (Fin (2 * n + 1) × Fin (2 * n + 1)) ℂ :=
  irredN n ⊗ₖ irredR n 1 + 1 ⊗ₖ irredN n

def rep12R (n : ℕ) :
    Matrix (Fin (2 * n + 1) × Fin (2 * n + 1)) (Fin (2 * n + 1) × Fin (2 * n + 1)) ℂ :=
  irredR n 1 ⊗ₖ irredR n 1

def rep12H2 (n : ℕ) :
    Matrix (Fin (2 * n + 1) × Fin (2 * n + 1)) (Fin (2 * n + 1) × Fin (2 * n + 1)) ℂ :=
  irredH2 n ⊗ₖ 1 + 1 ⊗ₖ irredH2 n

/-- Pure threefold diagonal `osp(1|2)` representation matrices on `V_n^{⊗ 3}`. -/
def rep123P (n : ℕ) : Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ :=
  rep12P n ⊗ₖ irredR n 1 + 1 ⊗ₖ irredP n

def rep123N (n : ℕ) : Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ :=
  rep12N n ⊗ₖ irredR n 1 + 1 ⊗ₖ irredN n

def rep123R (n : ℕ) : Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ :=
  rep12R n ⊗ₖ irredR n 1

def rep123H2 (n : ℕ) : Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ :=
  rep12H2 n ⊗ₖ 1 + 1 ⊗ₖ irredH2 n

/-- Pure tensor Bannai-Ito generator matrices `X, Y, Z, ω` on `V_n^{⊗ 3}`. -/
noncomputable def tensorXMat (n : ℕ) : Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ :=
  (1 / ((2 : ℕ) : ℂ)) •
    (1 - ((((2 : ℕ) : ℂ) • (rep12P n * rep12N n - rep12N n * rep12P n) + 1) * rep12R n) ⊗ₖ 1)

noncomputable def tensorYMat (n : ℕ) : Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ :=
  let sP2 := (1 ⊗ₖ irredP n) ⊗ₖ (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ)
  let sN2 := (1 ⊗ₖ irredN n) ⊗ₖ (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ)
  let sR2 := (1 ⊗ₖ irredR n 1) ⊗ₖ (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ)
  let sP3 := ((1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) ⊗ₖ 1) ⊗ₖ irredP n
  let sN3 := ((1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) ⊗ₖ 1) ⊗ₖ irredN n
  let sR3 := ((1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) ⊗ₖ 1) ⊗ₖ irredR n 1
  let P23 := sP2 * sR3 + sP3
  let N23 := sN2 * sR3 + sN3
  let R23 := sR2 * sR3
  (1 / ((2 : ℕ) : ℂ)) • (1 - (((2 : ℕ) : ℂ) • (P23 * N23 - N23 * P23) + 1) * R23)

noncomputable def tensorZMat (n : ℕ) : Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ :=
  let sP1 := (irredP n ⊗ₖ (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ)) ⊗ₖ 1
  let sN1 := (irredN n ⊗ₖ (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ)) ⊗ₖ 1
  let sR1 := (irredR n 1 ⊗ₖ (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ)) ⊗ₖ 1
  let sR2 := (1 ⊗ₖ irredR n 1) ⊗ₖ (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ)
  let sP3 := ((1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) ⊗ₖ 1) ⊗ₖ irredP n
  let sN3 := ((1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) ⊗ₖ 1) ⊗ₖ irredN n
  let sR3 := ((1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) ⊗ₖ 1) ⊗ₖ irredR n 1
  let P13 := sP1 * sR2 * sR3 + sP3
  let N13 := sN1 * sR2 * sR3 + sN3
  let R13 := sR1 * sR3
  (1 / ((2 : ℕ) : ℂ)) • (1 - (((2 : ℕ) : ℂ) • (P13 * N13 - N13 * P13) + 1) * R13)

noncomputable def tensorOmegaMat (n : ℕ) : Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ :=
  let c123 := (((2 : ℕ) : ℂ) • (rep123P n * rep123N n - rep123N n * rep123P n) + 1) * rep123R n
  (((2 * n + 1 : ℕ) : ℂ) / ((2 : ℕ) : ℂ)) • ((((2 * n + 1 : ℕ) : ℂ) • 1) + c123) - 1

/-- The threefold centralizer `C_n = End_{osp(1|2)}(V_n^{⊗ 3})` as the commuting subalgebra
of `Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ`. -/
def C_n (n : ℕ) : Subalgebra ℂ (Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ) where
  carrier := { T |
    T * rep123P n = rep123P n * T ∧
    T * rep123N n = rep123N n * T ∧
    T * rep123R n = rep123R n * T ∧
    T * rep123H2 n = rep123H2 n * T }
  mul_mem' := fun {A B} hA hB =>
    ⟨Eq.trans (mul_assoc A B (rep123P n)) (Eq.trans (congrArg (A * ·) hB.1)
      (Eq.trans (mul_assoc A (rep123P n) B).symm (Eq.trans (congrArg (· * B) hA.1)
        (mul_assoc (rep123P n) A B)))),
     Eq.trans (mul_assoc A B (rep123N n)) (Eq.trans (congrArg (A * ·) hB.2.1)
      (Eq.trans (mul_assoc A (rep123N n) B).symm (Eq.trans (congrArg (· * B) hA.2.1)
        (mul_assoc (rep123N n) A B)))),
     Eq.trans (mul_assoc A B (rep123R n)) (Eq.trans (congrArg (A * ·) hB.2.2.1)
      (Eq.trans (mul_assoc A (rep123R n) B).symm (Eq.trans (congrArg (· * B) hA.2.2.1)
        (mul_assoc (rep123R n) A B)))),
     Eq.trans (mul_assoc A B (rep123H2 n)) (Eq.trans (congrArg (A * ·) hB.2.2.2)
      (Eq.trans (mul_assoc A (rep123H2 n) B).symm (Eq.trans (congrArg (· * B) hA.2.2.2)
        (mul_assoc (rep123H2 n) A B))))⟩
  one_mem' :=
    ⟨Eq.trans (one_mul (rep123P n)) (mul_one (rep123P n)).symm,
     Eq.trans (one_mul (rep123N n)) (mul_one (rep123N n)).symm,
     Eq.trans (one_mul (rep123R n)) (mul_one (rep123R n)).symm,
     Eq.trans (one_mul (rep123H2 n)) (mul_one (rep123H2 n)).symm⟩
  add_mem' := fun {A B} hA hB =>
    ⟨Eq.trans (add_mul A B (rep123P n)) (Eq.trans (congrArg₂ (· + ·) hA.1 hB.1)
      (mul_add (rep123P n) A B).symm),
     Eq.trans (add_mul A B (rep123N n)) (Eq.trans (congrArg₂ (· + ·) hA.2.1 hB.2.1)
      (mul_add (rep123N n) A B).symm),
     Eq.trans (add_mul A B (rep123R n)) (Eq.trans (congrArg₂ (· + ·) hA.2.2.1 hB.2.2.1)
      (mul_add (rep123R n) A B).symm),
     Eq.trans (add_mul A B (rep123H2 n)) (Eq.trans (congrArg₂ (· + ·) hA.2.2.2 hB.2.2.2)
      (mul_add (rep123H2 n) A B).symm)⟩
  zero_mem' :=
    ⟨Eq.trans (zero_mul (rep123P n)) (mul_zero (rep123P n)).symm,
     Eq.trans (zero_mul (rep123N n)) (mul_zero (rep123N n)).symm,
     Eq.trans (zero_mul (rep123R n)) (mul_zero (rep123R n)).symm,
     Eq.trans (zero_mul (rep123H2 n)) (mul_zero (rep123H2 n)).symm⟩
  algebraMap_mem' := fun c =>
    ⟨Algebra.commutes c (rep123P n),
     Algebra.commutes c (rep123N n),
     Algebra.commutes c (rep123R n),
     Algebra.commutes c (rep123H2 n)⟩

/-- Free-algebra generators corresponding to `X, Y, Z, ω`. -/
abbrev fX : FreeAlgebra ℂ (Fin 4) := FreeAlgebra.ι ℂ (0 : Fin 4)
abbrev fY : FreeAlgebra ℂ (Fin 4) := FreeAlgebra.ι ℂ (1 : Fin 4)
abbrev fZ : FreeAlgebra ℂ (Fin 4) := FreeAlgebra.ι ℂ (2 : Fin 4)
abbrev fW : FreeAlgebra ℂ (Fin 4) := FreeAlgebra.ι ℂ (3 : Fin 4)

/-- The exact defining relation set of Conjecture 4.1 for `D_n`. -/
noncomputable def relSetD (n : ℕ) : Set (FreeAlgebra ℂ (Fin 4)) :=
  { fW * fX - fX * fW,
    fW * fY - fY * fW,
    fW * fZ - fZ * fW,
    fX * fY + fY * fX - (fX + fY + fZ + fW),
    fY * fZ + fZ * fY - (fY + fZ + fX + fW),
    fZ * fX + fX * fZ - (fZ + fX + fY + fW),
    Polynomial.aeval fX (specPolyX n),
    Polynomial.aeval fY (specPolyX n),
    Polynomial.aeval fZ (specPolyX n),
    Polynomial.aeval fW (specPolyW n),
    Polynomial.aeval (fX - fW) (bratteliPoly n),
    Polynomial.aeval (fY - fW) (bratteliPoly n),
    Polynomial.aeval (fZ - fW) (bratteliPoly n) }

/-- The two-sided defining ideal of `D_n`. -/
noncomputable def idealD (n : ℕ) : TwoSidedIdeal (FreeAlgebra ℂ (Fin 4)) :=
  TwoSidedIdeal.span (relSetD n)

/-- The literal Conjecture 4.1 spectral quotient algebra `D_n`. -/
abbrev D_n (n : ℕ) := FreeAlgebra ℂ (Fin 4) ⧸ (idealD n).asIdeal

/-- Canonical quotient map `FreeAlgebra ℂ (Fin 4) →ₐ[ℂ] D_n n`. -/
noncomputable def mkD (n : ℕ) : FreeAlgebra ℂ (Fin 4) →ₐ[ℂ] D_n n :=
  Ideal.Quotient.mkₐ ℂ (idealD n).asIdeal

/-- Generators `X, Y, Z, ω` of `D_n n`. -/
noncomputable def X_dn (n : ℕ) : D_n n := mkD n fX
noncomputable def Y_dn (n : ℕ) : D_n n := mkD n fY
noncomputable def Z_dn (n : ℕ) : D_n n := mkD n fZ
noncomputable def omega_dn (n : ℕ) : D_n n := mkD n fW

/-- Shifted generators `A, B, C, t`, quadratic element `K`, and central relator `F_n`. -/
noncomputable def A_dn (n : ℕ) : D_n n := X_dn n - (1 / ((2 : ℕ) : ℂ)) • (1 : D_n n)
noncomputable def B_dn (n : ℕ) : D_n n := Y_dn n - (1 / ((2 : ℕ) : ℂ)) • (1 : D_n n)
noncomputable def C_dn (n : ℕ) : D_n n := Z_dn n - (1 / ((2 : ℕ) : ℂ)) • (1 : D_n n)
noncomputable def t_dn (n : ℕ) : D_n n := omega_dn n + 1
noncomputable def K_dn (n : ℕ) : D_n n := A_dn n ^ 2 + B_dn n ^ 2 + C_dn n ^ 2

noncomputable def F_n (n : ℕ) : D_n n :=
  K_dn n - t_dn n + (1 / 4 : ℂ) • (1 : D_n n) -
    ((1 / (qVal n : ℂ)) • t_dn n - (qVal n : ℂ) • (1 : D_n n)) ^ 2

/-- The corrected quotient `Q_n n := D_n n ⧸ ⟨F_n n⟩`. -/
abbrev Q_n (n : ℕ) := D_n n ⧸ (TwoSidedIdeal.span ({F_n n} : Set (D_n n))).asIdeal

end CrampeFrappatVinet

open CrampeFrappatVinet

/-- Theorem 1 (Repaired presentation for all `n ≥ 1`): the unique canonical `ℂ`-algebra
homomorphism `φ : D_n n →ₐ[ℂ] C_n n` sending `(X, Y, Z, ω)` to the concrete tensor Casimir
operators on `V_n^{⊗ 3}` exists, is surjective, has two-sided kernel generated by the single
central quadratic Casimir element `F_n`, induces a `ℂ`-algebra isomorphism `Q_n n ≃ₐ[ℂ] C_n n`,
and satisfies `finrank ℂ (C_n n) = (n + 1)^4 - n^4`. -/
theorem crampe_frappat_vinet_repaired_presentation (n : ℕ) (hn : 1 ≤ n) :
    (∃! φ : D_n n →ₐ[ℂ] C_n n,
      (φ (X_dn n)).1 = tensorXMat n ∧
      (φ (Y_dn n)).1 = tensorYMat n ∧
      (φ (Z_dn n)).1 = tensorZMat n ∧
      (φ (omega_dn n)).1 = tensorOmegaMat n) ∧
    (∀ φ : D_n n →ₐ[ℂ] C_n n,
      (φ (X_dn n)).1 = tensorXMat n →
      (φ (Y_dn n)).1 = tensorYMat n →
      (φ (Z_dn n)).1 = tensorZMat n →
      (φ (omega_dn n)).1 = tensorOmegaMat n →
      Function.Surjective φ ∧
      (∀ u : D_n n, F_n n * u = u * F_n n) ∧
      TwoSidedIdeal.ker φ = TwoSidedIdeal.span ({F_n n} : Set (D_n n)) ∧
      RingHom.ker φ.toRingHom = (TwoSidedIdeal.span ({F_n n} : Set (D_n n))).asIdeal ∧
      Nonempty (Q_n n ≃ₐ[ℂ] C_n n) ∧
      Module.finrank ℂ (C_n n) = (n + 1) ^ 4 - n ^ 4) := by
  sorry

/-- Theorem 2 (Infinite counterexample family to Crampe-Frappat-Vinet Conjecture 4.1): for every
`m ≥ 1` and `n = m * (4 * m + 3)`, there exists a unital scalar character `χ : D_n n →ₐ[ℂ] ℂ`
sending `X, Y, Z ↦ -2m`, `ω ↦ 2n`, and `F_n ↦ 4(m^2 - n^2) ≠ 0`, such that `(φ, χ)` is
surjective onto `C_n n × ℂ`, `φ` is neither injective nor bijective, `D_n n` is
finite-dimensional, and `finrank ℂ (D_n n) ≥ (n + 1)^4 - n^4 + 1`. -/
theorem crampe_frappat_vinet_infinite_counterexample_family (m : ℕ) (hm : 1 ≤ m) :
    let n := m * (4 * m + 3)
    ∃ χ : D_n n →ₐ[ℂ] ℂ,
      χ (X_dn n) = -(2 * (m : ℂ)) ∧
      χ (Y_dn n) = -(2 * (m : ℂ)) ∧
      χ (Z_dn n) = -(2 * (m : ℂ)) ∧
      χ (omega_dn n) = 2 * (n : ℂ) ∧
      χ (F_n n) = 4 * ((m : ℂ) ^ 2 - (n : ℂ) ^ 2) ∧
      χ (F_n n) ≠ 0 ∧
      (∀ φ : D_n n →ₐ[ℂ] C_n n,
        (φ (X_dn n)).1 = tensorXMat n →
        (φ (Y_dn n)).1 = tensorYMat n →
        (φ (Z_dn n)).1 = tensorZMat n →
        (φ (omega_dn n)).1 = tensorOmegaMat n →
        Function.Surjective (AlgHom.prod φ χ) ∧
        ¬ Function.Injective φ ∧
        ¬ Function.Bijective φ) ∧
      Module.Finite ℂ (D_n n) ∧
      (n + 1) ^ 4 - n ^ 4 + 1 ≤ Module.finrank ℂ (D_n n) := by
  sorry

/-- Concrete smallest counterexample witness at `m = 1`, `n = 7` (`dim V_7 = 15`):
`χ(X) = χ(Y) = χ(Z) = -2`, `χ(ω) = 14`, `χ(F_7) = -192 ≠ 0`, `finrank ℂ (C_n 7) = 1695`,
`finrank ℂ (D_n 7) ≥ 1696`, and `¬ Function.Bijective φ`. -/
theorem crampe_frappat_vinet_n7_counterexample_witness :
    ∃ χ : D_n 7 →ₐ[ℂ] ℂ,
      χ (X_dn 7) = -2 ∧
      χ (Y_dn 7) = -2 ∧
      χ (Z_dn 7) = -2 ∧
      χ (omega_dn 7) = 14 ∧
      χ (F_n 7) = -192 ∧
      χ (F_n 7) ≠ 0 ∧
      (∀ φ : D_n 7 →ₐ[ℂ] C_n 7,
        (φ (X_dn 7)).1 = tensorXMat 7 →
        (φ (Y_dn 7)).1 = tensorYMat 7 →
        (φ (Z_dn 7)).1 = tensorZMat 7 →
        (φ (omega_dn 7)).1 = tensorOmegaMat 7 →
        ¬ Function.Bijective φ) ∧
      Module.finrank ℂ (C_n 7) = 1695 ∧
      1696 ≤ Module.finrank ℂ (D_n 7) := by
  sorry
