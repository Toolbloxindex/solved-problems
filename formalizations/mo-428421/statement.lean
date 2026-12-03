import Mathlib

/-!
# Functions of polynomial growth on linear algebraic groups

Source: https://mathoverflow.net/questions/428421 (Sergei Akbarov, 2022-08-13; CC BY-SA).
Credit: @Toolbloxindex

Every holomorphic function of polynomial growth on a complex linear algebraic group is a quotient of a polynomial in the matrix entries by a nonnegative power of the determinant. The question asks whether
"among holomorphic functions on $G$ only polynomials have polynomial growth, i.e. the functions $f:G\to{\mathbb C}$ of the form
$$
f(x)=\frac{q(x)}{(\det x)^k},\qquad x\in G,
$$
where $q:L_n({\mathbb C})\to{\mathbb C}$ is a polynomial, and $k\in{\mathbb N}=\{0,1,2,...\}$."

Conventions: The matrix size $n$ and both exponents are natural numbers, and the bound constant is a nonnegative real number. The ambient matrices are indexed by `Fin n`, and $G$ is a Mathlib subgroup of `Matrix.GeneralLinearGroup` over `ℂ`. A set of Mathlib multivariate polynomials in the entries defines $G$ by its common zeros among invertible matrices. Holomorphicity means local analytic extendability in the ambient complex matrix coordinates, using `AnalyticOnNhd` and the usual finite product topology. The growth estimate uses the entrywise sum norm given in the question and takes the maximum of the norms of the matrix and its inverse. The numerator is a Mathlib multivariate polynomial, and `Matrix.det` is nonzero on the general linear group.

Not stated here: The questioner's report of a proof for the full general linear group using the Riemann extension theorem.
-/

namespace OMA.S_mo_428421

/-- The general linear group of complex matrices of size `n`. -/
abbrev ComplexGL (n : ℕ) := Matrix.GeneralLinearGroup (Fin n) ℂ

/-- The entries of a matrix, indexed by pairs of row and column indices. -/
def matrixCoordinates {R : Type*} {n : ℕ} (x : Matrix (Fin n) (Fin n) R) :
    Fin n × Fin n → R :=
  fun ij => x ij.1 ij.2

/-- The sum of the absolute values of the matrix entries. -/
noncomputable def entryNorm {n : ℕ} (x : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∑ ij : Fin n × Fin n, ‖matrixCoordinates x ij‖

/-- The subgroup is the common zero set of a system of polynomial equations in the matrix
entries, taken inside the general linear group. -/
def IsAlgebraic {n : ℕ} (G : Subgroup (ComplexGL n)) : Prop :=
  ∃ equations : Set (MvPolynomial (Fin n × Fin n) ℂ),
    ∀ x : ComplexGL n,
      (x ∈ G ↔ ∀ p ∈ equations, MvPolynomial.eval (matrixCoordinates x.val) p = 0)

/-- A function on the embedded complex group is holomorphic when it locally extends to an
analytic function of all matrix entries. -/
def IsHolomorphic {n : ℕ} {G : Subgroup (ComplexGL n)} (f : G → ℂ) : Prop :=
  ∀ x : G,
    ∃ U : Set (Fin n × Fin n → ℂ),
      IsOpen U ∧ matrixCoordinates x.val.val ∈ U ∧
        ∃ F : (Fin n × Fin n → ℂ) → ℂ,
          AnalyticOnNhd ℂ F U ∧
            ∀ y : G, (matrixCoordinates y.val.val ∈ U → F (matrixCoordinates y.val.val) = f y)

/-- The function is bounded by a nonnegative constant times a natural power of the larger of
the entry norms of the matrix and its inverse. -/
def HasPolynomialGrowth {n : ℕ} {G : Subgroup (ComplexGL n)} (f : G → ℂ) : Prop :=
  ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ x : G, ‖f x‖ ≤ C * (max (entryNorm x.val.val) (entryNorm (x.val⁻¹).val)) ^ N

theorem main :
    ∀ (n : ℕ) (G : Subgroup (ComplexGL n)),
      (IsAlgebraic G → ∀ f : G → ℂ,
        (IsHolomorphic f → (HasPolynomialGrowth f →
          ∃ q : MvPolynomial (Fin n × Fin n) ℂ, ∃ k : ℕ,
            ∀ x : G, f x = MvPolynomial.eval (matrixCoordinates x.val.val) q / x.val.val.det ^ k))) := by
  sorry

end OMA.S_mo_428421
