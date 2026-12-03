import Mathlib

/-!
# Separability of zeros of a multivariate power series system

Source: https://mathoverflow.net/questions/348205 (Stabilo, 2019-12-12; CC BY-SA).
Credit: @Toolbloxindex

Let $K$ be a complete local field, $C$ its completed algebraic closure, and
$\mathfrak m$ the elements of the integral closure of $\mathcal O_K$ in $C$
with norm strictly less than one. Take a square system of formal power series over
$\mathcal O_K$ whose Jacobian determinant at the origin is nonzero and a point
in $\mathfrak m^n$. The question asks, “Does $f(x_1,...,x_n)=(0,...,0)$ imply $x_1,...,x_n\in K^s$?”

Conventions: The local field is a complete, locally compact, nontrivially normed
nonarchimedean field with a real-valued norm. The completed algebraic closure
is a complete algebraically closed nonarchimedean normed extension with an
isometric structure map and dense algebraic elements. The ring of integers is
the valuation subring of the nonnegative real-valued norm, and integrality in
the extension is Mathlib's monic-polynomial condition. The natural number $n$
indexes both variables and equations by `Fin n`, with Lean index zero
corresponding to source index one. If $n=0$, the coordinate assertions are
empty. The series are Mathlib `MvPowerSeries`, the Jacobian entries are the
constant coefficients of Mathlib's formal partial derivatives, and the zero
condition uses `HasSum` over all finitely supported natural exponents for each
component. The conclusion uses Mathlib's relative `separableClosure` in $C$.

Not stated here: the request for references, the univariate assertion as a
separate result, or the variants discussed in the comments.
-/

namespace OMA.S_mo_348205

open scoped BigOperators NNReal

/-- The subring of elements of norm at most one in a nonarchimedean normed field. -/
noncomputable def integerRing (K : Type*) [NormedField K] [IsUltrametricDist K] :
    Subring K :=
  (show Valuation K ℝ≥0 from
    { toFun := fun x => ‖x‖₊
      map_zero' := nnnorm_zero
      map_one' := nnnorm_one
      map_mul' := nnnorm_mul
      map_add_le_max' := IsUltrametricDist.nnnorm_add_le_max }).integer

/-- The elements of the integral closure of the ring of integers with norm below one. -/
def integralOpenBall (K : Type*) (C : Type*) [NormedField K] [IsUltrametricDist K]
    [NormedField C] [Algebra K C] : Set C :=
  {z | ((algebraMap K C).comp (integerRing K).subtype).IsIntegralElem z ∧ ‖z‖ < 1}

/-- The term at exponent `d` of a formal power series evaluated at the tuple `x`. -/
noncomputable def seriesTerm {K C : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedField C] [Algebra K C] {n : ℕ}
    (f : MvPowerSeries (Fin n) (integerRing K)) (x : Fin n → C) (d : Fin n →₀ ℕ) : C :=
  algebraMap K C ((MvPowerSeries.coeff d f : integerRing K) : K) *
    ∏ i : Fin n, x i ^ d i

theorem main :
    ∀ (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [LocallyCompactSpace K]
      [CompleteSpace K] (C : Type*) [NormedField C] [IsUltrametricDist C] [Algebra K C]
      [CompleteSpace C] [IsAlgClosed C]
      (_ : Isometry (algebraMap K C))
      (_ : Dense {z : C | IsAlgebraic K z})
      (n : ℕ) (f : Fin n → MvPowerSeries (Fin n) (integerRing K))
      (_ : (Matrix.of fun i j : Fin n =>
        MvPowerSeries.constantCoeff ((MvPowerSeries.pderiv (integerRing K) i) (f j))).det ≠ 0)
      (x : Fin n → C) (_ : ∀ i, x i ∈ integralOpenBall K C),
      ((∀ j, HasSum (seriesTerm (f j) x) 0) →
        (∀ i, x i ∈ separableClosure K C)) := by sorry

end OMA.S_mo_348205
