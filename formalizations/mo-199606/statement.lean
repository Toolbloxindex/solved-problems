import Mathlib

/-!
# Fundamental groups of projective hypersurface complements

Source: https://mathoverflow.net/questions/199606 (userX10, 2015-03-10; CC BY-SA).
Credit: @Toolbloxindex

The question concerns two irreducible homogeneous complex polynomials. "If there is a homeomorphism $h:\mathbb{C}^n\to \mathbb{C}^n$ such that $h(X)=Y$ and $h(0)=0$, where $X=f^{-1}(0)$ and $Y=g^{-1}(0)$, then is true that $\pi_1(\mathbb{C}P^{n-1}\setminus X^*)$ is isomorphic the $\pi_1(\mathbb{C}P^{n-1}\setminus Y^*)$?"

Conventions: The ambient dimension is a natural number `n`. The vector space is indexed
by `Fin n` with its product topology over `ℂ`. The polynomials are `MvPolynomial`s,
with `Irreducible` in the polynomial ring and `IsHomogeneous` in some natural degree
for each polynomial. The affine zero sets use polynomial evaluation. Complex projective
space is Mathlib's `Projectivization` with the quotient topology of the nonzero vectors.
A projective image uses the part of the affine set in the domain of the projection.
The complement has the subspace topology. The ambient map is a `Homeomorph`.
The conclusion uses Mathlib's `FundamentalGroup` at a point of each complement and
asserts the existence of a `MulEquiv` between the groups. These complements are nonempty
and path connected for the stated polynomials, so the abstract isomorphism type is
independent of the choice of basepoint. In dimension zero there are no eligible polynomials.

Not stated here: The question in the comments about whether the ambient homeomorphism
induces a projective homeomorphism, or what it does to the class of a fiber loop.
-/

noncomputable section

namespace OMA.S_mo_199606

/-- The zero set of a complex polynomial in affine space. -/
def affineZeroSet {n : ℕ} (f : MvPolynomial (Fin n) ℂ) : Set (Fin n → ℂ) :=
  {x | MvPolynomial.eval x f = 0}

/-- The canonical projection sends a nonzero vector to its complex line. -/
def projectiveProjection {n : ℕ} (x : {x : Fin n → ℂ // x ≠ 0}) :
    Projectivization ℂ (Fin n → ℂ) :=
  Projectivization.mk ℂ x.val x.property

/-- The quotient topology induced by the canonical projection. -/
local instance projectiveTopology (n : ℕ) :
    TopologicalSpace (Projectivization ℂ (Fin n → ℂ)) :=
  TopologicalSpace.coinduced (@projectiveProjection n) inferInstance

/-- The image of the portion of an affine set lying in the domain of the projection. -/
def projectiveImage {n : ℕ} (A : Set (Fin n → ℂ)) :
    Set (Projectivization ℂ (Fin n → ℂ)) :=
  projectiveProjection '' (Subtype.val ⁻¹' A)

/-- The complement of the projectivized affine zero set. -/
def projectiveComplement {n : ℕ} (f : MvPolynomial (Fin n) ℂ) :
    Set (Projectivization ℂ (Fin n → ℂ)) :=
  (projectiveImage (affineZeroSet f))ᶜ

theorem main :
    ∀ (n : ℕ) (f g : MvPolynomial (Fin n) ℂ),
      ((Irreducible f ∧ (∃ d : ℕ, f.IsHomogeneous d) ∧
          Irreducible g ∧ (∃ d : ℕ, g.IsHomogeneous d)) →
        ((∃ h : (Fin n → ℂ) ≃ₜ (Fin n → ℂ),
            h '' affineZeroSet f = affineZeroSet g ∧ h 0 = 0) →
          ∃ (x : ↥(projectiveComplement f)) (y : ↥(projectiveComplement g)),
            Nonempty (FundamentalGroup ↥(projectiveComplement f) x ≃*
              FundamentalGroup ↥(projectiveComplement g) y))) := by
  sorry

end OMA.S_mo_199606
