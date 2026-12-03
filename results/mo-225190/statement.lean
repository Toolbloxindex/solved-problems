import Mathlib

/-!
# Irreducibility of a generic positive-dimensional linear intersection

Source: https://mathoverflow.net/questions/225190 (kennyyeke, 2015-12-03; CC BY-SA).
Credit: @Toolbloxindex

Fix a nonsingular algebraic variety X in complex affine n-space and let Z consist of the k-planes whose intersection with X has dimension at least one. Given an irreducible intersection for one plane in Z, the author asks, “Can we say that for a generic element $L'$ in $Z$, $L'\cap X$ is irreducible?”

Conventions: The indices k and n are natural numbers, and a k-plane is a k-dimensional complex vector subspace through the origin. The affine variety X is the complex zero locus of a prime ideal of the multivariate polynomial ring, with nonsingularity expressed by `Algebra.Smooth` for its coordinate ring over ℂ. Intersection dimension is the Krull dimension of the polynomial ring modulo the vanishing ideal of the intersection. Irreducibility is `IsIrreducible` of the underlying point set in the affine Zariski topology. The Grassmannian has the Zariski topology given by the quotient from full-rank row frames, and generic means on a dense relatively open subset of Z.

Not stated here: The note about the Bertini range and the comments about singular cones, nonreduced intersections, and changes of dimension.
-/

namespace OMA.S_mo_225190

/-- The k-dimensional complex vector subspaces of complex affine n-space. -/
abbrev Gr (k n : ℕ) :=
  {L : Submodule ℂ (Fin n → ℂ) // Module.finrank ℂ L = k}

/-- The affine Zariski topology on complex points, induced by polynomial evaluation kernels. -/
noncomputable abbrev affineZariski (ι : Type*) : TopologicalSpace (ι → ℂ) :=
  TopologicalSpace.induced
    (fun x => (⟨RingHom.ker (MvPolynomial.eval x),
      RingHom.ker_isPrime (MvPolynomial.eval x)⟩ : PrimeSpectrum (MvPolynomial ι ℂ)))
    inferInstance

/-- The complex linear span of the rows of a matrix in affine coordinates. -/
def rowSpan {k n : ℕ} (a : Fin k × Fin n → ℂ) : Submodule ℂ (Fin n → ℂ) :=
  Submodule.span ℂ (Set.range fun i : Fin k => fun j : Fin n => a (i, j))

/-- The Grassmannian Zariski topology as the quotient topology of full-rank row frames. -/
noncomputable abbrev grassmannianZariski (k n : ℕ) : TopologicalSpace (Gr k n) :=
  letI : TopologicalSpace (Fin k × Fin n → ℂ) := affineZariski (Fin k × Fin n)
  TopologicalSpace.coinduced
    (fun a : {a : Fin k × Fin n → ℂ // Module.finrank ℂ (rowSpan a) = k} =>
      (⟨rowSpan a.val, a.property⟩ : Gr k n))
    inferInstance

/-- The underlying complex point set of the intersection of X with a plane. -/
def linearSection {k n : ℕ} (X : Set (Fin n → ℂ)) (L : Gr k n) : Set (Fin n → ℂ) :=
  (L.val : Set (Fin n → ℂ)) ∩ X

/-- The Krull dimension of the coordinate ring defined by a complex point set's vanishing ideal. -/
noncomputable def algebraicDimension {n : ℕ} (S : Set (Fin n → ℂ)) : WithBot ℕ∞ :=
  ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ MvPolynomial.vanishingIdeal ℂ S)

theorem main : ∀ (k n : ℕ) (I : Ideal (MvPolynomial (Fin n) ℂ)),
    ∀ (_ : I.IsPrime) (_ : Algebra.Smooth ℂ (MvPolynomial (Fin n) ℂ ⧸ I)),
    let X := MvPolynomial.zeroLocus ℂ I
    let Z : Set (Gr k n) := {L | 1 ≤ algebraicDimension (linearSection X L)}
    letI : TopologicalSpace (Fin n → ℂ) := affineZariski (Fin n)
    letI : TopologicalSpace (Gr k n) := grassmannianZariski k n
    ((∃ L : Z, IsIrreducible (linearSection X L.val)) →
      ∃ U : Set Z, IsOpen U ∧ Dense U ∧
        ∀ L' : Z, (L' ∈ U → IsIrreducible (linearSection X L'.val))) := by sorry

end OMA.S_mo_225190
