import Mathlib

/-!
# Compact subgroups of general linear groups over affinoid algebras

Source: https://mathoverflow.net/questions/263439 (user105552, 2017-03-01; CC BY-SA).
Credit: @Toolbloxindex

Let $k$ be a finite extension of $\mathbb{Q}_p$ and let $(A,A^0)$ be a $k$-affinoid
algebra with $A^0$ its subring of power bounded elements.
Suppose given a compact subgroup, L, of $GL_n(A)$, is it true that there exists an element $g \in GL_n(A)$ such that $gLg^{-1} \subset GL_n(A^0)$?

Conventions: The prime $p$, the matrix size $n$, the independent number of Tate
variables, and the exponents in the power sequence are natural numbers. The scalar field
$k$ is a finite-dimensional normed field extension of `Padic p` with its
extended $p$-adic norm. The Tate algebra is presented as a complete normed
commutative ring with a dense $k$-algebra map from multivariate polynomials
preserving the Gauss norm, the maximum coefficient norm with value zero on the
zero polynomial. The $k$-algebra $A$ has the quotient topology from a
surjective $k$-algebra map out of this completion. Power boundedness is
von Neumann boundedness over $k$ of the set of nonnegative powers, including
the zeroth power. Matrices are indexed by `Fin n` with the product topology.
`Matrix.GeneralLinearGroup` has the units topology, and compactness is
`IsCompact` on the subgroup's underlying set. Membership in the image of
$GL_n(A^0)$ means that the matrix and its inverse both have power bounded
entries. The inclusion allows equality.

Not stated here: The local field case as a separate assertion, the proposed
lattice construction, the comments on reduction, normality and singularities,
and the variant concerning the punctured closed unit disk.
-/

namespace OMA.S_mo_263439

universe u v

/-- A topological affinoid presentation by a quotient of the Gauss-norm
completion of a polynomial algebra in finitely many variables. -/
def HasAffinoidPresentation (k : Type u) (A : Type v) [NormedField k]
    [CommRing A] [Algebra k A] [TopologicalSpace A] : Prop :=
  ∃ (m : ℕ) (T : Type u) (ring : NormedCommRing T) (algebra : Algebra k T),
    letI := ring
    letI := algebra
    CompleteSpace T ∧
      ∃ (ι : MvPolynomial (Fin m) k →ₐ[k] T) (q : T →ₐ[k] A),
        DenseRange ι ∧
          (∀ f, ‖ι f‖₊ = f.support.sup (fun e => ‖MvPolynomial.coeff e f‖₊)) ∧
          Topology.IsQuotientMap q

/-- The power bounded elements of a topological algebra over a normed field. -/
def powerBounded (k : Type u) (A : Type v) [NormedField k]
    [CommRing A] [Algebra k A] [TopologicalSpace A] : Set A :=
  {a | Bornology.IsVonNBounded k (Set.range fun m : ℕ => a ^ m)}

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [NormedField k]
      [NormedAlgebra (Padic p) k] [FiniteDimensional (Padic p) k]
      (A : Type v) [CommRing A] [Algebra k A] [TopologicalSpace A] [IsTopologicalRing A],
      (HasAffinoidPresentation k A →
        ∀ (n : ℕ) (L : Subgroup (Matrix.GeneralLinearGroup (Fin n) A)),
          (IsCompact (L : Set (Matrix.GeneralLinearGroup (Fin n) A)) →
            ∃ g : Matrix.GeneralLinearGroup (Fin n) A,
              ∀ l : Matrix.GeneralLinearGroup (Fin n) A,
                (l ∈ L →
                  ∀ i j : Fin n,
                    Units.val (g * l * g⁻¹) i j ∈ powerBounded k A ∧
                      Units.val ((g * l * g⁻¹)⁻¹) i j ∈ powerBounded k A))) := by
  sorry

end OMA.S_mo_263439
