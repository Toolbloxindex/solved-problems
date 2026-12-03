import Mathlib

/-!
# Nondegeneracy of the integral on the sum of two left coideal subalgebras

Source: https://mathoverflow.net/questions/511383 (Sebastien Palcoux, 2026-05-17; CC BY-SA).
Credit: @Toolbloxindex

The setup is a finite-dimensional semisimple Hopf algebra over the complex numbers, a
nonzero integral in its linear dual, and any two left coideal subalgebras \(L\) and \(K\).
Is the restriction $\lambda|_{L+K}$ necessarily nondegenerate?

Conventions: The base field is Mathlib's \(\mathbb C\). The algebra uses
`HopfAlgebra`, `FiniteDimensional`, and `IsSemisimpleRing`. The dual integral is a
complex-linear functional satisfying \((\mathrm{id}\otimes\lambda)\Delta(h)=\lambda(h)1\),
the left integral convention in the source answer. A left coideal subalgebra is
a unital `Subalgebra` with \(\Delta(L)\subseteq H\otimes L\), where the tensor product
is over \(\mathbb C\) and the inclusion is interpreted as the image of the tensor
map induced by \(L\hookrightarrow H\). The sum is the supremum of the underlying
submodules. Nondegeneracy means Mathlib's `LinearMap.BilinForm.Nondegenerate` for the
form \((x,y)\mapsto\lambda(xy)\) with both arguments restricted to that submodule
and multiplication taken in \(H\).

Not stated here: The cited facts about the form on \(H\), the trace and individual coideal
subalgebras, the application to finiteness of left coideal subalgebras, the
\(C^*\)-Hopf algebra questions and star-stable special case, and the answer's
special case where one subalgebra is a Hopf subalgebra.
-/

namespace OMA.S_mo_511383

universe u

/-- The left integral equation for a linear functional on a complex Hopf algebra. -/
def IsLeftIntegral {H : Type u} [Ring H] [HopfAlgebra ℂ H]
    (Λ : H →ₗ[ℂ] ℂ) : Prop :=
  ∀ x : H,
    TensorProduct.rid ℂ H
      (TensorProduct.map (LinearMap.id : H →ₗ[ℂ] H) Λ (Coalgebra.comul x)) =
      Λ x • (1 : H)

/-- The coproduct of each element of the subalgebra lies in the image of \(H\otimes L\). -/
def IsLeftCoideal {H : Type u} [Ring H] [HopfAlgebra ℂ H]
    (L : Subalgebra ℂ H) : Prop :=
  ∀ x ∈ L,
    Coalgebra.comul x ∈
      Set.range (TensorProduct.map (LinearMap.id : H →ₗ[ℂ] H) L.toSubmodule.subtype)

theorem main : ∀ (H : Type u) [Ring H] [HopfAlgebra ℂ H]
    [FiniteDimensional ℂ H] [IsSemisimpleRing H] (Λ : H →ₗ[ℂ] ℂ),
    (Λ ≠ 0 → (IsLeftIntegral Λ →
      ∀ L : Subalgebra ℂ H, (IsLeftCoideal L →
        ∀ K : Subalgebra ℂ H, (IsLeftCoideal K →
          (LinearMap.BilinForm.restrict ((LinearMap.mul ℂ H).compr₂ Λ)
            (L.toSubmodule ⊔ K.toSubmodule)).Nondegenerate)))) := by
  sorry

end OMA.S_mo_511383
