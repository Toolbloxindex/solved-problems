import Mathlib

/-!
# Group-like Elements in a Coquasitriangular Bialgebra

Source: https://mathoverflow.net/questions/88119 (Steve, 2012-02-10; CC BY-SA).
Credit: @Toolbloxindex

The question asks, "if every element in $GLE$ is invertible, does $B$ have an antipode?"
Here $(B, r)$ is a coquasitriangular $k$-bialgebra, and $GLE$ consists of the nonzero
elements $g$ with $\Delta(g) = g \otimes g$. The statement asserts that $B$ has an antipode whenever
every such element is invertible.

Conventions: The base $k$ is an arbitrary field and $B$ is a unital associative
Mathlib bialgebra over $k$. The letter $H$ in the axioms refers to $B$.
All tensor products are over $k$, and triple tensor products are associated to the left.
Convolution uses Mathlib's tensor product coalgebras and `WithConv`. Its scalar-valued
unit is the counit of the domain. In the quasi-commutativity identity, scalar-valued maps
are embedded into $B$ by its algebra map, and opposite multiplication is multiplication
after swapping the two inputs. Group-like elements satisfy the displayed source
definition, and invertibility means `IsUnit` in $B$. An antipode is a $k$-linear
two-sided convolution inverse of the identity for the given bialgebra structure.

Not stated here: The introductory question about group-like elements in general,
the background result for commutative bialgebras, and the construction of examples
by inverting group-like elements cited in the answer.
-/

namespace OMA.S_mo_88119

open scoped TensorProduct
open WithConv (toConv)

universe u v

/-- The convolution invertibility, quasi-commutativity, and two multiplication axioms
for the form of a coquasitriangular bialgebra. -/
def IsCoquasitriangular (k : Type u) [Field k] (B : Type v) [Ring B] [Bialgebra k B]
    (r : B ⊗[k] B →ₗ[k] k) : Prop :=
  let μ := LinearMap.mul' k B
  let ε : B →ₗ[k] k := Coalgebra.counit
  let swap := (TensorProduct.comm k B B).toLinearMap
  let assoc := (TensorProduct.assoc k B B B).toLinearMap
  let r₁₂ := (TensorProduct.rid k k).toLinearMap ∘ₗ TensorProduct.map r ε
  let r₂₃ := (TensorProduct.lid k k).toLinearMap ∘ₗ TensorProduct.map ε r ∘ₗ assoc
  let r₁₃ := r₂₃ ∘ₗ TensorProduct.map swap LinearMap.id
  ∃ rInv : B ⊗[k] B →ₗ[k] k,
    (toConv r * toConv rInv = 1 ∧ toConv rInv * toConv r = 1) ∧
    μ ∘ₗ swap =
      (toConv (Algebra.linearMap k B ∘ₗ r) * toConv μ *
        toConv (Algebra.linearMap k B ∘ₗ rInv)).ofConv ∧
    r ∘ₗ TensorProduct.map μ LinearMap.id = (toConv r₁₃ * toConv r₂₃).ofConv ∧
    r ∘ₗ TensorProduct.map LinearMap.id μ ∘ₗ assoc = (toConv r₁₃ * toConv r₁₂).ofConv

theorem main :
    ∀ (k : Type u) [Field k] (B : Type v) [Ring B] [Bialgebra k B]
      (r : B ⊗[k] B →ₗ[k] k),
      (IsCoquasitriangular k B r →
        ((∀ g : B, ((g ≠ 0 ∧ Coalgebra.comul g = g ⊗ₜ[k] g) → IsUnit g)) →
          ∃ S : B →ₗ[k] B,
            toConv S * toConv LinearMap.id = 1 ∧ toConv LinearMap.id * toConv S = 1)) := by
  sorry

end OMA.S_mo_88119
