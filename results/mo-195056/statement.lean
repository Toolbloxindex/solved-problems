import Mathlib

/-!
# Dividing a singular cochain by a 1-cochain

Source: https://mathoverflow.net/questions/195056 (Ali Taghavi, 2015-01-28; CC BY-SA).
Credit: @Toolbloxindex

Let $X$ be a path connected Hausdorff space, and let $\alpha$ and $\beta$ be real
singular cochains of degrees $1$ and $n$ satisfying $\alpha \smile \beta=0$.
Is there a $n-1$ cochain $\gamma$ with $\beta=\alpha \smile \gamma$ ?

Conventions: Mathlib's `PathConnectedSpace` and `T2Space` express the two
topological hypotheses. The degree $n$ is written as `k + 1` for `k : ℕ`,
so the requested degree $n-1$ is `k`. A degree $d$ cochain assigns a real
number to each continuous map from the standard topological $d$-simplex
to $X$, including degenerate simplices. The simplex and its affine face
maps are from Mathlib's `SimplexCategory.toTop`. In the singular cup product
with a left factor of degree $1$, the factors are evaluated on vertices
$0,1$ and $1,\ldots,d+1$ of a $(d+1)$-simplex, respectively. Equality and
zero are pointwise on cochains.

Not stated here: The de Rham motivation and the variants raised in the comments.
-/

namespace OMA.S_mo_195056

open CategoryTheory

universe u

/-- A real singular cochain is a function on all singular simplices of its degree. -/
abbrev RealSingularCochain (X : Type u) [TopologicalSpace X] (n : ℕ) :=
  (SimplexCategory.toTop.obj (SimplexCategory.mk n) ⟶ TopCat.of X) → ℝ

/-- The edge on the first two vertices of an `(n + 1)`-simplex. -/
def frontEdge (n : ℕ) : SimplexCategory.mk 1 ⟶ SimplexCategory.mk (n + 1) :=
  SimplexCategory.Hom.mk (Fin.castLEOrderEmb (Nat.le_add_left 2 n)).toOrderHom

/-- The face on vertices `1` through `n + 1` of an `(n + 1)`-simplex. -/
def backFace (n : ℕ) : SimplexCategory.mk n ⟶ SimplexCategory.mk (n + 1) :=
  SimplexCategory.Hom.mk (Fin.succOrderEmb (n + 1)).toOrderHom

/-- The singular cup product with a 1-cochain as its left factor. -/
noncomputable def cupOne {X : Type u} [TopologicalSpace X] {n : ℕ}
    (α : RealSingularCochain X 1) (η : RealSingularCochain X n) :
    RealSingularCochain X (n + 1) :=
  fun σ =>
    α (SimplexCategory.toTop.map (frontEdge n) ≫ σ) *
      η (SimplexCategory.toTop.map (backFace n) ≫ σ)

theorem main :
    ∀ (X : Type u) [TopologicalSpace X] [PathConnectedSpace X] [T2Space X]
      (k : ℕ) (α : RealSingularCochain X 1) (β : RealSingularCochain X (k + 1)),
      (cupOne α β = 0 → ∃ γ : RealSingularCochain X k, β = cupOne α γ) := by
  sorry

end OMA.S_mo_195056
