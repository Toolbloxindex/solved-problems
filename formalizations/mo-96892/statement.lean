import Mathlib

/-!
# Integral generators of the Mordell–Weil group

Source: https://mathoverflow.net/questions/96892 (Y. Zhao, 2012-05-14; CC BY-SA).
Credit: @Toolbloxindex

For a quasi-minimal short Weierstrass equation over the rationals with integer coefficients,
rank $r$, and trivial torsion, the author asks “Suppose this curve has many integer points(say, more than $2^{r+1}$ integer points with $y>0$),is it possible to find $r$ integer points to generate the whole Mordell-Weil Group $E(\mathbb{Q})$?”

Conventions: The coefficients and integral affine coordinates are in $\mathbb{Z}$, and the
curve is a Mathlib `WeierstrassCurve` over $\mathbb{Q}$ with nonzero discriminant
(`IsElliptic`). Its rational point group is `WeierstrassCurve.Affine.Point`, with the point
at infinity as identity. The rank $r$ is natural and is compared to `Module.rank ℤ`;
trivial torsion is `IsAddTorsionFree`. Quasi-minimality uses the stated divisibility
condition, with `Nat.Prime` primes cast to $\mathbb{Z}$. Only points with ordinary affine
coordinates can be integral. The strict positive-ordinate count uses `Set.encard` and the
threshold $2^{r+1}$. The generators form an $r$-element `Finset` of integral points with
arbitrary ordinates, and their `AddSubgroup.closure` is the full rational point group.

Not stated here: The example 517c1, the scaling construction in the posted answer, and
the conditional bounds for numbers of integral points discussed in the comments.
-/

namespace OMA.S_mo_96892

/-- The short Weierstrass model with equation `y² = x³ + a*x + b` over `ℚ`. -/
def shortWeierstrassCurve (a b : ℤ) : WeierstrassCurve ℚ :=
  ⟨0, 0, 0, (a : ℚ), (b : ℚ)⟩

/-- The affine coordinates of a rational point, with no coordinates at infinity. -/
def affineCoordinates {W : WeierstrassCurve.Affine ℚ} (P : W.Point) :
    Option (ℚ × ℚ) :=
  match P with
  | .zero => none
  | .some x y _ => some (x, y)

/-- The points with integer affine coordinates and ordinate in the given set. -/
def integerPoints (W : WeierstrassCurve.Affine ℚ) (ordinates : Set ℤ) :
    Set W.Point :=
  {P | ∃ x y : ℤ, y ∈ ordinates ∧ affineCoordinates P = some ((x : ℚ), (y : ℚ))}

theorem main :
    ∀ (a b : ℤ) (r : ℕ),
      let E := shortWeierstrassCurve a b
      (E.IsElliptic →
        Module.rank ℤ E.toAffine.Point = (r : Cardinal) →
        IsAddTorsionFree E.toAffine.Point →
        (∀ p : ℕ, (p.Prime → ¬ ((p : ℤ) ^ 4 ∣ a ∧ (p : ℤ) ^ 6 ∣ b))) →
        ((2 ^ (r + 1) : ℕ) : ENat) < (integerPoints E.toAffine (Set.Ioi 0)).encard →
        ∃ s : Finset E.toAffine.Point,
          s.card = r ∧
          (↑s : Set E.toAffine.Point) ⊆ integerPoints E.toAffine Set.univ ∧
          AddSubgroup.closure (↑s : Set E.toAffine.Point) = ⊤) := by
  sorry

end OMA.S_mo_96892
