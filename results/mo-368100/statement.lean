import Mathlib

/-!
# Closed embeddings into flat schemes over ℤ/p²ℤ

Source: https://mathoverflow.net/questions/368100 (user158636, 2020-08-01; CC BY-SA).
Credit: @Toolbloxindex

Let $X\to\mathrm{Spec}\:\mathbb{F}_p$ be a smooth proper morphism. Is there a closed immersion $X\to Y$ where $Y$ is flat of finite type over $\mathbb{Z}/p^2\mathbb{Z}$?

Conventions: The prime $p$ is a natural number. The base rings are `ZMod p` and
`ZMod (p ^ 2)`, lifted by `ULift` into the universe of the schemes. The structural
morphisms have targets given by Mathlib's `Spec` of these rings. Smoothness,
properness, flatness, and closed immersion use `Smooth`, `IsProper`, `Flat`, and
`IsClosedImmersion`, respectively. Finite type means `LocallyOfFiniteType` and
`QuasiCompact`. The closed immersion is a morphism of schemes.

Not stated here: The projective case, the comment on the dimension of a possible
counterexample, and the variants in the comments.
-/

namespace OMA.S_mo_368100

open AlgebraicGeometry CategoryTheory

universe u

theorem main :
    ∀ (p : ℕ), (p.Prime →
      ∀ (X : Scheme.{u}) (f : X ⟶ Spec (.of (ULift.{u} (ZMod p)))),
        (Smooth f ∧ IsProper f →
          ∃ (Y : Scheme.{u}) (g : Y ⟶ Spec (.of (ULift.{u} (ZMod (p ^ 2)))))
            (i : X ⟶ Y),
            Flat g ∧ LocallyOfFiniteType g ∧ QuasiCompact g ∧ IsClosedImmersion i)) := by
  sorry

end OMA.S_mo_368100
