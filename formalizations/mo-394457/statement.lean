import Mathlib

/-!
# Equal point counts at a common prime of good reduction

Source: https://mathoverflow.net/questions/394457 (Watson, 2021-06-03; CC BY-SA).
Credit: @Toolbloxindex

The claim gives an affirmative answer to Watson's question for arbitrary elliptic curves over ℚ.
Is there at least one prime number $p \geq 5$ of good reduction for $E,E'$ such that $|E(\F_p)| = |E'(\F_p)|$ ?

Conventions: The curves are Mathlib Weierstrass curves over ℚ with unit discriminant.
The prime p is a natural number at least 5. Good reduction is Mathlib's
`HasGoodReduction` for a minimal model over the p-adic integers after base change to
the p-adic field. The reductions are viewed over the residue field `ZMod p`.
The point count is a natural number obtained by counting solutions of Mathlib's affine
Weierstrass equation and adding the unique point at infinity.

Not stated here: the isogenous special case, Charles's isogeny result over algebraic closures,
the numerical example, the generalizations to other curves or number fields, the density and
asymptotic claims, and the discussion of infinitely many primes and of three or more curves.
-/

namespace OMA.S_mo_394457

/-- A minimal Weierstrass model after base change from ℚ to the p-adic field. -/
noncomputable abbrev minimalAt (p : ℕ) [Fact p.Prime] (E : WeierstrassCurve ℚ) :
    WeierstrassCurve ℚ_[p] :=
  WeierstrassCurve.minimal ℤ_[p] (E.map (Rat.castHom ℚ_[p]))

/-- The reduction of a minimal p-adic Weierstrass model, with the residue field identified with
`ZMod p`. -/
noncomputable def reductionMod (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℚ_[p])
    [WeierstrassCurve.IsMinimal ℤ_[p] W] : WeierstrassCurve (ZMod p) :=
  (WeierstrassCurve.reduction ℤ_[p] W).map (IsLocalRing.ResidueField.lift PadicInt.toZMod)

/-- Counts affine solutions over `ZMod p` and adds one for the unique point at infinity
when `p` is prime. -/
def pointCount {p : ℕ} [NeZero p] (W : WeierstrassCurve (ZMod p)) : ℕ :=
  1 + Finset.sum Finset.univ fun x =>
    letI : DecidablePred (W.toAffine.Equation x) :=
      fun y => decidable_of_iff _ (WeierstrassCurve.Affine.equation_iff (W := W.toAffine) x y).symm
    (Finset.univ.filter (W.toAffine.Equation x)).card

theorem main :
    ∀ (E E' : WeierstrassCurve ℚ) [E.IsElliptic] [E'.IsElliptic],
      ∃ (p : ℕ) (hp : p.Prime),
        letI : Fact p.Prime := ⟨hp⟩
        5 ≤ p ∧
          WeierstrassCurve.HasGoodReduction ℤ_[p] (minimalAt p E) ∧
          WeierstrassCurve.HasGoodReduction ℤ_[p] (minimalAt p E') ∧
          pointCount (reductionMod p (minimalAt p E)) =
            pointCount (reductionMod p (minimalAt p E')) := by
  sorry

end OMA.S_mo_394457
