module

public import Mathlib

/-!
# The proposed Frobenius bound for Tor lengths fails in degree zero

In characteristic two, the stated Frobenius lower bound for Tor lengths need not hold for modules of complementary dimensions over a complete intersection, with the zeroth Tor group interpreted as the tensor product.

Mathematical source: https://mathoverflow.net/questions/456436
-/

@[expose] public section

namespace OMA.S_mo_456436

universe u

/-- The maximal-ideal completion has a regular local presentation with regular-sequence kernel. -/
def IsCompleteIntersection (R : Type u) [CommRing R] [IsLocalRing R] : Prop :=
  ∃ (S : Type u) (_ : CommRing S),
    IsRegularLocalRing S ∧
      ∃ (f : S →+* AdicCompletion (IsLocalRing.maximalIdeal R) R) (s : List S),
        Function.Surjective f ∧ RingTheory.Sequence.IsRegular S s ∧
          RingHom.ker f = Ideal.ofList s

/-- The scalar extension of an `R`-module along the characteristic-`p` Frobenius. -/
noncomputable def frobeniusModule {R : Type u} [CommRing R] (p : ℕ) [ExpChar R p]
    (M : ModuleCat.{u} R) : ModuleCat.{u} R :=
  (ModuleCat.extendScalars (frobenius R p)).obj M

/-- The Krull dimension of the quotient of `R` by the module's annihilator. -/
noncomputable def moduleDim {R : Type u} [CommRing R] (M : ModuleCat.{u} R) : WithBot ℕ∞ :=
  ringKrullDim (R ⧸ Module.annihilator R M)

/-- The degree-`i` left derived functor of tensoring on the left by `M`, evaluated at `N`. -/
noncomputable def tor {R : Type u} [CommRing R] (i : ℕ)
    (M N : ModuleCat.{u} R) : ModuleCat.{u} R :=
  ((CategoryTheory.Tor (ModuleCat.{u} R) i).obj M).obj N

/-- The proposition from the audited LeftToSolve statement. -/
abbrev claim : Prop :=
    ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
      (p : ℕ) [Fact p.Prime] [CharP R p],
      (IsCompleteIntersection R →
        ∀ n : ℕ, (ringKrullDim R = n →
          ∀ (M N : ModuleCat.{u} R) [Module.Finite R M] [Module.Finite R N],
            (Module.length R (TensorProduct R M N) < ⊤ →
              (moduleDim M + moduleDim N = n →
                ∀ i : ℕ,
                  (p : ℕ∞) ^ n * Module.length R (tor i M N) ≤
                    Module.length R (tor i (frobeniusModule p M) N)))))

end OMA.S_mo_456436

theorem OMA.disproof : ¬ (@OMA.S_mo_456436.claim) := by
  sorry
