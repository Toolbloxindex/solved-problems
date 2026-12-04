module

public import Mathlib

@[expose] public section

/-!
# MathOverflow 512323

Source: https://mathoverflow.net/questions/512323

Let `X` be an affine scheme and `F` a quasi-coherent sheaf on `X`.
Higher Cech cohomology of `F` vanishes for covers by basic opens
`D(f_i)`, and even for (possibly infinite) covers by quasicompact opens.
Does `H^p(U, F) = 0` for all `p > 0` still hold for every open cover `U`
of `X`?
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules

namespace OMA.S_mo_512323

abbrev claim : Prop :=
    ∀ (X : Scheme) [IsAffine X] (F : X.Modules) [F.IsQuasicoherent]
      {ι : Type} (U : ι → X.Opens),
      iSup U = ⊤ →
      ∀ p : ℕ, 0 < p →
        IsZero
          (((cechComplexFunctor (fun i => U i)).obj
              ((toPresheaf X).obj F)).homology p)

end OMA.S_mo_512323


/-!
# A three-open cover of an affine scheme with nonzero degree-two Čech cohomology

An affine scheme admits a three-open cover for which a quasicoherent sheaf has nonzero degree-two Čech cohomology.

Mathematical source: https://mathoverflow.net/questions/512323
-/

theorem OMA.disproof : ¬ (@OMA.S_mo_512323.claim) := by
  sorry
