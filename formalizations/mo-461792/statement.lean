import Mathlib

/-!
# Isomorphic copies of $c_0$ in projective tensor squares

Source: https://mathoverflow.net/questions/461792 (Onur Oktay, 2024-01-08; CC BY-SA).
Credit: @Toolbloxindex

Does there exist a reflexive Banach space $Y$ such that the projective tensor product $ Y \mathbin{\hat{\otimes}}_\pi Y$ contains an isomorphic copy of $c_0$?

Conventions: The Banach-space witness includes a scalar field of class `RCLike`, covering the real and
complex conventions. The space and its scalar field are taken in `Type`. The `CompleteSpace` instance
makes the normed space Banach. Reflexivity is surjectivity of Mathlib's canonical map into the
continuous double dual. The projective tensor square is the uniform completion of Mathlib's
`PiTensorProduct` on two copies of the space indexed by `Fin 2`, with its projective seminorm.
The sequence space is Mathlib's `C₀(ℕ, 𝕜)` with the supremum norm, using the discrete
natural numbers starting at zero. An isomorphic copy is a continuous linear equivalence onto
a submodule with its induced norm.

Not stated here: The background existence results about Bourgain–Pisier spaces and equality of
projective and injective tensor products, Pisier's question about that equality for reflexive
spaces, and the approximation-property obstruction to the requested example.
-/

namespace OMA.S_mo_461792

open scoped ZeroAtInfty

/-- The completed projective tensor product of two copies of a normed space. -/
abbrev projectiveTensorSquare (𝕜 Y : Type) [RCLike 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] :=
  UniformSpace.Completion (PiTensorProduct 𝕜 (fun _ : Fin 2 => Y))

theorem main :
    ∃ (𝕜 : Type) (_ : RCLike 𝕜) (Y : Type) (_ : NormedAddCommGroup Y)
      (_ : NormedSpace 𝕜 Y) (_ : CompleteSpace Y),
      Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 Y) ∧
        ∃ S : Submodule 𝕜 (projectiveTensorSquare 𝕜 Y),
          Nonempty (C₀(ℕ, 𝕜) ≃L[𝕜] S) := by
  sorry

end OMA.S_mo_461792
