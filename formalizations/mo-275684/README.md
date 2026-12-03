# The double cover of $[W(E_7),W(E_7)] \cong Sp_6(\mathbb F_2)$ as a Galois group over $\mathbb Q$: formal statement

[Source problem](https://mathoverflow.net/questions/275684) (2017)

Is the double cover of $Sp_6(\mathbb F_2)(=PSp_6(\mathbb F_2))$ known as a Galois group over $\mathbb Q$?” The proposition asks whether some finite Galois extension of the rationals has automorphism group isomorphic to the non-split central double cover of this symplectic group.

## What the formal statement says

The statement formalizes the following problem. Is the double cover of $Sp_6(\mathbb F_2)(=PSp_6(\mathbb F_2))$ known as a Galois group over $\mathbb Q$?” The proposition asks whether some finite Galois extension of the rationals has automorphism group isomorphic to the non-split central double cover of this symplectic group.

## Scope notes

The base field is Lean's ℚ and the coefficient field of the symplectic group is the integers modulo 2. symplectic group with index type the 3 indices starting at zero uses two blocks of three coordinates and the standard alternating form. The double cover is characterized on the automorphism group itself by a surjective group homomorphism to this symplectic group with central kernel of cardinality two and with no homomorphic right inverse. The extension is a field in Type with a rational algebra structure, finite dimensional ℚ L, and galois ℚ L. Its group is L ≃ₐ[ℚ] L under composition.

The following material from the source is outside the formal statement. The background group invariants, the Weyl-group and spin-group descriptions of the cover, the application to Chevalley-group representations, the non-splitting of the torus-normalizer sequence, the realization of the base symplectic group, and the proposed lifting and polynomial constructions.

## Status

LeftToSolve PR · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174060)

## Verification

Accepted by the official LeftToSolve checker at pin `703bb6e3009d0dd28c91b1144ec6aa1084e7ac4f`. The [Lean statement](statement.lean) has SHA-256 `f4a75846800564e7cebeb01b3f6e494558f95b1bb9810333c269e566010a77eb`.

[Formal statement page](https://www.tomdco.com/proofs/formalizations/mo-275684)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
