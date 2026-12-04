# Isomorphic copies of c₀ in the projective tensor products: formal statement

[Source problem](https://mathoverflow.net/questions/461792) (2024)

Does there exist a reflexive Banach space $Y$ such that the projective tensor product $ Y \mathbin{\hat{\otimes}}_\pi Y$ contains an isomorphic copy of $c_0$?

## What the formal statement says

There exist a scalar field $\mathbb K$, real or complex, and a reflexive Banach space $Y$ over $\mathbb K$ such that a linear subspace of the completed projective tensor square $Y\widehat\otimes_\pi Y$, with its induced norm, is isomorphic by a continuous linear bijection with continuous inverse to $c_0(\mathbb N,\mathbb K)$, the space of null sequences with the supremum norm.

## Scope notes

The Banach-space witness includes a scalar field of class RCLike, covering the real and complex conventions. The space and its scalar field are taken in Type. The complete space instance makes the normed space Banach. Reflexivity is surjectivity of canonical map into the continuous double dual. The projective tensor square is the uniform completion of pi tensor product on two copies of the space indexed by the 2 indices starting at zero, with its projective seminorm. The sequence space is C₀(ℕ, 𝕜) with the supremum norm, using the discrete natural numbers starting at zero. An isomorphic copy is a continuous linear equivalence onto a submodule with its induced norm.

The following material from the source is outside the formal statement. The background existence results about Bourgain–Pisier spaces and equality of projective and injective tensor products, Pisier's problem about that equality for reflexive spaces, and the approximation-property obstruction to the requested example.

## Status

Open

## Verification

Accepted by the official LeftToSolve checker at pin `5dc82b08ae52c67c47c488c00894f953c1c9b23d`. The [Lean statement](statement.lean) has SHA-256 `6b33b7f3cf12be07e490b6d74e1c396d7748027afc991ab8551beeac93b20a75`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-461792)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
