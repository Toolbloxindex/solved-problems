# An elliptic curve trivial over any extension unramified outside 7 and infinity?: formal statement

[Source problem](https://mathoverflow.net/questions/213033) (2015)

Is there an elliptic curve $E/\mathbb{Q}$ such that $E(K)$ is trivial for every finite extension $K/\mathbb{Q}$ with discriminant a power of $7$ ?” The proposition asserts that a single elliptic curve over the rationals has only the point at infinity over every such extension.

## What the formal statement says

There is an elliptic curve $E/\mathbb{Q}$ such that $E(K)$ is trivial for every finite extension $K/\mathbb{Q}$ with discriminant a power of $7$. The proposition asserts that a single elliptic curve over the rationals has only the point at infinity over every such extension.

## Scope notes

An elliptic curve over ℚ is a weierstrass curve ℚ satisfying elliptic. Each finite extension is a field K with an ℚ-algebra structure and a number field instance. The absolute value of the signed integer discr K must be 7 ^ n for some n : ℕ, including n = 0. Taking the absolute value allows ramification at infinity as in the source title. The points are point of the base-changed curve in its affine model. This type includes the point at infinity, so its being a subsingleton expresses triviality.

The formal statement covers the source problem under these conventions.

## Status

Open

## Verification

Accepted by the official LeftToSolve checker at pin `c18e30531e28f7aa093a86eeea84eb3cab5055f9`. The [Lean statement](statement.lean) has SHA-256 `d8e9fc365cb426d224e3516befd89fcba14a4dae4e04aa43f6b7e458fa88599b`.

[Formal statement page](https://www.tomdco.com/proofs/formalizations/mo-213033)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
