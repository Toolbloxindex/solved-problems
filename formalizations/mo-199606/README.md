# Fundamental group of the complement of a homogeneous variety in ℂPⁿ⁻¹: formal statement

[Source problem](https://mathoverflow.net/questions/199606) (2015)

The problem concerns two irreducible homogeneous complex polynomials. "If there is a homeomorphism $h:\mathbb{C}^n\to \mathbb{C}^n$ such that $h(X)=Y$ and $h(0)=0$, where $X=f^{-1}(0)$ and $Y=g^{-1}(0)$, then is true that $\pi_1(\mathbb{C}P^{n-1}\setminus X^*)$ is isomorphic the $\pi_1(\mathbb{C}P^{n-1}\setminus Y^*)$?

## What the formal statement says

For any natural number $n$ and any two irreducible homogeneous complex polynomials in $n$ variables, suppose a homeomorphism of $\mathbb C^n$ fixes the origin and carries the affine zero set of the first polynomial onto that of the second. There are basepoints in the respective complements of the projectivized zero sets in $\mathbb{CP}^{n-1}$ at which the fundamental groups are isomorphic.

## Scope notes

The ambient dimension is a natural number n. The vector space is indexed by the n indices starting at zero with its product topology over ℂ. The polynomials are multivariate polynomials, with Irreducible in the polynomial ring and homogeneous in some natural degree for each polynomial. The affine zero sets use polynomial evaluation. Complex projective space is Projectivization with the quotient topology of the nonzero vectors. A projective image uses the part of the affine set in the domain of the projection. The complement has the subspace topology. The ambient map is a Homeomorph. The conclusion uses fundamental group at a point of each complement and asserts the existence of a multiplicative isomorphisms between the groups. These complements are nonempty and path connected for the stated polynomials, so the abstract isomorphism type is independent of the choice of basepoint. In dimension zero there are no eligible polynomials.

The following material from the source is outside the formal statement. The problem in the comments about whether the ambient homeomorphism induces a projective homeomorphism, or what it does to the class of a fiber loop.

## Status

Open

## Verification

Accepted by the official LeftToSolve checker at pin `c18e30531e28f7aa093a86eeea84eb3cab5055f9`. The [Lean statement](statement.lean) has SHA-256 `735da6a37f4b7648b60e25696550d042277dbfa967855fa2a30ca4edcec7cf69`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-199606)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
