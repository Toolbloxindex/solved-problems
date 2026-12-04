# Is this functional maximized by SU(2) coherent states?: formal statement

[Source problem](https://mathoverflow.net/questions/168131) (2014)

Is $F$ maximized by the coherent states of $D$ ?” For every continuous unitary irreducible representation of SU(2), each of its coherent unit vectors attains the maximum, over the unit sphere, of the Haar integral of the fourth power of the modulus of its diagonal matrix coefficient.

## What the formal statement says

For each natural number $n$, any continuous irreducible unitary representation $D$ of $\mathrm{SU}(2)$ on $\mathbb C^{n+1}$, and Haar probability measure $\mu$, every unit vector in the $\mathrm{SU}(2)$ orbit of a unit vector of weight $z^n$ under $\operatorname{diag}(z,z^{-1})$ maximizes $\int |\langle\psi,D(g)\psi\rangle|^4\,d\mu(g)$ over all unit vectors $\psi$.

## Scope notes

The natural number n is twice the spin, so the representation space is the complex Euclidean space indexed by the indices below n + 1. SU(2) is the special unitary group (the 2 indices starting at zero) ℂ with its matrix subspace topology and Borel measurable space. The complex linear action is a Representation. Unitarity is norm preservation and continuity is tested on each vector. Irreducibility is irreducible. A coherent state is a unit vector in the orbit of a unit vector of weight n for the torus diag(z, z⁻¹), where the weight character is z ^ n. The real-valued functional uses the complex inner product and the Bochner integral with respect to a probability Haar measure. This fixes the Haar normalization. The comparison domain of max on is the full type of unit vectors.

The following material from the source is outside the formal statement. The spin-1 and spin-3/2 remarks about additional maximizers or uniqueness, the total-spin trace formula, and its parity vanishing remark.

## Status

Open

## Verification

Accepted by the official LeftToSolve checker at pin `48787d671245334ae39909bb348c9de7d0bd8058`. The [Lean statement](statement.lean) has SHA-256 `cf27a91311f3694d668e2d1819b649bca3c35c9d349faae5663fa443bae314b9`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-168131)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
