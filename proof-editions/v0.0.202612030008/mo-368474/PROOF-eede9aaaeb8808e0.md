# Finite global image for 2-adic Galois representations with finite local images

Let a continuous representation of the absolute Galois group of the rationals into $mathrm{GL}_n(mathbb Q_2)$ have finite image at every finite local prime, including $2$. Its global image is finite. Thus the proposed existence of such an infinite-image representation for every coefficient prime fails at $2$. Other coefficient primes are outside this result.

## Proof

There is a neighborhood of the identity in $mathrm{GL}_n(mathbb Q_2)$ whose only finite-order element is the identity. The matrix estimate follows by expanding powers of $I+A$ with $A$ sufficiently small in the maximum-entry $2$-adic norm. By continuity, some finite Galois extension $E/mathbb Q$ has its fixing subgroup mapped into this neighborhood. Each element of this subgroup that is a conjugate of a local Galois element has finite-order image and hence lies in the kernel.

If the fixing subgroup of $E$ were not in the kernel, take a smaller open normal subgroup separating one of its nontrivial image values from the identity. Intersect the product of that subgroup with the kernel with the fixing subgroup of $E$. The resulting open normal subgroup defines a nontrivial finite Galois extension $L/E$. The preceding local argument forces the local stabilizers in $L/E$ to be trivial. Every finite prime of $E$ therefore has at least two distinct primes above it of the same absolute norm. The ideal sums for the Dedekind zeta functions give $zeta_L(s)ge zeta_E(s)^2$ for real $s>1$, contradicting the simple poles at $1$. Hence the kernel contains the open fixing subgroup of $E$, and the image is finite.

The [source problem](https://mathoverflow.net/questions/368474) asks about an arbitrary fixed coefficient prime. The official LeftToSolve checker verified the [2-adic argument in Lean 4](https://github.com/Toolbloxindex/solved-problems/tree/v0.0.202612030008/results/mo-368474). Found with AI assistance.
