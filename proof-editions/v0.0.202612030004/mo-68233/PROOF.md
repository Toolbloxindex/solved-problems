# A simple Ore extension can have a noninjective coefficient endomorphism

There is a simple Ore extension whose coefficient endomorphism is noninjective.

## Proof

Construct a coefficient ring and an endomorphism in a word model with generators for the shift. The shift identifies two distinct coefficients. The skew relation still gives the required Ore extension: normal forms separate finite sums of powers of the Ore variable, and their multiplication is the stated twisted multiplication. To prove simplicity, start with a nonzero element of a two-sided ideal and minimize its support measure. Multiplication and commutation by the word generators isolate a homogeneous term. The conjugation and exponent-separation identities then produce a word with a left inverse, so the ideal contains one. Thus the whole skew extension is simple even though the coefficient endomorphism is noninjective.

The official LeftToSolve checker verified the [complete Lean proof](https://github.com/Toolbloxindex/solved-problems/tree/v0.0.202612030004/results/mo-68233) at revision `d3fc8a71f2649d6d0804106a27998f433c38a769`. Found with AI assistance and verified in Lean 4. [Source problem](https://mathoverflow.net/questions/68233).
