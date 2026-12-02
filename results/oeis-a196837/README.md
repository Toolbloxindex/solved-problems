# A Stirling coefficient formula for OEIS A196837

## In brief

Putting the first $n$ fractions $1/(1-jx)$ over a common denominator produces a numerator polynomial. Its coefficients are the entries of OEIS A196837. The proof derives the known coefficient formula by differentiating a product and reversing its coefficients.

## What this settles

For every integer $n\ge1$ and $`0\le m<n`$, the coefficient of degree $m$ in the $`n`$th numerator polynomial of OEIS A196837 equals $`(n-m)s_1(n+1,n+1-m)`$ for the signed Stirling numbers of the first kind.

## Why it matters

Focused contribution

The Lean proof verifies the coefficient identity used in Lang’s generating-function calculations.

## Prior work and attribution

Wolfdieter Lang stated and proved the formula in the material linked from [OEIS A196837](https://oeis.org/A196837). The catalogue’s broader connection with exponential and ordinary generating functions provides the context for the coefficient formula. The two Lean files cover the coefficient computation.

The Toolbloxindex factory prepared this Lean development with GPT-6.2 Sol assistance. The release uses a named proposition for the statement and adapts the archive files for the pinned publication replay.

## Proof and replay

The [proof and reproduction instructions](PROOF.md) accompany the [formal statement](Claim.lean) and [full Lean proof](Proof.lean). The final declaration is `OMA.solution`.
