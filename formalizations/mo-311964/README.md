# Chebyshev-like problem for Plücker coordinates: formal statement

[Source problem](https://mathoverflow.net/questions/311964) (2018)

For odd ambient dimension, take a real two-plane minimizing the maximum of its far Plucker coordinates subject to every near Plucker coordinate being 1. The author asks, “Is it true that $\D{ij}(x_*) = \delta$, $ij \in F$, for some $\delta$?

## What the formal statement says

For each positive integer $d$, put $n=2d+1$ and index the Plücker coordinates of a real two-plane in $\mathbb R^n$ by increasing pairs $i<j$. Among planes normalized so that the coordinates with $j-i\equiv\pm1\pmod n$ are all $1$, every minimizer of the maximum coordinate with $j-i\equiv\pm d\pmod n$ has all coordinates in that latter set equal to a single real value, which may depend on the minimizer.

## Scope notes

The ambient dimension is 2 * d + 1 for a natural number d with 0 < d, since the ambient space must contain a two-plane. the n indices starting at zero represents the source labels 1 through n shifted down by one. A Finset collects increasing pairs by testing their integer differences with mod eq. The near step is 1 and the far step is d. A feasible real two-plane is represented by a Matrix (the 2 indices starting at zero) (the n indices starting at zero) ℝ whose rows are a basis and whose ordered two-column minors give the Plucker coordinates. The near constraints fix the common projective scale and force the rows to be independent. greatest on the set of real far-coordinate values expresses the maximum. Minimality compares that maximum with the maximum of every feasible matrix. The common value δ is real and may depend on the minimizer.

The following material from the source is outside the formal statement. The index-set cardinality and coordinate-recovery remarks, the author's report of a proof for n = 5, and existence of a minimizer.

## Status

LeftToSolve PR · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174675)

## Verification

Accepted by the official LeftToSolve checker at pin `0e34eefa35fb5930241526bb4568441f7629c25b`. The [Lean statement](statement.lean) has SHA-256 `b6ccce50b4e3e5622e45d4273867ddefcc15010a2fef9ce1326726c2299effe4`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-311964)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
