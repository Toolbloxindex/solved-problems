# A problem on a certain family of complete intersection varieties: formal statement

[Source problem](https://mathoverflow.net/questions/291956) (2018)

The problem asks whether, for a characteristic-zero field, the stated range of parameters and every pairwise distinct specialization of the parameters, all subvarieties of the resulting projective zero locus over the algebraic closure are of general type. Problem: Is it possible to show that $X_{b, n}$ is a Geometric Mordellic variety, i.e., $X_{b, n}$ does not contain subvarieties which are not of general type over $\bar{k}$ the algebraic closure of $k$?

## What the formal statement says

The problem asks whether, for a characteristic-zero field, the stated range of parameters and every pairwise distinct specialization of the parameters, all subvarieties of the resulting projective zero locus over the algebraic closure are of general type. Problem: $X_{b, n}$ is a Geometric Mordellic variety, i.e., $X_{b, n}$ does not contain subvarieties which are not of general type over $\bar{k}$ the algebraic closure of $k$.

## Scope notes

The integers $s,r,n$ in the given range are natural numbers . The strict threshold on $n$ is written $sr+1+n<ns$, using $s\ge 2$. The ordered coordinates and specialization parameters have indices in the indices below n + 1. The initial determinant rows have exponents $0,\ldots,r$ and the remaining row contains coordinate $s$-th powers. The columns are $0,\ldots,r,i$ for $i>r$. The generic determinant specializes by replacing the transcendental entries by the injection b, then mapping the coefficients into algebraic closure k. On the chart where coordinate $a$ is nonzero it is set to $1$, with the other variables keeping their relative order. A subvariety is an integral closed subvariety, including points and the entire variety when integral. Prime ideals containing the chart equations describe precisely the nonempty integral affine chart pieces, whose closures give the projective subvarieties and whose quotient fraction fields are their function fields. Locally closed integral subvarieties have the same function field as their closures. General type is birational, using smooth projective models in characteristic zero. A derivation basis gives coordinates on rational top forms by determinant pairing. Regular pluricanonical forms are those regular on every smooth affine model of the function field, using smooth and fraction ring. General type means that ratios of forms in one positive tensor power include as many algebraically independent elements as the dimension.

The following material from the source is outside the formal statement. The generic smoothness, complete intersection, dimension and general type assertions, and the smoothness assertion for the specializations.

## Status

Proved by us · [Proof page](https://www.tomdco.com/proofs/v0.0.202612030002/mo-291956) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174180)

## Verification

Accepted by the official LeftToSolve checker at pin `32743308fc735b76dbe42626e7a5b86f2741cdb1`. The [Lean statement](statement.lean) has SHA-256 `efa7b10fd578bf759c722e648a6920b8bf3cec4cdae2a0f5b1adfe73dec4822b`.

[Formal statement page](https://www.tomdco.com/proofs/formalizations/mo-291956)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
