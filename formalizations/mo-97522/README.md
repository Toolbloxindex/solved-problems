# Constructible fans: formal statement

[Source problem](https://mathoverflow.net/questions/97522) (2012)

Is it known whether a (simplicial complete) fan is constructible or not?” The proposition asks whether the simplicial face complex of every complete simplicial fan is constructible.

## What the formal statement says

For every finite real simplicial fan whose cones cover $\mathbb R^d$, the simplicial complex on its rays is constructible of rank $d$. A simplex on $m$ vertices is constructible of rank $m$, including $m=0$, and two constructible complexes of rank $m+1$ can be united to give one of rank $m+1$ when their intersection is constructible of rank $m$.

## Scope notes

A fan is finite and real, with ambient vector space the ℝ-valued tuples of length d for d : ℕ. Its rays have labels in the r indices starting at zero for a natural number r and one generator vector per label. abstract simplicial complex lists the nonempty ray faces and uses every label as a vertex. The empty face is implicit in this complex and represents the zero cone. Cones are nonnegative conical hulls. Each face has linearly independent generators, each pair of cones intersects in the cone on the shared ray labels, and the cones cover the ambient space. Constructibility is defined by simplex and gluing rules on pre abstract simplicial complex, which allows subcomplexes with fewer vertices. The rank is the number of vertices in a facet, so a simplex on zero vertices has rank zero. A complete fan in ambient dimension d has face complex of rank d.

The following material from the source is outside the formal statement. The background assertions about simplicial spheres, failure of shellability in general, partitionability, and the implication from shellability to constructibility.

## Status

LeftToSolve PR · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/175075)

## Verification

Accepted by the official LeftToSolve checker at pin `c9727c1bf1211e8cb28bf56de308c409ae6eaf4c`. The [Lean statement](statement.lean) has SHA-256 `54abc5c9901679a2c0d4c552a9ede25b0368e372a00212f2b82673963ba7016e`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-97522)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
