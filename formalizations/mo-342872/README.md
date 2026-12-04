# Inequality for the magnitude of quiver algebras: formal statement

[Source problem](https://mathoverflow.net/questions/342872) (2019)

The problem is “Is the magnitude of a quiver algebra with finite global dimension bounded by the dimension of the algebra?” The magnitude is the sum of all entries of the inverse Cartan matrix, and the bound is the vector space dimension over the ground field.

## What the formal statement says

Over any field $K$, let $A$ be a finite-dimensional quotient of the path algebra of a quiver with finitely many vertices and arrows by an admissible ideal, meaning an ideal between the $N$th and second powers of the arrow ideal for some $N\ge 2$. If a single finite bound applies to the projective dimensions of all left $A$-modules, then the Cartan matrix $C_{ij}=\dim_K(e_iAe_j)$ has a two-sided inverse over $\mathbb Q$, and the sum of all entries of that inverse is at most $\dim_K A$.

## Scope notes

A quiver algebra is the quotient of the path algebra of a finite directed quiver by an admissible ideal over an arbitrary field. Quiver allows loops and parallel arrows. Present the path algebra using free algebra on vertices and arrows, with orthogonal vertex idempotents summing to one and the source and target relations for arrows. An admissible ideal lies between the Nth and second powers of the arrow ideal for some natural number N at least two. The surjection to the finite-dimensional algebra specifies this quotient by its kernel. Finite left global dimension means that a single natural number bounds the projective dimensions of all left modules in module cat. The Cartan matrix is indexed by the vertices. The entry at i and j is the dimension of the corner eᵢ A eⱼ, where eᵢ is the image of the vertex generator. Vector space dimensions use finite module dimension and are cast from ℕ to ℚ. The sum uses an actual two-sided inverse over ℚ.

The following material from the source is outside the formal statement. The conjecture bounding global dimension by vector space dimension.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030005/mo-342872) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/175563)

## Verification

Accepted by the official LeftToSolve checker at pin `6db6b98e51328604a323e304fd5cdde2d14b65b6`. The [Lean statement](statement.lean) has SHA-256 `342ca496841b8a9a361ac9cb2256c7fd627c3ad98dfb007633698676ddc0b83b`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-342872)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
