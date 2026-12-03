# Closed normal subgroup of a rational free topological group: formal statement

[Source problem](https://mathoverflow.net/questions/339252) (2019)

Let $X$ be a pointed connected CW-complex and $N$ a connected closed normal subgroup of its reduced free topological group $F_{\ast}(X)$. Suppose there is an embedding of topological groups from $F_{\ast}(X)$ to $N$, and the integral homology of $X$ is a rational vector space in every positive degree.

## What the formal statement says

The statement formalizes the following problem. Let $X$ be a pointed connected CW-complex and $N$ a connected closed normal subgroup of its reduced free topological group $F_{\ast}(X)$. Suppose there is an embedding of topological groups from $F_{\ast}(X)$ to $N$, and the integral homology of $X$ is a rational vector space in every positive degree. Is it reasonable to hope that $H_{i}(N,\mathbf{Z})$ is a rational vector space for any $i>0 $ where $N$ is seen as an ordinary topological space ?

## Scope notes

The space is Hausdorff and has a CWComplex the entire ambient set structure. A point of the space supplies the basepoint. The reduced free topological group is specified by a continuous generator map taking the basepoint to the identity and the universal property for pointed continuous maps to topological groups. The spaces and groups in this property lie in a common universe. The reference to $\Omega\Sigma X$ describes the free group and supplies no further hypothesis. The subgroup has its subspace topology, and the embedding is a continuous group homomorphism that is a topological embedding onto its image. Homology is ordinary singular homology in degrees $i : \mathbb N$ with $0 < i$, computed in category of abelian groups with a universe lift of $\mathbb Z$ as coefficients. In each degree, being a rational vector space means admitting a $\mathbb Q$-module structure on the existing additive group.

The formal statement covers the source problem under these conventions.

## Status

Proved by us · [Proof page](https://www.tomdco.com/proofs/v0.0.202612030007/mo-339252) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/175672)

## Verification

Accepted by the official LeftToSolve checker at pin `6f01e34c5e06f932490c3a9ad0dbde3311ff3521`. The [Lean statement](statement.lean) has SHA-256 `f10818c526a9d856c4a9484d6f0d81be38e471cc05fc9a95afe35a773ab72bbd`.

[Formal statement page](https://www.tomdco.com/proofs/formalizations/mo-339252)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
