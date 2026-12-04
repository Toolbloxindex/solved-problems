# Acyclicity of the module of relative differentials under a quasi-isomorphism: formal statement

[Source problem](https://mathoverflow.net/questions/391970) (2021)

For a quasi-isomorphism of simplicial rings $A_\bullet \to B_\bullet$, the relative Kähler differentials have degree $n$ term $\Omega^1_{B_n/A_n}$. “My problem is whether it follows that $\Omega^1_{B_\bullet/A_\bullet}$ is acyclic (i.e. quasi-isomorphic to the zero module) from these assumptions.

## What the formal statement says

For every map $f:A_\bullet\to B_\bullet$ of simplicial commutative rings with unit, if the induced map on the normalized Moore complexes of the underlying additive groups is a quasi-isomorphism, there exists a simplicial abelian group with acyclic normalized Moore complex whose degree-$n$ group is identified with the additive group of $\Omega^1_{B_n/A_n}$. Under these identifications, each simplicial operator is semilinear over the corresponding operator of $B_\bullet$ and commutes with the universal derivations.

## Scope notes

The rings are commutative with unit. Simplicial objects are functors on the opposite simplex category, with degrees indexed by $\mathbb{N}$ starting at zero. Quasi-isomorphism and acyclicity use the normalized Moore complex of the underlying simplicial abelian groups. In each degree the ring map supplies the algebra structure for kaehler differential. The additive diagram is specified up to degreewise identifications carrying its structure maps to the semilinear maps that commute with the universal derivations. The conclusion says this diagram has acyclic normalized Moore complex.

The following material from the source is outside the formal statement. Independence of the cotangent complex from the choice of free resolution, the comparison map and short exact sequence for the two resolutions, preservation of quasi-isomorphisms by tensoring free simplicial modules, and variants with cofibration or ind-smoothness hypotheses discussed in the comments.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030007/mo-391970) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/187164)

## Verification

Accepted by the official LeftToSolve checker at pin `b0a5109225bb11b3f611a5b4b4b05cfd95dc84b1`. The [Lean statement](statement.lean) has SHA-256 `d93be12700e3bd680665b043bfa9c57dc1eb736b1c6dab85d38907828a7c4414`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-391970)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
