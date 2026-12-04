# Inner fibrations are Kan fibrations on Map sets: formal statement

[Source problem](https://mathoverflow.net/questions/333945) (2019)

I am searching to generalize this to an arbitrary inner fibration $p:C \to D$, and show that $Map(x,y) \to Map(px,py)$ is a Kan fibration.” Here $x,y$ are any ordered pair of vertices of $C$, and the displayed map is induced by postcomposition with $p$ on cylinders with the prescribed constant ends.

## What the formal statement says

For any inner fibration $p:C\to D$ of simplicial sets and any ordered pair of vertices $x,y$ of $C$, postcomposition with $p$ gives a Kan fibration $\operatorname{Map}_C(x,y)\to\operatorname{Map}_D(p(x),p(y))$. Here the $r$-simplices of $\operatorname{Map}_C(x,y)$ are maps $\Delta^r\times\Delta^1\to C$ that restrict to the constant maps at $x$ and $y$ over endpoints $0$ and $1$, respectively, with the same construction used for $D$.

## Scope notes

Simplicial sets are SSet in a common arbitrary universe, and a vertex is represented by a map from the standard simplex $\Delta^0$. The cylinder model uses the internal hom $C^{\Delta^1}$. Its two restrictions have codomain $C^{\Delta^0}$, so the endpoint pullback is over the product of those two copies, using the point given by the ordered pair of constant endpoints. Endpoint indices are $0$ and $1$, in that order. The inner fibration hypothesis is inner fibration, and the Kan fibration conclusion is fibration for the Quillen structure on simplicial sets.

The following material from the source is outside the formal statement. The comparisons with the slice mapping spaces and the preliminary claim about Kan complexes.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030006/mo-333945) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/188930)

## Verification

Accepted by the official LeftToSolve checker at pin `7076716b95b9c4c3e3f0ee1663d012ff996644a3`. The [Lean statement](statement.lean) has SHA-256 `a2b2589f957dde1bc62f9a59844dd83dd3810af3fb72ddc6a2056177f53fb389`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-333945)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
