# Homology of linear groups over integral domains and their field of fractions: formal statement

[Source problem](https://mathoverflow.net/questions/333719) (2019)

Let $A$ be a Noetherian integral domain of finite Krull dimension with fraction field $F$. For $x\in H_k(BGL_{n+1}(A))$ and $y\in H_k(BGL_n(F))$ satisfying $j_{*n}(y)=\varphi_{*(n+1)}(x)$, the source asks, “Does that imply that $y$ is in the image of $\varphi_{*n}$?

## What the formal statement says

For any Noetherian integral domain $A$ of finite Krull dimension, any fraction field $F$ of $A$, and any $n,k\in\mathbb N$, consider degree-$k$ integral homology of the classifying spaces of the discrete groups $\mathrm{GL}_n$ and $\mathrm{GL}_{n+1}$ over these rings. If the image of a class $y$ over $F$ in rank $n$ under stabilization $g\mapsto\operatorname{diag}(g,1)$ equals the image of a class $x$ over $A$ under the rank-$n+1$ map induced by $A\hookrightarrow F$, then $y$ is in the image of the rank-$n$ map induced by $A\hookrightarrow F$.

## Scope notes

Both the rank $n$ and the homological degree $k$ are natural numbers, including zero. The ring $A$ is a comm ring with domain and noetherian ring. Finite Krull dimension means that krull dim le d A holds for some natural number $d$. The field $F$ has an Algebra A F structure with fraction ring A F, and both rings are in a common universe. We use general linear group with indices the n indices starting at zero over each ring. Stabilization adds a final $1$ on the diagonal, with zero entries between the two blocks. The maps $\varphi_n$ and $\varphi_{n+1}$ apply the fraction-field algebra map to the entries. We use group homology and group homology.map for homology of the classifying space of a discrete group, with trivial coefficients in a universe lift of $\mathbb{Z}$. The implication applies to each witness $y$ of the displayed equality.

The formal statement covers the source problem under these conventions.

## Status

Open

## Verification

Accepted by the official LeftToSolve checker at pin `265a623cd4aaaa17e6fb1dfbdce6b8438f0ad188`. The [Lean statement](statement.lean) has SHA-256 `50eebf4feece3ddd3a130158f7eb9758b7b50d97e63fb9286537018d4785d551`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-333719)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
