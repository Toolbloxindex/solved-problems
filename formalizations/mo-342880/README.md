# Spreading out a morphism of the generic fibers: formal statement

[Source problem](https://mathoverflow.net/questions/342880) (2019)

Let $X$ and $Y$ be finite type schemes over $\mathrm{Spec} \mathbb{Z}$ and let $f_\xi : X_\xi \rightarrow Y_\xi$ be a morphism between the generic fibers. Then $f_\xi$ spreads out to a morphism $g_U : X_U \rightarrow Y_U$ over some open $U \subset \mathrm{Spec} \mathbb{Z}$.

## What the formal statement says

Let $X$ and $Y$ be finite type schemes over $\mathrm{Spec} \mathbb{Z}$ and let $f_\xi : X_\xi \rightarrow Y_\xi$ be a morphism between the generic fibers. Then $f_\xi$ spreads out to a morphism $g_U : X_U \rightarrow Y_U$ over some open $U \subset \mathrm{Spec} \mathbb{Z}$. Furthermore, if $f_\xi$ also spreads out to $h: X_V \rightarrow Y_V$ over $V \subset \mathrm{Spec}\mathbb{Z}$, then $g_W = h_W$ for some non-empty open $W\subset U \cap V$.

## Scope notes

The base is the scheme Spec ℤ. Its generic point is represented by Spec ℚ → Spec ℤ induced by the integer-to-rational ring map. The rings are lifted to the universe of the schemes. Finite type means locally of finite type and quasi-compact. Opens are scheme opens with their induced open subschemes. Inclusion allows equality. Fibers and restrictions are categorical pullbacks. A morphism over a base preserves the projection to it. An extension over an open has the given generic fiber via the factorization of the generic point through that open. Agreement over the smaller open means that one morphism over it is the restriction of both extensions.

The following material from the source is outside the formal statement. The steps in the author's attempted proof by affine covers and gluing.

## Status

Proved by us · [Proof page](https://www.tomdco.com/proofs/v0.0.202612030006/mo-342880) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/187164)

## Verification

Accepted by the official LeftToSolve checker at pin `7076716b95b9c4c3e3f0ee1663d012ff996644a3`. The [Lean statement](statement.lean) has SHA-256 `082406279bf14d489e63e15729ab2fbe7a90a962fa22ec2f671b13162102a508`.

[Formal statement page](https://www.tomdco.com/proofs/formalizations/mo-342880)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
