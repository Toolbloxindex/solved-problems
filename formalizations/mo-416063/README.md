# If a module over a group ring has no self-extensions, can it have any self-extension over subgroups?: formal statement

[Source problem](https://mathoverflow.net/questions/416063) (2022)

Let $G$ be an arbitrary group and $R$ a commutative ring. Let $X$ be a finitely generated left $RG$-module with $Ext^i_{RG}(X, X)=0$ for every $i\geq 1$, and let $H\leq G$ have finite index.

## What the formal statement says

Let $G$ be any group, $R$ any commutative ring with identity, and $X$ a finitely generated left $RG$-module with $\operatorname{Ext}^i_{RG}(X,X)=0$ for every $i\ge 1$. If $RG$ is left Noetherian, then for every finite-index subgroup $H\le G$ the restriction $X|_H$ satisfies $\operatorname{Ext}^i_{RH}(X|_H,X|_H)=0$ for every $i\ge 1$.

## Scope notes

Rings have an identity and modules are unital left modules. The group ring is monoid algebra, and X is a module cat object. The ring, group and module carrier have independent universes. Finite generation is finite, finite index is finite index, and left Noetherianity is noetherian ring. The restricted module is the image under restrict scalars along the group-ring homomorphism induced by the subgroup inclusion. Degrees are natural numbers. Vanishing means that ext is a subsingleton, since it has a zero element.

The following material from the source is outside the formal statement. The tentative bimodule argument and its proposed isomorphisms.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030008/mo-416063) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/188820)

## Verification

Accepted by the official LeftToSolve checker at pin `648b94a378f3e879941558e162cbf0c954ea906d`. The [Lean statement](statement.lean) has SHA-256 `e2f633287166d30bf21aadbdca78327eaec467772dfdd54b6a188211d7294ec6`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-416063)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
