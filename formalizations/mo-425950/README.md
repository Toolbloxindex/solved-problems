# Uniqueness of Galois descent: formal statement

[Source problem](https://mathoverflow.net/questions/425950) (2022)

Let $Y,Z$ be $\mathbb{F}_p$-schemes equipped with identifications of their base changes with the same $\overline{\mathbb{F}_p}$-scheme $X$, and let $F$ be the absolute Frobenius of $\operatorname{Spec}\overline{\mathbb{F}_p}$. If $1_Y\times F$ and $1_Z\times F$, two endomorphisms of X are equal, can we deduce that $Y\cong Z$?

## What the formal statement says

For any prime $p$, let $Y$ and $Z$ be $\mathbb F_p$-schemes with specified isomorphisms from their base changes to a common $\overline{\mathbb F_p}$-scheme $X$. If transporting $\mathrm{id}_Y\times F$ and $\mathrm{id}_Z\times F$ along those isomorphisms gives the same endomorphism of the underlying scheme $X$, where $F$ is induced by the $p$th-power map on $\overline{\mathbb F_p}$, then $Y$ and $Z$ are isomorphic over $\mathbb F_p$.

## Scope notes

The prime $p$ is a natural number. The field $\mathbb{F}_p$ is the integers modulo p, lifted by ULift to the common universe of the schemes, and $\overline{\mathbb{F}_p}$ is its algebraic closure. Schemes over a field are objects of Over its spectrum. Base change is pullback along the spectrum map of the algebra inclusion, and the model identifications are isomorphisms over the algebraic closure. The map $F$ is contravariantly induced on the spectrum by the $p$th-power ring homomorphism frobenius. The endomorphisms of $X$ are morphisms of the underlying scheme. Each transported product map is characterized by preserving the projection to its model and acting by $F$ on the algebraic-closure projection. Their equality is expressed by the existence of one morphism satisfying both characterizations. The conclusion asserts an isomorphism over $\mathbb{F}_p$.

The following material from the source is outside the formal statement. the source comment’s suggested argument using the pushforward of the structure sheaf of the graph of an isomorphism.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030006/mo-425950) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/182916)

## Verification

Accepted by the official LeftToSolve checker at pin `48787d671245334ae39909bb348c9de7d0bd8058`. The [Lean statement](statement.lean) has SHA-256 `992ce8edef19b37f790dea35f510ca7e5cbfafd2ae08ada15b1f1eab7758d61d`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-425950)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
