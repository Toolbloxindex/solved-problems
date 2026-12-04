# An issue with showing that an Iwasawa module has zero μ invariant: formal statement

[Source problem](https://mathoverflow.net/questions/315736) (2018)

The problem asks for the implication from freeness at every indicated specialization to vanishing of the μ-invariant of a finitely generated torsion Iwasawa module: “Suppose that I can show that $\frac{X}{(T+1-\chi^k(\gamma))X}$ is a free $\mathbb{Z}_p$ module for all $k\equiv 1\mod(p-1)$, does it follow that the $\mu$ invariant of $X$ is zero?

## What the formal statement says

For every odd prime $p$, let $M$ be a finitely generated torsion module over $\Lambda=\mathbb Z_p[[T]]$. If $M/(T+1-(1+p)^k)M$ is free over $\mathbb Z_p$ for every integer $k\equiv 1\pmod{p-1}$, then the Iwasawa μ-invariant of $M$, defined as the length of $M_{(p)}$ over $\Lambda_{(p)}$, is zero.

## Scope notes

The prime $p$ is a natural number. The standard cyclotomic character on the cyclotomic $\mathbb{Z}_p$-extension has a generator of value $1+p$ for odd $p$. At $p=2$ the principal cyclotomic character has image $1+4\mathbb{Z}_2$, which excludes $3$. The given coordinates identify the completed group ring with power series ℤ_[p], send $\gamma$ to $T+1$, and fix $\chi(\gamma)$ to the unit $1+p$. The index $k$ ranges over integers with congruence given by mod eq. The power of $1+p$ is taken in the unit group. Multiplication by the specialization factor has a linear-map range, and the quotient by that range is a $\mathbb{Z}_p$-module via the constant-series map. Finite generation, torsion, and freeness use module predicates. The μ-invariant is the length of the localized module at $(p)$, where $(p)$ is the kernel of coefficientwise reduction to power series over $\mathbb{Z}/p\mathbb{Z}$. Length is expressed in extended naturals.

The following material from the source is outside the formal statement. The parenthetical concern about finite kernels in pseudo-isomorphisms.

## Status

Proved elsewhere · [Proof page](https://www.tomdco.com/research/v0.0.202612030002/mo-315736) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/173919) · [Upstream proof](https://github.com/lefttosolve2/open-math-agents/blob/5190cc3f98639bc3c4a02ff704a365c0c1caeb40/proofs/mo-315736.lean)

## Verification

Accepted by the official LeftToSolve checker at pin `fdf6236534cb52012ed1dbcaac3180918a2e33e4`. The [Lean statement](statement.lean) has SHA-256 `8f0f268b2cb8a55e99431856c124af61cdfa766ca346882d9a3f53797b071d04`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-315736)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
