# Stickelberger’s annihilation theorem over an arbitrary number field: formal statement

[Source problem](https://mathoverflow.net/questions/278866) (2017)

For a fixed $K\neq\mathbb{Q}$, is there always at least one prime $p$ such at Cl$(K(\zeta_p))$ is not annihilated by $J_p$?” Here $p$ must satisfy the preceding hypothesis $[K(\zeta_p):K]=p-1$.

## What the formal statement says

For every number field $K$ with $[K:\mathbb Q]>1$, there is a prime $p$ with $[K(\zeta_p):K]=p-1$ such that some element of the Stickelberger ideal acts nontrivially on some ideal class of $K(\zeta_p)$. With $\sigma_a(\zeta_p)=\zeta_p^a$, this ideal consists of the integral group-ring elements that are integral group-ring multiples of $\sum_{a=1}^{p-1}(a/p)\sigma_a^{-1}$ in the rational group ring.

## Scope notes

A number field is a number field, and $K\neq\mathbb Q$ means $[K:\mathbb Q]>1$. The prime and degrees are natural numbers, with the full-degree condition written as $[K(\zeta_p):K]+1=p$. cyclotomic field supplies $K(\zeta_p)$ and zeta supplies a primitive root. In full degree the exponent of the action on that root identifies the Galois group with $(\mathbb Z/p\mathbb Z)^\times$. The coefficient of $\sigma_a^{-1}$ in the rational Stickelberger element is $a/p$, with $1\le a\le p-1$. The Stickelberger ideal consists of the integral group-ring elements that are integral group-ring multiples of this rational element. The class group is class group of ring of integers. Nonzero integral ideals represent its classes. An automorphism acts by mapping the ideal, and an integral group-ring element acts by the product of the resulting classes raised to its integer coefficients. The identity class is written multiplicatively as $1$.

The following material from the source is outside the formal statement. The introductory assertions about annihilation over $\mathbb Q$ and failure over general base fields, the proposed sufficiency criterion involving a prime divisor of a minus class group, and the connection to Galois module structure.

## Status

LeftToSolve PR · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174136)

## Verification

Accepted by the official LeftToSolve checker at pin `729ec0329c72abbb63fde811255498a4f044705a`. The [Lean statement](statement.lean) has SHA-256 `4c94b8e7fc3fa87a095637174aafe6cf42852ab1079a31cbce4b77a69f78f57b`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-278866)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
