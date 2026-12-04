# Class group p-torsion: formal statement

[Source problem](https://mathoverflow.net/questions/348318) (2019)

For each fixed odd prime $p$, the problem asks whether the size of the $p$-torsion of the ideal class group of the specified degree $p$ extension $K$ is unbounded as the prime $\ell \equiv 1 \pmod{p}$ varies. “Is it possible that the $p$-torsion of the class group of $K$ becomes arbitrarily large or is there an upper bound (depending on $\ell$ maybe)?

## What the formal statement says

For each odd prime $p$ and each natural number $B$, there exist a prime $\ell\ne p$ with $\ell\equiv 1\pmod p$ and an intermediate field $\mathbb Q(\zeta_p)\subseteq K\subseteq\mathbb Q(\zeta_{p\ell})$ of degree $p$ over $\mathbb Q(\zeta_p)$, where $\zeta_p=\zeta_{p\ell}^{\ell}$. The subgroup of the ideal class group of $K$ consisting of classes whose $p$th power is the identity has strictly more than $B$ elements. The assertion concerns unboundedness as the prime varies and gives no estimate in terms of that prime.

## Scope notes

The primes and size thresholds are natural numbers, and congruence is congruence of natural numbers. The ambient compositum is cyclotomic field (p * ℓ) ℚ. Adjoining the $\ell$th power of its chosen primitive $(p\ell)$th root of unity to $\mathbb{Q}$ gives the copy of $\mathbb{Q}(\zeta_p)$ inside that compositum. The unique field $K$ specified in the problem is selected as an intermediate field of relative degree $p$, measured by finite module dimension. The $p$-torsion is the kernel of the $p$th power map on class group (𝓞 K). Its size is the natural cardinality of this finite subgroup. Unboundedness requires a size strictly above every natural threshold for the fixed $p$.

The following material from the source is outside the formal statement. The background assertions on splitting of $\ell$, uniqueness of the degree $p$ extension and nontriviality of its $p$-torsion. The broader dependence on $\ell$, possible $\ell$-dependent estimates and the numerical observations and conditional bound in the answer are outside the unboundedness assertion.

## Status

LeftToSolve PR · [Proof page](https://www.tomdco.com/research/v0.0.202612030004/mo-348318) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/175274)

## Verification

Accepted by the official LeftToSolve checker at pin `5adda270ce9b8a94683d9de2b3ce4d33a0988a8e`. The [Lean statement](statement.lean) has SHA-256 `5fcf0163a5fa36aea9c95c0ee3d87cb8233971eb8330fd32cec5922ae3161f53`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-348318)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
