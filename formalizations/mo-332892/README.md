# Does there exist a Runge Fatou–Bieberbach in each Fatou–Bieberbach domain?: formal statement

[Source problem](https://mathoverflow.net/questions/332892) (2019)

Given a Fatou-Bieberbach domain $\Omega$, does there exists a Runge Fatou-Bieberbach domain $\Omega^\prime$ such that $\Omega^\prime \subseteq \Omega$?” The proposition asserts this existence for every Fatou-Bieberbach domain in every dimension.

## What the formal statement says

For every $n\in\mathbb N$, each proper domain $\Omega\subset\mathbb C^n$ biholomorphic to $\mathbb C^n$ contains a proper domain $\Omega'\subset\mathbb C^n$ that is also biholomorphic to $\mathbb C^n$, with $\Omega'=\Omega$ allowed. For every holomorphic function $h:\Omega'\to\mathbb C$ and every compact $K\subseteq\Omega'$, there is a sequence of complex polynomials in the ambient coordinates converging uniformly to $h$ on $K$.

## Scope notes

The dimension n ranges over ℕ, and the ℂ-valued tuples of length n models ℂ^n for both domains. A domain is open and connected, with nonemptiness included in connected. A Fatou-Bieberbach domain is a proper subset of the ambient space and the range of an entire map with a holomorphic inverse on that range. Complex Fréchet differentiability expresses holomorphicity through Differentiable and differentiable on. Functions on domains are represented by ambient functions restricted to those domains. Runge approximation uses complex-valued holomorphic functions, compact subsets of the domain, and sequences indexed by ℕ of multivariate polynomial (the n indices starting at zero) ℂ polynomials evaluated at the ambient coordinates. tendsto uniformly on with the direction of increasing indices expresses uniform convergence on the chosen compact set. The containment of the two domains allows equality.

The following material from the source is outside the formal statement. Wold's existence result for non-Runge Fatou-Bieberbach domains, the comment's problem about larger Fatou-Bieberbach domains, or the cited example of exhaustion by non-Runge Fatou-Bieberbach domains.

## Status

Open

## Verification

Accepted by the official LeftToSolve checker at pin `cee2408eaae2aba6b55f8ccb94788187869ae987`. The [Lean statement](statement.lean) has SHA-256 `122a803b01fa4e6aa59ca3b06161acba7f3ed349966ff78f2c6517bba01b3b0e`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-332892)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
