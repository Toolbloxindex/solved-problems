# Comparison principle of the Monge–Ampère equation for discontinuous boundary data: formal statement

[Source problem](https://mathoverflow.net/questions/500073) (2025)

Let $u$, $v$ be convex functions on an open and bounded set $\Omega$ such that their lower semi-continuous envelopes satisfy $u_*\le v_*$ on the boundary and their Monge–Ampère measures satisfy $\mu_u\ge \mu_v$ in $\Omega$. Does it imply that $u\le v$?

## What the formal statement says

Let $n\ge 1$, let $\Omega\subseteq\mathbb R^n$ be bounded, open, and convex, and let $u,v$ be real-valued convex functions on $\Omega$. If the extended-real lower limit of $u$ along $\Omega$ is at most that of $v$ at every boundary point, and the Alexandrov Monge–Ampère mass of $u$ is at least that of $v$ on every Borel subset of $\Omega$, then $u(x)\le v(x)$ for every $x\in\Omega$.

## Scope notes

The ambient space is real Euclidean space indexed by the n indices starting at zero for an arbitrary positive natural number n. The real-valued functions are represented on the ambient space and are used only on Ω. convex on uses the usual convex-domain convention. The boundary is the topological frontier. The lower semi-continuous envelope there is the extended-real limit inferior along Ω, with infinite values allowed. The Alexandrov Monge–Ampère mass of a Borel subset of Ω is the Lebesgue volume of its subgradient image, using supporting affine functions tested on all of Ω. Measure dominance is tested on all such subsets, with masses in the extended nonnegative reals. The conclusion is pointwise on Ω.

The following material from the source is outside the formal statement. The problem's remark on inclusion of subgradient images under equal boundary envelopes and interior ordering, and its suggested comparison argument under finite total mass.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030002/mo-500073) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174354)

## Verification

Accepted by the official LeftToSolve checker at pin `d7fbdf5d99af2f5ed8205fea0f02f212de90edaf`. The [Lean statement](statement.lean) has SHA-256 `9172a92036744bf38b6052dca800fa3c7ed67d2a914a388c21e5e321cc723201`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-500073)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
