# Cone avoidance and Π⁰₁-classes: formal statement

[Source problem](https://mathoverflow.net/questions/482264) (2024)

Suppose $X \subseteq 2^{\omega}$ is nonempty and $\Pi^0_1$ relative to $a$. Assume $c_0 \nleq_T b_0 \oplus a$ and $c_1 \nleq_T b_1 \oplus a$.

## What the formal statement says

Let $a,b_0,b_1,c_0,c_1$ be any binary sequences and let $X\subseteq 2^\omega$ be a nonempty class specified by forbidding an $a$-computably enumerable set of finite prefixes. If $c_i\nleq_T b_i\oplus a$ for both $i=0,1$, where $\oplus$ interleaves the two oracles, then there is a single $y\in X$ for which $c_i\nleq_T b_i\oplus y$ for both indices.

## Scope notes

Cantor space consists of functions from zero-based natural indices to Booleans. A join interleaves its first oracle at even indices and its second at odd indices. An oracle-enumerable predicate is witnessed by an ordinary Computable Boolean test on an input, a finite oracle prefix, and a natural stage. Turing reducibility means that the graph of the reduced sequence is enumerable relative to the reducing oracle. A relative $\Pi^0_1$ class consists of the sequences with no prefix in a relatively enumerable set of forbidden finite binary strings. The empty string is allowed as a prefix.

The following material from the source is outside the formal statement. The problem's observation for $b_0 = b_1$ and the answer's discussion of incomparable Turing degrees.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030007/mo-482264) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/189330)

## Verification

Accepted by the official LeftToSolve checker at pin `5de74deb98d822e629454f506d437094be42356e`. The [Lean statement](statement.lean) has SHA-256 `e1ee631caa4ca5d908f51bf8bc74d9640be7b0a0e5d64d6180d5647fc64a133d`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-482264)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
