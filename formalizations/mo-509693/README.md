# Structure of residually nilpotent groups with nilpotent quotients: formal statement

[Source problem](https://mathoverflow.net/questions/509693) (2026)

The problem assumes that $G$ is finitely generated, residually finite, and residually nilpotent, that its proper quotients are virtually nilpotent with a common nonnegative Hirsch length bound, and that it has an infinite normal subgroup whose lower central terms all have finite index. Here $\mathcal{C}(G)$ consists of the quotients of finite-index subgroups of $G$.

## What the formal statement says

For every finitely generated residually finite group with trivial intersection of its lower central series, assume one Hirsch length bound works for the virtually nilpotent quotients by all nontrivial normal subgroups, and assume some infinite normal subgroup has a lower central series consisting of subgroups of finite index in it. Then some finite-index subgroup maps onto a group isomorphic to a semidirect product with an infinite normal factor in which every term of the factor's own lower central series has finite index.

## Scope notes

supplies finite generation, residual finiteness, nilpotence, subgroup normality, subgroup index finiteness, lower central series, quotient groups and semidirect products. starts the lower central series of the full group at index zero, corresponding to $\gamma_1$, so all natural indices implement $c \geq 1$. A proper quotient has nontrivial kernel and can be trivial. The Hirsch bound is a natural number, representing a nonnegative integer. The Hirsch length of a virtually nilpotent quotient is computed in a finite-index nilpotent subgroup by counting infinite cyclic factors of a finite subnormal cyclic series. Subquotient membership is expressed by a surjective homomorphism from a finite-index subgroup. The semidirect product uses a homomorphism from the second factor to the automorphisms of the first, and the second factor may be trivial. The ambient group and existential group types use the same arbitrary universe, in which subgroups, quotients and both factors have representatives.

The following material from the source is outside the formal statement. The motivation concerning just non-virtually nilpotent groups, maximal torsion-free nilpotent quotients, and analogues for soluble groups.

## Status

Open

## Verification

Accepted by the official LeftToSolve checker at pin `5467dc95618ceeb997b995d54de48b1f0c3a58f7`. The [Lean statement](statement.lean) has SHA-256 `07ef850d13680c0d8f11c2ca7a47130e1eae742fe94ebae4edf9687e97289836`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-509693)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
