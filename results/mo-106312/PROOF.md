# A profinite group with a dense normal subgroup containing no nontrivial closed normal subgroup and with all open subgroups directly indecomposable and without nontrivial abelian normal subgroups

There is an infinite profinite group with a dense normal subgroup containing no nontrivial closed normal subgroup. All its open subgroups are directly indecomposable and have no nontrivial abelian normal subgroup.

## Proof

Take the inverse limit of finite group stages with localized blocks and shift actions. The resulting limit is infinite; the candidate subgroup obtained from the distinguished finite-stage data is normal and meets every basic open set. Within any open subgroup there are localized blocks with noncommuting commutators. Comparing blocks on the two sides of a stage forces any commuting direct decomposition to have a trivial factor, and rules out a nontrivial abelian normal subgroup. To see that the candidate contains no nontrivial closed normal subgroup, use the row tests and conjugation in the localized blocks to force any such subgroup, if nontrivial, to have elements outside the candidate. These tests are made at finite stages and then passed to the limit.

The official LeftToSolve checker verified the [complete Lean proof](https://github.com/Toolbloxindex/solved-problems/tree/v0.0.202612030003/results/mo-106312) at revision `c9727c1bf1211e8cb28bf56de308c409ae6eaf4c`. Found with AI assistance and verified in Lean 4. [Source problem](https://mathoverflow.net/questions/106312).
