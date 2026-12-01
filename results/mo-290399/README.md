# Strong-dual irreducibility forces closed-subspace irreducibility over the p-adics

## In brief

A closed invariant subspace of a Hausdorff locally convex p-adic representation gives an invariant annihilator in its strong dual. Continuous linear separation makes the annihilator nonzero and proper whenever the original subspace is proper and nonzero.

## What this settles

For a continuous Lie algebra action over the p-adics on the stated Hausdorff locally convex space, topological irreducibility of its strong dual implies topological irreducibility of the original action.

## Why it matters

Focused contribution

Lean checks the annihilator argument and the separation needed for the closed-subspace formulation.

## Prior work and attribution

Qiaochu Yuan suggested the invariant-annihilator argument in the [source discussion](https://mathoverflow.net/questions/290399). The separation step is the locally convex non-Archimedean Hahn–Banach method described in Peter Schneider’s Nonarchimedean Functional Analysis, section 9.

The Toolbloxindex factory prepared the Lean proof with GPT-6.2 Sol assistance. The public edition uses a named proposition for the statement and adapts the archive files for the pinned publication replay.

## Proof and replay

The [proof and reproduction instructions](PROOF.md) accompany the [formal statement](Claim.lean) and [full Lean proof](Proof.lean). The audited declaration is `OMA.solution`.
