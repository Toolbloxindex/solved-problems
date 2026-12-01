# Weak convergence of divergence-free fields need not give a strongly convergent subsequence

## In brief

Translate one smooth, compactly supported divergence-free field to disjoint regions of the plane. The fields tend weakly to zero in the solenoidal Sobolev space, but their positive norms stay constant.

## What this settles

On the unbounded plane, a weakly convergent sequence in the solenoidal Sobolev space can have no subsequence converging strongly in the divergence-free square-integrable space to its weak limit.

## Why it matters

Focused contribution

The example identifies loss of compactness on an unbounded domain in the stated Navier–Stokes argument.

## Prior work and attribution

In the [source discussion](https://mathoverflow.net/questions/242028), Michael Renardy explains that a bounded domain gives the conclusion through compact embedding. The stated question allows unbounded domains.

The Toolbloxindex factory prepared the Lean proof with GPT-6.2 Sol assistance. The public edition uses a named proposition for the statement and adapts the archive files for the pinned publication replay.

## Proof and replay

The [proof and reproduction instructions](PROOF.md) accompany the [formal statement](Claim.lean) and [full Lean proof](Proof.lean). The audited declaration is `OMA.disproof`.
