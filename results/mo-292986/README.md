# Two covariant-derivative conditions rule out limit cycles on the round sphere

## In brief

On the round two-sphere, rotating tangent vectors by a quarter turn commutes with the Levi-Civita connection. Either covariant-derivative condition in the question forces integral curves to follow great circles. A global analytic tangent field satisfying either condition vanishes.

## What this settles

Neither stated covariant-derivative condition permits a nonconstant periodic trajectory of a real analytic tangent field on the round two-sphere.

## Why it matters

Focused contribution

The Lean proof verifies Robert Bryant’s negative answer to the limit-cycle question.

## Prior work and attribution

Ali Taghavi posed the question on [MathOverflow](https://mathoverflow.net/questions/292986). Robert Bryant explained in the comments that the two conditions are equivalent and force the global field to vanish.

The Toolbloxindex factory prepared the Lean proof with GPT-6.2 Sol assistance. The public edition uses a named proposition for the statement and adapts the archive files for the pinned publication replay.

## Proof and replay

The [proof and reproduction instructions](PROOF.md) accompany the [formal statement](Claim.lean) and [full Lean proof](Proof.lean). The audited declaration is `OMA.disproof`.
