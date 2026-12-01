# A zero-factor counterexample to division of singular cochains

## In brief

On a one-point space, the zero singular 1-cochain annihilates the constant-one 1-cochain under the cup product. Yet it cannot divide that cochain, since its cup product with every 0-cochain is zero.

## What this settles

The zero left factor on a one-point space refutes the proposed division rule for singular cochains in degree one.

## Why it matters

Focused contribution

The formal check identifies the zero-factor exception and separates it from the nonvanishing variant.

## Prior work and attribution

Ali Taghavi posed the question, and Alex Degtyarev identified the zero-factor obstruction in the [original discussion](https://mathoverflow.net/questions/195056). The author then asked about an additional nonvanishing condition.

The Toolbloxindex factory prepared the Lean proof with GPT-6.2 Sol assistance. The public edition uses a named proposition for the statement and adapts the archive files for the pinned publication replay.

## Proof and replay

The [proof and reproduction instructions](PROOF.md) accompany the [formal statement](Claim.lean) and [full Lean proof](Proof.lean). The audited declaration is `OMA.disproof`.
