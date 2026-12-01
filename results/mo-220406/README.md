# Smooth families on the real line are not ind-representable

## In brief

The smooth-function presheaf sends a test manifold $S$ to the smooth real-valued functions on its product with the real line. A filtered presentation by finite-dimensional smooth manifolds would impose a finite-dimensional bound on transverse derivatives that these smooth families violate.

## What this settles

For the real line, the presheaf of smooth families of real-valued functions is not a filtered colimit of representable presheaves on the stated category of manifolds.

## Why it matters

Focused contribution

The example gives a negative answer to the universal ind-representability question.

## Prior work and attribution

The [original discussion](https://mathoverflow.net/questions/220406) includes Tom Goodwillie’s tangent-direction idea and Zhen Lin’s reduction to equalizing parallel arrows. The Lean proof follows that obstruction, with the real line as the fixed manifold.

The Toolbloxindex factory prepared the Lean proof with GPT-6.2 Sol assistance. The public edition uses a named proposition for the statement and adapts the archive files for the pinned publication replay.

## Proof and replay

The [proof and reproduction instructions](PROOF.md) accompany the [formal statement](Claim.lean) and [full Lean proof](Proof.lean). The audited declaration is `OMA.disproof`.
