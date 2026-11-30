# Descent of flatness for toric monoid inclusions

## In brief

Nested sharp rational polyhedral cones give an inclusion of dual lattice monoids. Fred Rohrer asked whether flatness of the induced algebra map forces flatness of that monoid inclusion. The Lean proof turns a common translate into a common predecessor using a relation in the flat algebra.

## What this settles

For the dual lattice monoids of nested sharp rational polyhedral cones, flatness of the induced algebra map over any nonzero commutative ring implies flatness of the monoid inclusion.

## Why it matters

Focused contribution

This Lean formalization verifies the toric case using the coefficient argument from the general theory of flat monoid actions.

## Prior work and attribution

[Fred Rohrer posed the toric question on MathOverflow](https://mathoverflow.net/questions/254047/descent-of-flatness-from-algebras-to-monoids-ii) and Benjamin Steinberg pointed out the common-translate intersection criterion in the comments. Arthur Ogus’s [Lectures on Logarithmic Algebraic Geometry](https://doi.org/10.1017/9781316941614), Proposition 4.3.7, gives the flatness criterion and the underlying coefficient argument for integral monoid actions. Base change to a residue field and the single-field argument give the descent step in this setting.

The Toolbloxindex factory prepared this Lean development with GPT-6.2 Sol assistance. The release uses a named proposition for the statement and adapts the archive files for the pinned publication replay.

## Proof and replay

The [proof and reproduction instructions](PROOF.md) accompany the [formal statement](Claim.lean) and [full Lean proof](Proof.lean). The final declaration is `OMA.solution`.
