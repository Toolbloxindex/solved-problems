# An ordinary mapping cylinder of a trivial fibration can fail to be a fibration

## In brief

The ordinary quotient mapping cylinder can fail homotopy lifting even when the map used to form it is a product projection. The example uses a countably infinite discrete fibre and a product of real lines as the base.

## What this settles

For arbitrary topological spaces, the ordinary quotient mapping-cylinder projection of a trivial Hurewicz fibration need not be a Hurewicz fibration.

## Why it matters

Focused contribution

The example shows where the choice of topology in the mapping-cylinder construction is essential.

## Prior work and attribution

Jeff Strom asked the question on [MathOverflow](https://mathoverflow.net/questions/49533). [Strøm’s construction](https://ncatlab.org/nlab/files/Strom_HomotopyCategory.pdf) modifies the topology to obtain a fibration. [Melikhov’s uniform construction](https://arxiv.org/abs/1106.3249), also mentioned in the source, uses a different topology.

The Toolbloxindex factory prepared the Lean proof with GPT-6.2 Sol assistance. The public edition uses a named proposition for the statement and adapts the archive files for the pinned publication replay.

## Proof and replay

The [proof and reproduction instructions](PROOF.md) accompany the [formal statement](Claim.lean) and [full Lean proof](Proof.lean). The audited declaration is `OMA.disproof`.
