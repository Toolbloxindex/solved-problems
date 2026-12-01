# Existence of a uniform degree bound for graph-automorphism invariants

## In brief

Fix the number of vertices. Each graph has a finitely generated invariant ring, and only finitely many graphs have that vertex count. Taking the maximum of the generating degrees over them proves that a uniform bound exists.

## What this settles

For every fixed vertex count, the invariant rings of all simple graphs on that many vertices admit generators with a common degree bound.

## Why it matters

Focused contribution

The proof formalizes the existence of a bound that depends only on the vertex count.

## Prior work and attribution

The [MathOverflow question](https://mathoverflow.net/questions/433948) explicitly records a bound for general permutation subgroups. [Göbel’s work on permutation invariants](https://www.sciencedirect.com/science/article/pii/S0747717185710176) gives an earlier explicit bound. The Lean result verifies existence by a finite maximum.

The Toolbloxindex factory prepared the Lean proof with GPT-6.2 Sol assistance. The public edition uses a named proposition for the statement and adapts the archive files for the pinned publication replay.

## Proof and replay

The [proof and reproduction instructions](PROOF.md) accompany the [formal statement](Claim.lean) and [full Lean proof](Proof.lean). The audited declaration is `OMA.solution`.
