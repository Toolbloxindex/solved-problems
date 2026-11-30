# Counting the vertices of two fans of rays

## In brief

Draw $n$ evenly spaced rays from each of two points, with an outward ray at each center. A meeting of two rays contributes a vertex. Reflection pairs the upper and lower intersections, so counting upper-ray pairs gives the vertex formula and its parity split.

## What this settles

For every $n\ge1$, the number of vertices of the two fans in OEIS A338042 has the stated parity formula, with the corresponding five-term recurrence and ordinary generating function.

## Why it matters

Focused contribution

The Lean proof verifies the geometric count and both algebraic descriptions of the same sequence.

## Prior work and attribution

Lars Blomberg introduced [OEIS A338042](https://oeis.org/A338042), and Stefano Spezia conjectured the formulas following his work. Sela Fried supplied the earlier proof in [Proofs of Ten Conjectures From the OEIS](https://cs.uwaterloo.ca/journals/JIS/VOL29/Fried/fried21.html), section 2.10.

The Toolbloxindex factory prepared this Lean development with GPT-6.2 Sol assistance. The release uses a named proposition for the statement and adapts the archive files for the pinned publication replay.

## Proof and replay

The [proof and reproduction instructions](PROOF.md) accompany the [formal statement](Claim.lean) and [full Lean proof](Proof.lean). The final declaration is `OMA.solution`.
