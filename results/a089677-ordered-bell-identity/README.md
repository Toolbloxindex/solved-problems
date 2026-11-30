# The ordered Bell number identity for OEIS A089677

## In brief

Set the zeroth ordered Bell number to zero and take the alternating binomial transform. The resulting sequence is OEIS A089677. This edition checks the direct ordered Bell number formula using the Stirling recurrence.

## What this settles

For every integer $n\ge0$, OEIS A089677 equals half the difference between the ordinary ordered Bell number at $n$ and $(-1)^n$.

## Why it matters

Focused contribution

The proof formalizes the binomial-transform identity listed alongside the sequence.

## Prior work and attribution

Mario Catalani created [OEIS A089677](https://oeis.org/A089677), and Vladeta Jovovic recorded the closed formula in January 2005. The same catalogue entry separately describes a matrix-inverse characterization in a comment by Gottfried Helms. That matrix characterization remains outside this edition’s scope.

The Toolbloxindex factory prepared this Lean development with GPT-6.2 Sol assistance. The release uses a named proposition for the statement and adapts the archive files for the pinned publication replay.

## Proof and replay

The [proof and reproduction instructions](PROOF.md) accompany the [formal statement](Claim.lean) and [full Lean proof](Proof.lean). The final declaration is `OMA.solution`.
