# A Tribonacci identity for the greedy-queens recurrence

## In brief

The greedy-queens sequences record two coordinates of successive positions. Their difference at step $n$, after subtracting $n$, counts the occurrences of $1$ in the first $n-1$ letters of the zero-based Tribonacci word. This edition formalizes that identity for the explicit greedy recurrence in the Lean statement.

## What this settles

For every $n\ge1$, the sequences satisfying the formalized greedy-queens recurrence have shifted difference equal to the number of occurrences of $1$ in the first $n-1$ letters of the Tribonacci word.

## Why it matters

Focused contribution

The Lean proof checks the connection between the stated recurrence and two partitions induced by the Tribonacci substitution.

## Prior work and attribution

N. J. A. Sloane proposed the identity in [OEIS A276797](https://oeis.org/A276797). F. Michel Dekking, Jeffrey Shallit and N. J. A. Sloane proved the greedy-queens identities in [Queens in Exile](https://doi.org/10.37236/8905). A separate Lean proof by CydeWeys is [credited on Left to Solve](https://github.com/lefttosolve2/open-math-agents/pull/100982).

The Toolbloxindex factory prepared this Lean development with GPT-6.2 Sol assistance. The release uses a named proposition for the statement and adapts the archive files for the pinned publication replay.

## Proof and replay

The [proof and reproduction instructions](PROOF.md) accompany the [formal statement](Claim.lean) and [full Lean proof](Proof.lean). The final declaration is `OMA.solution`.
