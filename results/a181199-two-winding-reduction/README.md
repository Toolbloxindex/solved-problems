# The five-row rectangle recurrence

## In brief

How many ways can you fill a five-row rectangle with $`1,\ldots,5n`$ so that the entries increase to the right, down and along both downward diagonals? At width three, there are four independent choices between pairs of cells, giving $`2^4=16`$ fillings. The proof follows unfinished rows as particles moving along a line. In the difference between consecutive widths, a two-index sum cancels down to a boundary term determined by the known three-row counts. This proves both the order-three recurrence and the published nested-sum formula at every positive width.

## What this settles

For every integer $`n\ge1`$, the actual five-row fillings counted by A181199 satisfy Koutschan's order-three recurrence and Kauers and Koutschan's nested-sum formula in Conjecture 19.

## Why it matters

Substantial advance

The proof turns the recurrence guessed from finitely many widths into an exact rule for computing the five-row counts at any width.

## Sources

Sun proved the needed three-row identity, and the earlier version gave the two-index count and the equivalent first-order relation. The new width certificate connects them. [Kauers and Koutschan, Conjecture 19](https://arxiv.org/html/2303.02793#S6.SS4) · [OEIS A181199](https://oeis.org/A181199/internal) · [Sun](https://arxiv.org/abs/1506.07256) · [Earlier reduction, v1.69.0](https://www.tomdco.com/research/v1.69.0/a181199-two-winding-reduction)

## Reproducing the proof

The argument and its certificates are in this edition. Run `python3 -I -S verify.py` from the directory containing the proof, the two JSON tables and the companion scripts. The final line is `PASS`. The verifier checks algebraic identities over the rationals and the three initial steps. The independent review also tests the moving boundaries by direct summation. [Proof](PROOF.md) · [Independent review](REVIEW.md)

The written proof was developed with Codex using GPT-6.2 Sol and independently reviewed using GPT-6.2 Astra. The earlier edition established the two-index count and the reduction to a mixed first-order identity. This edition proves that identity at all positive widths.
