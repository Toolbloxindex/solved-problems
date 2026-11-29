# The central part of the symmetric divisor-sum diagram for OEIS A377654

## In brief

OEIS A377654 lists squares whose symmetric divisor-sum diagram has a center part of width one and area equal to the square root. A divisor of an odd square contributes one unit of width from its own column up to twice its value. For $15^2$, the intervals from 9 and 15 overlap at column 15 and rule out width one throughout the center part. For every square in the sequence, the center part is strictly smaller than all the others, and the roots are exactly the numbers in OEIS A244579.

## What this settles

Both conjectures in OEIS A377654 hold at every positive index, with strict central minimality among the diagram parts and termwise equality to the squares of OEIS A244579.

## Why it matters

Focused contribution

The divisor gaps that count the parts of the diagram at the root also determine whether the square has the specified center part, extending the earlier finite checks to every index.

## Prior work and verification

Hartmut F. W. Höft recorded the two conjectures in 2024 with checks through $10^8$. The proof uses the source width and area formulas, the earlier divisor-gap criterion for A244579, and the pairing of divisor intervals. Höft's earlier work gives the general connection between areas and groups of divisors. [A377654](https://oeis.org/A377654/internal) · [A244579](https://oeis.org/A244579/internal) · [Area formulas](https://oeis.org/A384149/a384149.pdf)

The written argument in `PROOF.md` proves the all-index claims. `python3 replay.py 10000` checks the source formulas against the divisor-gap criterion for the first 10,000 positive roots.
