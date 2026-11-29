# The four-row array recurrence

## In brief

How many ways can you place consecutive numbers starting at one in a four-row grid so that they increase to the right, down, and along both downward diagonals? There is one filling at width two and eight at width three. A published counting formula splits each filling at the moment its second row is completed. Grouping that formula by the number of entries already placed in the last two rows lets two finite differences reduce the count to boundary terms. This proves the conjectured recurrence and the equivalent formula involving rising factorials for every width in their stated ranges.

## What this settles

The order-two recurrence for OEIS A181198 holds at every positive width, and Kauers and Koutschan’s Pochhammer formula holds at every width of at least two.

## Why it matters

Substantial advance

The exact recurrence replaces the earlier double sum and guessed coefficients with a proved rule that determines every four-row count from its first two values.

## Sources

[Original conjectures](https://oeis.org/A181198) · [Kauers and Koutschan, §6.4 and Conjecture 18](https://cs.uwaterloo.ca/journals/JIS/VOL26/Koutschan/kout4.pdf) · [Earlier count of Vera López et al.](https://doi.org/10.1016/j.laa.2017.05.027) · [Earlier recurrence-existence result](https://www.tomdco.com/proofs/v1.65.0/a181198-d-finite)
