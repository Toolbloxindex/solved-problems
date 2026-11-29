# Five-row increasing arrays

## In brief

How many ways can the integers 1 through 20 fill a five-by-four rectangle if they must increase to the right, down and along both downward diagonals? There are 985. To count them, place the numbers in order and record how far each row has filled. The partially filled rows act like particles moving along a line. Two cannot occupy the same position. Counting walks that return to the empty line gives a formula with two summation indices at every width of at least two.

Kauers and Koutschan proposed a recurrence that would determine every five-row count. Using Ping Sun's theorem for three rows, the proof reduces their conjecture to a formula for the change in the five-row count when one column is added. Proving that change from the two-index count remains open.

## What this settles

For every positive width the OEIS A181199 recurrence is equivalent to a first-order relation with the three-row count, and a two-index formula counts the actual five-row fillings at every width of at least two, while the first-order relation remains open.

## Why it matters

Focused contribution

The known three-row count replaces the inner sum in the conjectured five-row formula and leaves a single change in width to prove.

## Proof and sources

The mixed relation and its degree check appear in the main proof. The winding formula is derived from the signed exclusion walk. The exact checker runs with Python's standard library. [Proof](PROOF.md) · [Counting formula](WINDING-FORMULA.md) · [Operator](SOURCE-OPERATOR.md) · [Independent review](REVIEW.md) · [OEIS A181199](https://oeis.org/A181199/internal) · [Kauers and Koutschan](https://arxiv.org/html/2303.02793#S6.SS4) · [Sun's three-row theorem](https://arxiv.org/pdf/1506.07256)
