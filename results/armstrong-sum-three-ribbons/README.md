# Equal-length ribbons in Armstrong’s sum-three slices

## In brief

Armstrong asks whether consecutive coprime cuts divide a lattice box into regions that can each be partitioned into saturated chains of the same length. On the slice of weight three, record the positions of the three units in increasing order, allowing repetitions. Moving a unit one place increases one suffix sum by one, so no lattice point fits between those two points. When the parameter is five, the slice contains 20 points and the construction divides them into four chains of five. Complementing the coordinates and reversing each chain gives the opposite slice.

## What this settles

For every integer a≥5 coprime to six, the slices of weights 3 and (a−1)²−3 each admit a partition into saturated chains of exactly a vertices, while Armstrong’s conjecture for other cuts remains open.

## Why it matters

Substantial advance

The earlier conditional construction needed a partition with prescribed endpoints, and the fully checked induction now supplies both partitions at every eligible size.

## Formalization and prior work

This formalizes the two-slice theorem published at v1.49.0. The finite tables supply the initial covers, and the two extensions cover every later size in both residue classes. The proof checks every adjacent move, the unique location of every vertex, and the source order under complement. The final theorem is `ArmstrongBox.sum_three_ribbon_partitions`. LeanVerification.json lists the modules in replay order. [Written proof and base data](https://github.com/Toolbloxindex/solved-problems/tree/827e4306531dc9dbface4e3312f7e00bb2288438/results/armstrong-sum-three-ribbons) · [Source conjecture](https://doi.org/10.1007/s00026-026-00819-9) · [Formal statement and proof](RibbonTheorem.lean) · [Independent review](REVIEW.md)
