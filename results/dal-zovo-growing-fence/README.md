# Repeated labels on a growing two-cell strip

## In brief

Dal Zovo asks how to count fillings in which a cell can hold several labels and all labels in a smaller cell must come before any label in a larger one. In his printed strip with two cells per row, the comparisons alternate along a path. The two-row strip has five fillings with one label per cell and thirty-two fillings with one extra label.

We derive a generating function that counts all heights and label totals at once, and prove a relative estimate that stays accurate as the height grows with any bounded number of extra labels per cell. An earlier tableau determinant also gives the exact counts. The relative estimate isolates the effect of a growing number of extra labels.

## What this settles

For Dal Zovo's printed strip with two cells per row and translation $(1,-1)$, we give the exact generating function over height and label total and prove a relative counting asymptotic uniform for bounded excess per cell, with wider strips and unbounded excess per cell outside the result.

## Why it matters

Substantial advance

Earlier tableau formulas give exact coefficients, and the uniform estimate shows how repeated labels change the count from the sparse regime through a fixed positive number of extras per cell.

## Source and proof

The source is Dal Zovo's May 2026 preprint, §2.2 and §4. The proof represents each cell by an extreme order statistic and extracts a leading pole. The companion derives the same series from Matsumura's determinant and checks the pole prefactor by an eigenfunction computation. It also compares the model with prior alternating ordered partitions and ordinary diagonal strips. [Dal Zovo](https://arxiv.org/html/2605.29520v1) · [Proof](PROOF.md) · [Earlier formulas and independent checks](PRIOR-FORMULAS.md)

The written argument was prepared with AI assistance. Run `python3 -I -S check_counts.py` from this directory to reproduce the finite controls. The final line is `PASS`. [Checker](check_counts.py) · [Replay](counts-replay.txt)
