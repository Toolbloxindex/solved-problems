# Repeated-cell tableaux on fixed diagrams

## In brief

Dal Zovo asks how to count fillings of a diagram when each cell can hold several labels and every label in a smaller cell must precede every label in a larger cell. Reading the labels in order gives a word in the cells. After each first visit, repeats can use the maximal cells already visited. This yields a finite exponential generating function and explains the growth of the count as more labels are available.

The sign of the strip translation matters. In two rows of two cells, the coordinates printed in the paper allow five ordinary fillings and give growth $n^2 2^n/8$ at large label count. With increasing row endpoints the same four cells form a chain, and the count grows cubically. The general formula covers both. The two-parameter limit with a growing diagram remains open here.

## What this settles

For every fixed finite diagram in Dal Zovo's product order, we give an explicit exponential generating function and recurrence in the number of labels, determine the growth by chains of maximum antichains, and compute the rectangular-hook leading coefficient for every strip with the printed translation $(1,-1)$, with recurrences and asymptotics in growing diagram size remaining outside the result.

## Why it matters

Focused contribution

Earlier skew-tableau formulas count the fillings, and the poset proof explains the growth rate and the power of the label count directly from the geometry of the allowed repeats.

## Source and proof

The source is Dal Zovo's May 2026 preprint, equations (2), (4)–(6) and Section 4. The proof includes both coordinate conventions on four cells. The companion derives the printed-strip leading term from Matsumura's earlier skew Grothendieck determinant, separately from the poset argument. The shape and its cell order are fixed throughout each limit. [Dal Zovo](https://arxiv.org/html/2605.29520v1) · [Proof](PROOF.md) · [Prior work and determinant derivation](PRIOR-FORMULAS.md)

The written argument was prepared with AI assistance. The Python standard-library companion checks both four-cell conventions from the original definition and compares deletion with the specialized determinant. Run `python3 -I -S independent_checks.py`. The expected final line is `PASS`. [Checker](independent_checks.py) · [Replay](independent-replay.txt)
