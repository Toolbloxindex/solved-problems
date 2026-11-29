# The sharp mixed-radix cylinder cutoff

## In brief

Erdős Problem 881 asks whether an asymptotic basis can lose infinitely many elements and still cover all sufficiently large integers with one extra summand. This project considers bases whose digits can be chosen independently and whose alphabets already cover every local digit with the original number of summands. [Erdős Problem 881](https://www.erdosproblems.com/881)

Choose a finite collection of positions and delete every number with the maximal allowable digit at all those positions. Each tested position has a capacity that counts how many rows can be made to differ from that digit even for the hardest target digit. For example, take order three, two initial binary columns in radix four, and a third column with digits $`0,1,3,4`$ in radix thirteen. Testing the third column alone gives capacity three and misses 389. Testing the first and third columns together gives capacity four, enough to represent every target in four rows.

The proof gives an exact threshold for these prescribed deletions. The general higher-order problem about arbitrary bases remains open.

## What this settles

For every carry-free mixed-radix product with complete local $`h`$-fold coverage and every finite set of tested positions, the maximal-digit cylinder is infinite and its removal leaves an order-$`h+1`$ asymptotic basis exactly when the tested capacities sum to at least $`h+1`$, both for exact nonnegative sums and at-most positive sums, while arbitrary higher-order bases remain open.

## Why it matters

Substantial advance

The result extends the binary-digit position count to a sharp weighted criterion for arbitrary eligible digit alphabets.

## Source and checks

At each position the radix is $`hd_i+1`$ and the allowed digits lie in $`[0,d_i]`$ and include $`0,d_i`$, with $`d_i\ge1`$ and $`h\ge2`$. Every target in $`[0,hd_i]`$ has an exact $`h`$-digit representation. The original-order theorem for such products proves existence of a deletion and characterizes infinite-deletion minimality. The present declaration compares arbitrary finite sets of maximal-digit tests. The earlier binary-digit cutoff is its all-unit-weight case. [Pinned exact source](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/881.lean) · [Earlier binary cutoff](https://github.com/Toolbloxindex/solved-problems/tree/v1.42.0/results/erdos881-digit-deletions)

The Challenge and Solution use the same shared definitions. The pinned Lake project uses the standard library. A finite set of positions is a duplicate-free list, and the capacity counts repeated summands as distinct occurrences.
