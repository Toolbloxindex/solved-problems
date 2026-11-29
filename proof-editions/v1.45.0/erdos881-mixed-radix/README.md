# Infinite deletion in carry-free mixed-radix bases

## In brief

An additive basis of order $`h`$ writes every sufficiently large integer as a sum of at most $`h`$ of its elements. Erdős Problem 881 asks whether an infinite deletion can preserve coverage when one extra summand is allowed, even if every infinite deletion destroys the original coverage. [Erdős Problem 881](https://www.erdosproblems.com/881)

Consider the numbers with only 0 and 1 as base-four digits. They form a basis of order three. To represent a target in four rows, reserve a different one of the first four columns for each row and place a zero there. The other three rows can supply the target digit in that column. This lets us delete every number whose first four digits are all 1. The same argument works when the allowed digits and the radix vary from column to column, provided each column covers all its target digits with $`h`$ terms and adding $`h`$ rows cannot carry.

A weight for each column also decides whether infinite deletion is possible at the original order. A total weight below $`h`$ gives arbitrarily large missed targets after every infinite deletion. Once a finite prefix reaches $`h`$, the column choices give an infinite deletion that preserves the original order. The unrestricted higher-order question remains open.

## What this settles

For every order $`h\ge2`$, Erdős Problem 881 has an infinite deletion preserving order $`h+1`$ for independent digit alphabets in radices $`hd_i+1`$ with $`h`$-fold digit sums covering $`0`$ through $`hd_i`$, and the original-order premise holds there exactly when all finite prefix weight sums are below $`h`$, with arbitrary higher-order bases still open.

## Why it matters

Substantial advance

The result extends the binary-digit deletion theorem to arbitrary carry-free digit alphabets and gives a column-by-column test for when infinite deletion destroys the original coverage.

## Hypotheses and verification

At position $`i`$, the integer $`d_i`$ is positive and the allowed digits form a subset of $`\{0,\ldots,d_i\}`$ that covers all of $`\{0,\ldots,hd_i\}`$ by exactly $`h`$ terms, with repetitions permitted. The two Lean declarations verify the exact-sum statements for the nonnegative digit product. The written proof also treats at-most sums, including the positive part of the product. [Proof](PROOF.md) · [Independent review](REVIEW.md) · [Verification manifest](https://github.com/Toolbloxindex/solved-problems/blob/v1.45.0/results/erdos881-mixed-radix/LeanVerification.json)

Bell–Hare–Shallit establish binary-digit coverage in bases three and four. Bruce Lee proves the deletion conclusion for arbitrary order-two bases. The prior binary-digit deletion theorem gives the cylinder cutoff for that specialization. The mixed-radix theorem permits arbitrary eligible alphabets at each position and decides the original-order premise for every product in this class. [Bell–Hare–Shallit](https://arxiv.org/abs/1710.08353) · [Lee](https://github.com/BruceLoveLee000/erdos-lean-proofs/tree/80247e42e2e54148667da9bd5cfe6ff62e633569/ErdosProofs/Erdos881) · [Prior binary-digit deletion](https://github.com/Toolbloxindex/solved-problems/tree/v1.42.0/results/erdos881-digit-deletions)
