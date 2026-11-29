# Digit deletions in a family of minimal additive bases

## In brief

An asymptotic additive basis of order \(h\) lets us write every sufficiently large integer as a sum of \(h\) members, allowing repetition. Erdős asked whether a basis that loses this property after every infinite deletion always has an infinite deletion that allows sums of \(h+1\) members. Here we study the family whose numbers have only zeros and ones in base \(h+1\). [Erdős Problem 881](https://www.erdosproblems.com/881)

In base four, delete every number that has a one at each of four selected positions. To write a target as a sum of four survivors, reserve one of the four positions for a zero in each summand. Every target digit is at most three, so it fits into the remaining summands at its position. With just three selected positions, targets ending in a sufficiently long string of threes force a deleted summand. Reserving whole residue classes of positions also gives an infinite deletion for every original order \(h\ge2\).

## What this settles

For each \(h\ge2\), the binary-digit basis in base \(h+1\) satisfies the infinite-deletion conclusion of Erdős 881, with the general question still open, and for each \(b\ge2\) deleting all numbers with ones at every selected digit position leaves an order-\(b\) asymptotic basis exactly when at least \(b\) positions are selected.

## Why it matters

Focused contribution

Beyond the known order-two theorem, this gives explicit higher-order deletions and a sharp digit threshold for a classical family.

## Prior work and verification

Erdős and Nathanson gave the base-three example, and Bell, Hare and Shallit gave the base-four example and a general algorithm for the order of an automatic additive basis. Bruce Lee proved the order-two deletion theorem for arbitrary bases. The two Lean declarations here cover the sharp digit test and the source question restricted to the stated family. The written survivor-density calculation is separate. [Erdős–Nathanson](https://combinatorica.hu/~p_erdos/1978-41.pdf) · [Bell–Hare–Shallit, Examples 6.1 and 6.4](https://arxiv.org/pdf/1710.08353) · [Lee's proof](https://github.com/BruceLoveLee000/erdos-lean-proofs/blob/80247e42e2e54148667da9bd5cfe6ff62e633569/ErdosProofs/Erdos881/PROOF.md)
