# Fixed-gap progression centers permit infinite deletion with one extra summand

## Source and exact scope

Erdős Problem 881 asks whether a basis at order $h$ for which every infinite deletion destroys that order admits an infinite deletion preserving coverage at order $h+1$. The checked result supplies a sufficient condition for the conclusion, using exact-length sums in the nonnegative integers. Repeated summands are allowed. A set is an asymptotic basis of order $h$ if every sufficiently large integer has such a sum with exactly $h$ terms. [Erdős Problem 881 (1998)](https://www.erdosproblems.com/881) · [Original chapter](https://doi.org/10.1515/9783110809794.169).

**Theorem.** Let $h$ be a natural number and $A\subseteq\mathbb N_0$ a set for which every sufficiently large integer is a sum of exactly $h$ elements of $A$. If some positive integer $d$ has an unbounded set
$$
C=\{x\ge d:x-d,\ x,\ x+d\in A\},
$$
then there is an unbounded set $B\subseteq A$ such that every sufficiently large integer is a sum of exactly $h+1$ elements of $A\setminus B$.

## Proof

Choose $a\in C$ and let $K=a+d+1$. Partition the centers according to the parity of $\lfloor x/d\rfloor$. At least one of the two classes is unbounded, since the union of two bounded sets is bounded. Let $B$ be the centers of that class which are at least $K$. It is still unbounded and lies in $A$. Both $a$ and $a+d$ lie in $A\setminus B$ by the cutoff.

For every $x\in B$, the neighbors $x-d$ and $x+d$ are in $A$. The floor quotient increases by one under addition of $d$, so $x+d$ has the opposite parity. Applying the same identity starting at $x-d\ge0$ shows that $x-d$ also has the opposite parity. Both neighbors therefore survive deletion.

Let $N$ be a threshold for order-$h$ representation in $A$. For $n\ge N+a+d$ start with an exact $h$-term representation of $n-(a+d)$. Repair the list of summands from its end. At each stage the repaired sublist has increased its sum by either zero or $d$, and all its terms survive. A summand outside $B$ is kept. If a summand lies in $B$ and the shift so far is zero, replace it by its upper neighbor. If it lies in $B$ and the shift is $d$, replace it by its lower neighbor. Since the lower neighbor is nonnegative, the new total shift in this latter case is zero. The procedure starts with the empty list and keeps its length as each summand is repaired.

After processing all $h$ terms, append $a+d$ if the total shift is zero and $a$ if it is $d$. The final sum is $n$, uses exactly $h+1$ terms, and lies in $A\setminus B$. This proves the claimed coverage.

## Lean statements

`ProgressionDeletion.deletion_of_centers` states the sufficient condition above. `ProgressionDeletion.basis_after_balanced_deletion` proves the representation repair given two surviving anchor terms and the surviving-neighbor property. The same file states and proves both declarations. [Checked Lean file](https://github.com/Toolbloxindex/solved-problems/blob/v1.43.0/results/erdos881-balanced-deletion/ProgressionDeletion.lean).
