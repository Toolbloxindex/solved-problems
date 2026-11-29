# Independent review of the maximal-digit cylinder cutoff

Independent Codex research lane, 29 November 2026. Reviewed the declaration and proof at research commit `3ea3edd8fc91b9df45b98337a3de3f583f76e82e`.

## Exact claim

Fix $`h\ge2`$. At each position $`i`$, let $`d_i\ge1`$, let $`b_i=hd_i+1`$, and let $`D_i\subseteq[0,d_i]`$ contain $`0,d_i`$. Assume every $`0\le t\le hd_i`$ is an exact sum of $`h`$ digits in $`D_i`$, with repetition. Let $`A`$ consist of the nonnegative integers whose mixed-radix digits belong to these alphabets. For any finite set $`I`$, delete $`C_I=\{a\in A:a_i=d_i \text{ for every }i\in I\}`$. For each column put

```math
q_i=\min_{0\le t\le hd_i}\max_{\substack{x_1,\dots,x_{h+1}\in D_i\\ \sum_r x_r=t}}\#\{r:x_r\ne d_i\}.
```

Then $`C_I`$ is infinite, and the survivors cover all sufficiently large integers with exactly $`h+1`$ terms if and only if $`\sum_{i\in I}q_i\ge h+1`$. The same cutoff holds with at most $`h+1`$ positive terms.

Lean uses a duplicate-free list for $I$, row indices for repeated digits, and the literal complement within the product via `positionSurvivor_iff_difference`. In `LeastColumnBudget` one target has every capacity at most $`q_i`$, and every smaller budget fails at every target. Extending local coverage by zero ensures the finite maximum is attained. Together these conditions mean exactly the minimum of those maxima. This also makes $`q_i`$ unique and independent of $I$.

## Closest prior work

The 1998 Erdős problem asks for some infinite deletion leaving eventual coverage with one extra summand, assuming that every infinite deletion destroys original-order coverage. The exact-sum formal source uses cofinite iterated sumsets. The pinned declaration concerns a prescribed deletion inside the product class and needs no infinite-deletion minimality premise. [1998 source](https://doi.org/10.1515/9783110809794.169) · [Pinned problem](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/881.lean)

The v1.42.0 digit result gives the unit-capacity cutoff for binary alphabets. The v1.45.0 product argument treats existence and original-order minimality, with this arbitrary-position theorem outside the prior Lean declaration. The private written cutoff appeared before this standalone formalization. Lee covers existence for arbitrary order-two bases. Bell–Hare–Shallit give a decision algorithm for automatic bases and binary-digit examples. Nathanson gives pointwise minimality results for mixed-radix support classes. None of these results decides a prescribed maximal-digit cylinder for arbitrary eligible alphabets. [Binary cutoff](https://github.com/Toolbloxindex/solved-problems/tree/v1.42.0/results/erdos881-digit-deletions) · [Product theorem](https://github.com/Toolbloxindex/solved-problems/tree/v1.45.0/results/erdos881-mixed-radix) · [Lee](https://github.com/BruceLoveLee000/erdos-lean-proofs/tree/80247e42e2e54148667da9bd5cfe6ff62e633569/ErdosProofs/Erdos881) · [Bell–Hare–Shallit](https://arxiv.org/abs/1710.08353) · [Nathanson](https://arxiv.org/abs/2006.14562)

The dated companion audit also checked Benson's independent blocker manuscript and nondefault Lee, Davis and Left to Solve branches. The live catalogue fetch returned 403 in this round. The exact-sum source and Left to Solve reduction were accessible. No matching earlier result was identified in the scoped search. [Benson manuscript](https://github.com/Svyable/desk/blob/a6aae43423d57ac0137abfe6b76459226d889b19/papers/wandering-blockers.md) · [Nondefault reduction](https://github.com/lefttosolve2/open-math-agents/pull/29485)

## Weakest step

The necessity direction has to rule out genuine integer sums with a carry entering a tested column from an untested column. A target (t<d_i) can only have departures, so any minimizing target below (d_i) gives capacity $h+1$ and can be replaced by the legal target (d_i). The pinned proof chooses high minimizers at every position of a prefix containing the tests, including untested positions. Its quotient induction therefore starts at carry zero and stays there. Padding the missing target with a one beyond the prefix gives arbitrarily large misses.

## Independent check

Let $`P_s=\prod_{i<s}b_i`$. For a target with digits at least $`d_i`$ throughout the prefix, its residue modulo $`P_s`$ is at least $`(P_s-1)/h`$. This follows by telescoping $`\sum_{i<s}h d_iP_i=P_s-1`$. The sum of the corresponding prefixes of $`h+1`$ proposed rows is at most $`(h+1)(P_s-1)/h`$. These two values are congruent, and their difference has absolute value at most $`P_s-1`$. They coincide. Subtract the equalities for successive prefixes to recover the actual raw digit sums. The union of all departing row sets then contains at most $`\sum_{i\in I}q_i`$ rows, leaving a deleted row whenever that sum is below $`h+1`$.

At equality allocate the row labels in disjoint groups of size at most $`q_i`$ and permute each selected digit tuple independently. Off the finite support of the target and the tested positions take all-zero tuples. This constructs a sum for every nonnegative target. For nonempty $I$, zero survives, so padding and dropping zero terms interconvert the conventions. With $I=\varnothing$, the cylinder is $A$, all survivors are gone, and the empty sum cannot cover a positive target. In both cases the cylinder is unbounded by appending a high one, which belongs to every alphabet by local coverage of 1.

An independent exact enumeration uses $`h=2`$, radices $`(3,5,3,3)`$, and alphabets $`(\{0,1\},\{0,1,2\},\{0,1\},\{0,1\})`$. The capacities are $`1,2,1,1`$. With only position 1 tested, filling the untested units with zero allows $`12=4+4+4`$ through a carry. Filling them with one misses $`13`$ and the high extensions $`28,58`$. Testing positions 1 and 3 reaches equality and covers every integer from 0 to 134 in the finite control.

## Verdict

Passed for the stated product class and every finite set of maximal-digit tests, including equality and the empty set. The source problem for arbitrary higher-order bases remains open. The short cutoff proof is mathematical, the finite controls are independent computations, and the standalone Lean build checks the stated declaration.
