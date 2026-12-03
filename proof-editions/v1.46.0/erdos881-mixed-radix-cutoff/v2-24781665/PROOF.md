# The exact cutoff for finite maximal-digit deletions in mixed-radix bases

## Source and exact scope

Erdős Problem 881 asks whether a basis at order $h$ that loses that property after every infinite deletion admits an infinite deletion preserving coverage at order $h+1$. The checked result gives a cutoff for a prescribed class of deletions in mixed-radix products. It handles exact-length sums of nonnegative terms and sums of at most the given length of positive terms, always allowing repetitions. [Erdős Problem 881 (1998)](https://www.erdosproblems.com/881) · [Pinned source statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/881.lean).

Fix $h\ge2$ and let $b_i=hd_i+1$ with $d_i\ge1$ at every position $i\ge0$. Let $E_i\subseteq\{0,\ldots,d_i\}$ contain $0,d_i$ and have the property that every $t\in\{0,\ldots,b_i-1\}$ is a sum of exactly $h$ entries of $E_i$. Let $A$ be the set of nonnegative integers whose mixed-radix digit at each position $i$ is in $E_i$. For a finite set $I$ of tested positions, delete the set $B_I\subseteq A$ of integers with digit $d_i$ at every $i\in I$. Put $k=h+1$. For each $i$, define $q_i$ by first taking, for each target $0\le t<b_i$, the maximum number of entries different from $d_i$ in a $k$-tuple of entries of $E_i$ summing to $t$, and then taking the minimum over targets.

**Theorem.** The deleted set $B_I$ is unbounded, and the numbers $q_i$ exist at all positions. There is a threshold beyond which every integer is a sum of exactly $k$ terms of $A\setminus B_I$ if and only if $\sum_{i\in I}q_i\ge k$. The same inequality is equivalent to such a threshold with at most $k$ positive terms of $A\setminus B_I$.

## Proof

### Local tuples and sufficient capacity

The radix at each position is at least two, so place values $P_i=\prod_{j<i}b_j$ grow without bound. The coverage hypothesis for target one forces $1\in E_i$ at each position. To get arbitrarily large members of $B_I$, set the digits in an initial segment containing $I$ to their maxima, put one at an arbitrarily high position, and put zero in the remaining positions.

Appending zero to a local $h$-tuple gives a $k$-tuple for every possible target. Hence both extrema in the definition of $q_i$ range over finite nonempty sets. If $\sum_{i\in I}q_i\ge k$, assign the $k$ row labels to tested positions in groups with each group size at most $q_i$. For an arbitrary integer target, choose in each tested column a local tuple with at least $q_i$ entries different from $d_i$. By permuting its entries give such a digit to every row assigned to that column. In all other columns take any local representation of the target digit, using the zero tuple above the finite range of the target and the tested positions. Each row represents an integer of $A$ departing from the maximal digit at its assigned position. The column sums are the target digits, so the sum of the $k$ surviving rows equals the target by the place-value formula. This proves sufficient coverage at every nonnegative target.

### Failure below the cutoff

If $I$ is empty, the deletion removes all of $A$, so neither convention covers sufficiently large integers. Otherwise take a finite prefix containing $I$. At each tested position choose a target realizing the minimum $q_i$ with $t_i\ge d_i$. Such a choice is possible since if a minimizing target is below $d_i$, every tuple has all $k$ entries different from $d_i$, making the minimum equal to $k$. In that case every legal target attains the same minimum, including $d_i$. At untested positions in the prefix take $t_i=d_i$. Fix these digits and place a one arbitrarily high to obtain arbitrarily large targets.

Suppose one such target is a sum of $k$ surviving row integers. We prove that the sum of the raw digits in each column of the prefix equals the target digit. At the first position the raw sum is nonnegative, at most $(h+1)d_0$, and congruent to $t_0$ modulo $b_0$. Since $t_0\ge d_0$, adding even one radix gives $t_0+b_0\ge(h+1)d_0+1$, above the bound. Subtracting a radix would give a negative number. Thus the raw sum is exactly $t_0$ and there is no carry. Dividing the sum by the radix now gives an equality between the target quotient and the sum of the row quotients. Repeat this argument at the next position and induct through the prefix. This is also why the untested positions of the prefix were given high digits.

At each tested column, at most $q_i$ rows can differ from the maximal digit, by the choice of its target. If $\sum_{i\in I}q_i<k$, some row differs at no tested position and lies in the deleted set, a contradiction. This excludes eventual coverage with exactly $k$ terms.

For nonempty $I$, zero survives because each $d_i>0$. Deleting zero summands converts an exact representation to a positive representation of length at most $k$, and padding by zero gives the reverse implication. The empty test set was handled above, so the cutoff holds in both conventions.

## Lean statements

`Erdos881MixedRadix.LeastColumnBudget` specifies the local minima by upper bounds on all departing entries. `Erdos881MixedRadix.digit_rowSum_of_high_targets` proves the carry argument, and `PalomarErdos881MixedRadixCutoff.sharp_maximal_cylinder_cutoff` proves both cutoff equivalences and unboundedness. [Definitions](https://github.com/Toolbloxindex/solved-problems/blob/v1.46.0/results/erdos881-mixed-radix-cutoff/MixedRadixStatement.lean) · [Checked theorem](https://github.com/Toolbloxindex/solved-problems/blob/v1.46.0/results/erdos881-mixed-radix-cutoff/Solution.lean) · [Supporting checked modules](https://github.com/Toolbloxindex/solved-problems/tree/v1.46.0/results/erdos881-mixed-radix-cutoff/).
