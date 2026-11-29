# Sharp cutoff for maximal-digit cylinder deletion

Fix $`h\ge2`$. At each position $`i`$, let $`d_i\ge1`$, let $`b_i=hd_i+1`$, and let $`D_i\subseteq[0,d_i]`$ contain $`0,d_i`$. Assume every $`0\le t\le hd_i`$ is an exact sum of $`h`$ digits in $`D_i`$, with repetition. Let $`A`$ consist of the nonnegative integers whose mixed-radix digits belong to these alphabets. For any finite set $`I`$, delete $`C_I=\{a\in A:a_i=d_i \text{ for every }i\in I\}`$. For each column put

```math
q_i=\min_{0\le t\le hd_i}\max_{\substack{x_1,\dots,x_{h+1}\in D_i\\ \sum_r x_r=t}}\#\{r:x_r\ne d_i\}.
```

Then $`C_I`$ is infinite, and the survivors cover all sufficiently large integers with exactly $`h+1`$ terms if and only if $`\sum_{i\in I}q_i\ge h+1`$. The same cutoff holds with at most $`h+1`$ positive terms.

## Proof

Adding zero gives a local $`(h+1)`$-tuple for each digit target, so the maxima exist. Coverage at target 1 gives $`1\in D_i`$. The number whose digits are $`d_i`$ on $`I`$ and zero elsewhere belongs to the cylinder, as do all the numbers obtained by adding a one in a higher column. This proves unboundedness.

Put $`k=h+1`$. If the tested capacities total at least $`k`$, take any integer target. At each tested position choose a local $`k`$-tuple realizing its digit and with at least $`q_i`$ departures from $`d_i`$. Allocate the $`k`$ row labels among the tested positions in groups of size at most $`q_i`$. Permute each local tuple to give its allocated row labels departing digits. At untested positions choose any local $`k`$-tuple, taking all zero beyond the target's expansion. This produces $`k`$ surviving integers with the prescribed sum.

Suppose the tested capacities total less than $`k`$ and $`I`$ is nonempty. Take a prefix containing $`I`$. In each tested position choose a minimizing digit target at least $`d_i`$. This is possible because a target below $`d_i`$ has every entry departing, so if it minimizes, the minimum is $`k`$ and every legal target minimizes. At untested positions in the prefix choose target $`d_i`$. Choose integers with this fixed prefix and a one arbitrarily high beyond it.

For each length $`s`$ within the prefix, put $`P_s=\prod_{i<s}b_i`$. The target's prefix value is at least $`(P_s-1)/h`$, by the telescoping identity $`\sum_{i<s}h d_iP_i=P_s-1`$. The sum of the corresponding prefixes of $`k`$ proposed rows is at most $`k(P_s-1)/h`$. The prefix sum and target prefix are congruent modulo $`P_s`$. The former exceeds the latter by at most $`P_s-1`$, while the latter exceeds the former by at most $`P_s-1`$ because it is a residue and the prefix sum is nonnegative. Hence the values agree. Subtracting successive prefix equalities shows that the raw column sums equal the chosen target digits in every tested column. The number of row labels departing in some tested column is at most $`\sum_{i\in I}q_i<k`$. A remaining row belongs to the deleted cylinder, so each of the arbitrarily large targets misses coverage by survivors.

For nonempty $`I`$, zero survives. Drop zero terms or pad with zeros to pass between the exact and at-most positive conventions. For empty $`I`$, the cylinder is $`A`$, there are no survivors, and the empty sum covers only zero. The inequality then also fails.

## Relation to the source

Erdős Problem 881 concerns the existence of some infinite deletion after assuming every infinite deletion destroys original-order coverage. This theorem decides a prescribed class of deletions in the digit products above. The binary cutoff is recovered with $`q_i=1`$, since a binary column with target $`h`$ has exactly one departing row, and every lower target has more. The general higher-order existence question remains open. [Erdős Problem 881](https://www.erdosproblems.com/881) · [Pinned source](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/881.lean) · [Prior binary cutoff](https://github.com/Toolbloxindex/solved-problems/tree/v1.42.0/results/erdos881-digit-deletions)
