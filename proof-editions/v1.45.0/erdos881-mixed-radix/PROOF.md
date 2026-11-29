# Infinite deletion in carry-free mixed-radix bases

Let $`h\ge2`$. For each $`i\ge0`$ take an integer $`d_i\ge1`$, set $`b_i=hd_i+1`$, and let $`D_i\subseteq\{0,\ldots,d_i\}`$ have $`hD_i=\{0,\ldots,hd_i\}`$. Here $`kD`$ denotes the sums of exactly $`k`$ elements of $`D`$, with repetition, and $`0D=\{0\}`$. Coverage at $`0,1,hd_i`$ implies that $`0,1,d_i`$ are in $`D_i`$. Define place values $`P_0=1`$ and $`P_{i+1}=b_iP_i`$. Let $`A`$ consist of the nonnegative integers whose mixed-radix digit at each position $`i`$ belongs to $`D_i`$. Every integer has a unique expansion with digits $`0,\ldots,b_i-1`$ and finite support, by successive division and remainder.

For $`a\in D_i`$ and $`0\le t<b_i`$, let $`c_i(a,t)`$ be the largest number of entries different from $`a`$ in an $`h`$-tuple from $`D_i`$ summing to $`t`$. Define

```math
m_i(a)=\min_{0\le t<b_i}c_i(a,t),\qquad w_i=\max_{a\in D_i}m_i(a).
```

**Theorem.** Some infinite $`E\subseteq A`$ leaves every nonnegative integer expressible by exactly $`h+1`$ terms of $`A\setminus E`$. Moreover, $`A`$ is an asymptotic basis of order $`h`$, and every infinite deletion destroys eventual exact $`h`$-term coverage if and only if $`\sum_{i<L}w_i<h`$ for every $`L\ge0`$. Both assertions have at-most analogues for $`A`$ and for $`A\setminus\{0\}`$. [Erdős Problem 881](https://www.erdosproblems.com/881) · [Catalogue definition](https://www.erdosproblems.com/definitions) · [Exact formulation](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/881.lean)

At order $`h`$, choose an $`h`$-tuple for every target digit and read each row as a summand. The support is finite because a zero target digit forces all entries zero. This covers every integer. Conversely, every representation by $`h`$ elements of $`A`$ is carry-free, since the raw sum in column $`i`$ is at most $`hd_i<b_i`$. A sum using at most $`h-1`$ terms cannot attain units digit $`hd_0`$, so arbitrarily large targets require $`h`$ terms.

## Deletion with one extra summand

Delete the cylinder $`E`$ of elements of $`A`$ with digit $`d_i`$ in each of the first $`h+1`$ columns. It omits zero and is infinite, since one can fill its tested digits and put a one at any higher position, leaving all other digits zero. For a target integer $`n`$, fill an array with $`h+1`$ rows. In column $`i`$, for each $`0\le i\le h`$, put zero in row $`i`$ and fill the other $`h`$ rows with a tuple summing to the target digit. For the untested columns use any $`h`$-tuple with a zero appended. The rows give a sum equal to $`n`$, by summing their place value expansions. Each row differs from the cylinder in its assigned column because $`d_i>0`$.

## Canonical weights and the original order

All the local extrema are attained. Equivalently, $`h-c_i(a,t)`$ is the least $`r`$ with $`t-ra\in(h-r)(D_i\setminus\{a\})`$. This expression counts repeated occurrences. The least budget valid as an upper bound on departures at some target is $`m_i(a)`$. Indeed, the least valid upper bound at a fixed target is $`c_i(a,t)`$, and taking the least across targets gives $`m_i(a)`$. At every target there is therefore a tuple with at least $`m_i(a)`$ departures. The outer maximum is unique as a value even if several digits attain it.

Suppose all the prefix sums are below $`h`$. Given an infinite deletion $`B\subseteq A`$ and a tail cutoff $`N`$, select a positive $`a\in B`$ with $`a\ge N`$, and write its digits as $`a_i`$. At each nonzero digit choose a target $`t_i`$ attaining $`m_i(a_i)`$. At each zero digit choose $`t_i=0`$, which attains $`m_i(0)=0`$. Since $`m_i(a_i)\le w_i<h`$, each tuple for a nonzero column's target contains $`a_i`$. Its nonnegative entries give $`t_i\ge a_i`$. The finite target $`n=\sum_i t_iP_i`$ thus satisfies $`n\ge a\ge N`$. In any $`h`$-term representation of $`n`$, the total number of departures from the digits of $`a`$, summed over all rows and columns, is at most $`\sum_i m_i(a_i)<h`$. A row with no departure equals $`a`$, so $`n`$ is absent from $`h(A\setminus B)`$. The argument uses the strict bound $`h-1<h`$ even at the last possible weight.

Suppose instead that a finite prefix has sum at least $`h`$. For each positive-weight column of that prefix, choose a digit attaining $`w_i`$. Such digits are positive because $`m_i(0)=0`$. The cylinder defined by those digits is infinite by the same high-digit extension and omits zero. For a target $`n`$, each tested column has a tuple with at least $`w_i`$ departures. Partition the $`h`$ row labels into groups assigned to tested columns, with group sizes at most their respective $`w_i`$, using their total capacity at least $`h`$. Permute each column's tuple so all rows in its group depart. Fill other columns by local coverage. Each row avoids the cylinder in its own column, so every target is an exact $`h`$-term sum of survivors. This proves both directions of the criterion.

## At-most sums

The constructed cylinders omit zero. Discard zero entries from their exact representations to get at-most coverage with positive summands. On the other side of the threshold, test the positive members of any infinite deletion. If a mandatory target had an at-most $`h`$-term representation by survivors, one could pad the list with zero using the original product $`A`$. The resulting exact representation still avoids the selected positive $`a`$, a contradiction. This argument covers deletions that contain zero and the positive-part convention.

## Scope and prior results

The Lean product theorems formalize the two exact-sum claims. The proof of the catalogue's at-most formulation is given above. The general higher-order question remains open. The earlier binary-digit construction is the specialization $`D_i=\{0,1\}`$ in every column, and all its weights are zero. The full order-two deletion theorem is due to Lee. The related results of Nathanson, Tang and Chen–Yan use unions of digit-support classes. [Binary-digit deletion](https://github.com/Toolbloxindex/solved-problems/tree/v1.42.0/results/erdos881-digit-deletions) · [Lee](https://github.com/BruceLoveLee000/erdos-lean-proofs/tree/80247e42e2e54148667da9bd5cfe6ff62e633569/ErdosProofs/Erdos881) · [Nathanson](https://arxiv.org/abs/2006.14562) · [Tang](https://arxiv.org/abs/2610.23152) · [Chen–Yan](https://arxiv.org/abs/2610.15416)
