# Infinite deletion and a sharp digit cutoff for binary-digit additive bases

## Source and exact scope

Erdős Problem 881 asks whether every asymptotic basis of order $h$ that loses its order after any infinite deletion admits an infinite deletion leaving a basis of order $h+1$. The Formal Conjectures formulation uses sums of exactly the stated number of terms. Repetitions are permitted. [Erdős Problem 881](https://www.erdosproblems.com/881) · [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/881.lean)

For a base $b\ge2$, let $A_b$ be the set of nonnegative integers with every base-$b$ digit in $\{0,1\}$. A basis property is asymptotic when it holds for all sufficiently large integers.

**Theorem.** For every $h\ge2$, $A_{h+1}$ is an asymptotic basis of order $h$. Deleting any one element destroys that order, and there is an infinite subset whose deletion leaves a basis of order $h+1$. The positive part satisfies the corresponding claims with at most the stated number of summands. The written digit argument also shows that $A_{h+1}$ has infinitely many adjacent pairs and no nonconstant three-term arithmetic progression.

For every $b\ge2$ and finite set $I$ of digit positions, the set $B_I\subseteq A_b$ of elements whose digits at all positions in $I$ are one is infinite. Its complement in $A_b$ is an asymptotic basis with exactly $b$ summands if and only if $|I|\ge b$. The same cutoff holds for at most $b$ summands. When $|I|\ge b$, every nonnegative integer equals a sum of exactly $b$ surviving terms. Omitting zeros gives the corresponding representation using positive terms.

## Proof

### Proof by assigning digits

With $h=b-1$ rows, distribute each digit $n_i\le h$ of a target $n$ to $n_i$ distinct rows. The row numbers lie in $A_b$ and sum to $n$ without carrying. Conversely any sum of at most $h$ elements of $A_b$ is carry-free. For any fixed $a>0$ in $A_b$, every sufficiently high $j$ gives a witness $ha+b^j$ to the necessity of $a$. Its digits on the support of $a$ are all $h$, forcing every one of the $h$ rows to contain that support; the sole additional digit is one, so $h-1$ rows equal $a$. The same argument applies to the positive part with at most $h$ summands, since the digit $h$ forces at least $h$ summands. For exact sums the element zero is also necessary, as $b^j$ requires $h-1$ zero rows. The absence of three-term progressions follows by looking digitwise at $u+w=2v$, since both sides have all digits at most two and $b\ge3$. In each position the equality forces the three binary digits to agree. For the fixed difference one, use $b^j,b^j+1$ for $j>0$.

Now let $b\ge2$ and use $b$ rows. If $|I|\ge b$, choose $b$ distinct positions in $I$ and reserve one per row as a zero in that row. At each column, at most one row is forbidden and there are at least $b-1$ available rows. Place the target digit among those rows. Every row has its reserved zero, so every summand survives. The deleted set is infinite because one may add $b^j$ to $\sum_{i\in I}b^i$ at arbitrarily high unused positions.

If $0<|I|<b$, consider arbitrarily large targets with their first $1+\max I$ digits all $b-1$. Pad an at-most-$b$ representation by zero rows. There can be no carry through these initial digits. The incoming carry starts at zero, and an outgoing carry from a target digit $b-1$ with incoming zero would require at least $2b-1>b$ unit digits. Every initial column therefore has exactly one zero among the $b$ rows. Across the $|I|$ chosen columns at most $|I|$ rows contain a zero, so some row has one at every chosen position. That row belongs to $B_I$. This rules out both the exact and at-most formulations. For $I=\varnothing$, the entire basis is deleted.

A separate derivation checks the carry bound simultaneously at every prefix. For a prefix length $p\ge1$, put $P=b^p$. The truncated sum of the $b$ rows lies in $[0,b(P-1)/(b-1)]$ and is congruent to $P-1$ modulo $P$. Since the upper bound is less than $2P-1$, the truncated sum equals $P-1$. Subtract the identity at $p-1$, where it also holds for the empty prefix. This gives exactly $b-1$ ones in digit $p-1$. Padding is legitimate because zero survives any nonempty test set. An empty test set has no positive targets even if zero-term sums are allowed.

For the infinite deletion, number the rows by $r\bmod b$ and reserve zero in row $r$ at **every** position $i\equiv r\pmod b$. The same per-column allocation works. Thus the surviving set is the union, over $r$, of the elements of $A_b$ that vanish on the whole residue class $r\bmod b$ of positions. In the written count below $b^{bM}$, the proportion of survivors in $A_b$ is exactly $1-(1-2^{-M})^b\le b\,2^{-M}$, by counting masks independently across the disjoint position classes. For an arbitrary block length $L$, every class has at least $\lfloor L/b\rfloor$ positions below $L$, giving the analogous upper bound. The complement is infinite. For $b\ge3$, deleting even one element already destroys order $h=b-1$ by minimality.

## Lean statements

- `PalomarErdos881.sharp_cylinder_cutoff` checks the cutoff for exact and at-most sums.
- `PalomarErdos881.binary_family_source_case` checks original-order minimality under infinite deletion and the existence of the cyclic deletion for exact sums.

[Checked declarations](https://github.com/Toolbloxindex/solved-problems/blob/v1.42.0/results/erdos881-digit-deletions/Solution.lean) · [Digit arguments](https://github.com/Toolbloxindex/solved-problems/blob/v1.42.0/results/erdos881-digit-deletions/DigitalRows.lean) · [Verification manifest](https://github.com/Toolbloxindex/solved-problems/blob/v1.42.0/results/erdos881-digit-deletions/LeanVerification.json)
