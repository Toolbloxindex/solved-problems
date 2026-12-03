# The square roots of 1 through 4 modulo 101 are 1, 2, 99, and 100

## Source and exact scope

The source problem concerns the distribution of modular square roots in intervals that are short relative to the modulus. [Distribution of square roots (mod m) on small intervals (with respect to m)](https://mathoverflow.net/questions/446424)

The Lean statement, whose formalization was submitted by @Genbox, covers the single case $m=101$ and $A=4$. It computes the integer representatives of the roots whose squares have residues in the inclusive interval from $1$ to $A$. Here $x^2\bmod m$ denotes the least nonnegative remainder. The corresponding normalized positions in $[0,1)$ are obtained by dividing the representatives by $101$. The theorem gives one finite instance of the distribution problem.

**Theorem.** For every natural number $x$ with $1\le x\le 100$, the remainder $x^2\bmod 101$ belongs to $\{1,2,3,4\}$ if and only if $x\in\{1,2,99,100\}$.

## Proof

Lean machine-checked the finite set equality with `decide`. The domain is the 100 natural numbers from $1$ through $100$, and the test keeps $x$ exactly when the remainder of $x^2$ upon division by $101$ lies between $1$ and $4$, inclusive. The resulting finite set equals $\{1,2,99,100\}$.

To verify the computation by hand, pair each $n$ from $1$ through $50$ with $101-n$. These partners range from $100$ down to $51$, so every element of the domain occurs in exactly one pair. Since
$$
(101-n)^2-n^2=101(101-2n),
$$
the two members of each pair have the same square remainder.

Write $r_n=n^2\bmod 101$. Starting at $r_1=1$, the entries below follow from
$$
r_{n+1}=(r_n+2n+1)\bmod 101,
$$
because $(n+1)^2-n^2=2n+1$. For $1\le n<50$, the sum $r_n+2n+1$ is at most $199$, so each step subtracts $101$ once if the sum reaches $101$ and otherwise leaves it as it is.

| $n$ | Square remainders in increasing order of $n$ |
| --- | --- |
| 1–10 | 1, 4, 9, 16, 25, 36, 49, 64, 81, 100 |
| 11–20 | 20, 43, 68, 95, 23, 54, 87, 21, 58, 97 |
| 21–30 | 37, 80, 24, 71, 19, 70, 22, 77, 33, 92 |
| 31–40 | 52, 14, 79, 45, 13, 84, 56, 30, 6, 85 |
| 41–50 | 65, 47, 31, 17, 5, 96, 88, 82, 78, 76 |

The only remainders in the required interval are $1$ at $n=1$ and $4$ at $n=2$. Their partners are $100$ and $99$, respectively, with the same remainders. This gives both directions of the equivalence.

## Lean statements

- `OMA.S_mo_446424.main` states the equality of the filtered natural-number interval from $1$ through $100$ with the finite set $\{1,2,99,100\}$. [Lean statement](statement.lean)
- `OMA.solution` proves that same finite-set equality by evaluating its decidable test. [Lean proof](proof.lean)
