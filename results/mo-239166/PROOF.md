# A finite divisor-sum identity for the degree-six Lambert series coefficient

## Source and exact scope

The MathOverflow problem asks for a proof of a proposed limit formula and asks whether its left-hand side can be analytically continued. Its heuristic reasoning identifies $c_r=\sum_{d\mid r}a_d$ by comparing coefficients in $\sum_{k\ge 1}K(x^k)$, where $K(x)=\sum_{d\ge 1}a_dx^d$. The catalogue credits drewdles for the source problem. [MathOverflow problem](https://mathoverflow.net/questions/239166)

The statement submitted by @Genbox is from the upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`. This supporting result is confined to the coefficient comparison at degree six. For any integer weights assigned to the nonnegative integers, take all ordered pairs of indices from zero through six whose product is six. Adding the weight of the first index of each pair gives the sum of the weights at the positive divisors of six. In the formal series the term for $(d,k)$ is $a_dx^{dk}$. Every positive factor of six is at most six, so the pairs in the finite sum account for all terms of degree six.

**Theorem.** Let $\mathbb N=\{0,1,2,\ldots\}$. For every function $a\colon\mathbb N\to\mathbb Z$, define $w_a(d,k)$ for $d,k\in\mathbb N$ by

$$
w_a(d,k)=
\begin{cases}
a(d) & \text{if } dk=6,\\
0 & \text{otherwise}.
\end{cases}
$$

Then

$$
\sum_{d=0}^{6}\sum_{k=0}^{6}w_a(d,k)
=
\sum_{\substack{d\ge 1\\d\mid 6}} a(d).
$$

## Proof

Let $a\colon\mathbb N\to\mathbb Z$ be arbitrary. The finite product sum identity rewrites the double sum as a single sum over $\{0,\ldots,6\}\times\{0,\ldots,6\}$. The summand vanishes whenever $dk\ne 6$, so filtering the product set by $dk=6$ leaves the sum of $a(d)$ over the retained pairs.

For a positive natural number $n$, Mathlib's divisor antidiagonal of $n$ consists of pairs $(d,k)$ of natural numbers with $dk=n$. Every pair in $\{0,\ldots,n\}^2$ satisfying $dk=n$ therefore belongs to the divisor antidiagonal. Conversely, for a pair in the divisor antidiagonal, $k$ witnesses $d\mid n$, and commutativity of multiplication gives $d$ as a witness to $k\mid n$. Each divisor of a positive natural number is at most that number, so $d\le n$ and $k\le n$. Thus filtering $\{0,\ldots,n\}^2$ by $dk=n$ gives exactly the divisor antidiagonal. The application at $n=6$ uses a decision procedure for the single proposition $0<6$ in $\mathbb N$, which evaluates to true.

Mathlib's summation identity rewrites a sum of $F(d,k)$ over the divisor antidiagonal of $n$ as a sum of $F(d,n/d)$ over the positive divisors $d$ of $n$. Indeed, each pair has a positive first coordinate dividing $n$, and for each such divisor the second coordinate is uniquely $n/d$. Applying the identity to $F(d,k)=a(d)$ at $n=6$ yields the stated divisor sum.

## Lean statements

- `OMA.S_mo_239166.main` states the finite degree-six identity for every natural-number-indexed sequence of integers. [Lean statement](statement.lean)
- `mo239166_filter` is the private lemma equating the divisor antidiagonal of a positive $n$ with the pairs in $\{0,\ldots,n\}^2$ whose product is $n$. [Lean proof](proof.lean)
- `OMA.solution` proves the type of `OMA.S_mo_239166.main` using the finite product sum identity, the filter lemma at six, and Mathlib's divisor-antidiagonal summation identity. [Lean proof](proof.lean)
