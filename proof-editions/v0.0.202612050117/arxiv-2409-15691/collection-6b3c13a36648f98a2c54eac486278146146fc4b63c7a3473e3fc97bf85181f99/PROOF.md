# Counterexample to the two-variable generalized Newton identity over $\mathbb{Q}$ for the partition $(1)$ at $(1,1)$ with distinct exponent rearrangements

## Source and exact scope

The source problem asks for a Fourier–Mukai duality in relative Dolbeault geometric Langlands. The catalogue credits the problem to Thomas Hameister, Zhilin Luo, and Benedict Morrissey. The upstream Lean statement identifies the generalized Newton identity as a lemma in the same preprint. The counterexample is a supporting result about the identity as formalized and leaves the duality conjecture unresolved. [Relative Dolbeault Geometric Langlands via the Regular Quotient](https://arxiv.org/abs/2409.15691)

Statement credited to @yhay81, upstream commit `ae27933512517071023c18255fd9dbc80e5a1c98`.

For a nonnegative integer $N$, a partition of length at most $N$ is represented by a weakly decreasing list $\mu$ of $N$ nonnegative exponents, padded with zeros. Write $(k,\mu)$ for the list obtained by prepending $k$. For an exponent list $e$ of length $N+1$ and a rational tuple $\alpha$ of the same length, let $m_e(\alpha)$ be the sum of $\prod_{i=0}^N \alpha_i^{d_i}$ over the distinct rearrangements $d$ of $e$. Let $a_j(\alpha)$ denote the $j$th elementary symmetric polynomial evaluated at $\alpha$, with $a_0(\alpha)=1$.

The proposed identity says that the signed sum vanishes for every such partition and rational tuple, in any positive number of variables. Counting each exponent rearrangement once, the sum is already nonzero for the single-part partition $(1)$ when both rational inputs are $1$.

**Counterexample.** The proposed identity asserts that for every $N\in\mathbb{Z}_{\ge 0}$, every weakly decreasing list $\mu\in\mathbb{Z}_{\ge 0}^{N}$, and every $\alpha\in\mathbb{Q}^{N+1}$,

$$
\sum_{k=0}^{N+1}(-1)^{N+1-k}\,a_{N+1-k}(\alpha)\,m_{(k,\mu)}(\alpha)=0.
$$

For $N=1$, $\mu=(1)$, and $\alpha=(1,1)$, the left-hand side equals $2$.

## Proof

Suppose the universal identity holds. The list $\mu=(1)$ has length $N=1$ and is weakly decreasing by reflexivity. The rational tuple $\alpha=(1,1)$ has length $N+1=2$. The assumed identity therefore applies with summation indices $k=0,1,2$.

The identity permutation and the transposition of the two indices send index $0$ to different indices. They exhaust the permutations because there are $2!=2$ of them. Applying these permutations to the exponent list $(k,1)$ gives $(k,1)$ and $(1,k)$. When $k=1$, both exponents are $1$, so the two lists coincide. When $k\ne 1$, their entries at index $0$ differ. Every monomial evaluates to $1$ at $(1,1)$, so $m_{(k,1)}(1,1)$ is $1$ for $k=1$ and $2$ for every other nonnegative $k$.

The polynomial $a_j$ sums one product of variables for each $j$-element subset of the two indices. Every product at $(1,1)$ equals $1$, including the empty product for $j=0$. Thus $a_j(1,1)=\binom{2}{j}$ for every nonnegative $j$, with value $0$ for $j>2$ because there are no such subsets.

For $k=0,1,2$, the corresponding elementary degrees $2-k$ are $2,1,0$. The signed terms give

$$
\sum_{k=0}^2(-1)^{2-k}\,a_{2-k}(1,1)\,m_{(k,1)}(1,1)
= 1\cdot 1\cdot 2 - 1\cdot 2\cdot 1 + 1\cdot 1\cdot 2
= 2.
$$

Lean checks the constant exponent list for $k=1$ at both indices, $0$ and $1$. For the final contradiction, it expands the sum over exactly $k=0,1,2$, substitutes the monomial counts and binomial coefficients, and normalizes the rational arithmetic. The sum is $2$, contradicting the assumed equality to $0$.

## Lean statements

- `OMA.S_arxiv_2409_15691.m` defines evaluation of the monomial symmetric function by summing one monomial per distinct rearrangement of the exponent list.
- `OMA.S_arxiv_2409_15691.main` states the proposed universal identity. Its type is the proposition refuted by the proof.
- `arxiv240915691_permutations` identifies the permutations of two indices as the identity and the transposition.
- `arxiv240915691_m_at_one` evaluates the monomial symmetric function for $(k,1)$ at $(1,1)$ for every nonnegative $k$.
- `arxiv240915691_esymm_at_one` evaluates the $j$th elementary symmetric polynomial at $(1,1)$ as $\binom{2}{j}$ for every nonnegative $j$.
- `OMA.disproof` negates the proposition expressed by the type of `OMA.S_arxiv_2409_15691.main`.

[Lean statement](statement.lean) · [Lean proof](proof.lean)

Statement SHA-256: 2d80038068b5ecd22a18a44959429f6376a9c98c445f2a105559480c1687f81d
Proof SHA-256: af1530295f3534434ccd0b33e9c1f3935dd5df51338fd34dba0ac77317d179d2

## References

[Source problem](<https://arxiv.org/abs/2409.15691>) — Thomas Hameister, Zhilin Luo, Benedict Morrissey  
Formal statement — credited to @yhay81
