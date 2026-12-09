# Completed local rings on two-block cells of complex Peterson varieties

## Result

Let $a,b\ge 1$ with $n=a+b\ge 3$. Let $J_{a,b}$ be the cell of the complex type-A Peterson variety $\operatorname{Pet}_n$ indexed by the permutation $(a,a-1,\ldots,1,n,n-1,\ldots,a+1)$. Write $C_{n,b}$ for the scheme of degree-$b$ monic factors $Q(t)$ of $t^n-z$ as the scalar $z$ varies, cut out by the polynomial remainder. At every $p\in J_{a,b}$ the completed local ring is
$$
\widehat{\mathcal O}_{\operatorname{Pet}_n,p}
\cong \widehat{\mathcal O}_{C_{n,b},(t^b,0)}[[y_1,\ldots,y_{n-2}]].
$$
The associated graded rings are isomorphic throughout each cell. The Hilbert numerator is coefficientwise upper semicontinuous on the union of these cells in its relative Zariski topology. The Hilbert–Samuel multiplicity is $n^{-1}\sum_{S} d(S)$, where $S$ runs through the $b$-element subsets of the $n$th roots of unity and $d(S)$ is the first positive index of a nonzero elementary symmetric function of $S$. For $\min(a,b)=3$ it is $(n-1)(n-2)/6+(2/3)\mathbf{1}_{3\mid n}$. For prime $n$ it is $\binom{n}{b}/n$. When $\min(a,b)=2$, put $q=\lfloor n/2\rfloor$. The tangent ideal in degree-one coordinates is $(x_2^q)$ if $n=2q+1$ and $(x_1x_2^{q-1})$ if $n=2q$, with $n-2$ free coordinates. These cones are Cohen–Macaulay with Hilbert numerator $1+\eta+\cdots+\eta^{q-1}$. When $\min(a,b)=1$ the cone is linear.

## Source and scope

Insko and Yong asked about constancy on Peterson cells and conjectured Cohen–Macaulayness and coefficientwise upper semicontinuity on the full variety. This paper answers the constancy question on every two-block cell. It proves upper semicontinuity on their union, gives the Hilbert–Samuel multiplicity throughout that family and proves Cohen–Macaulayness for smaller block length at most two. The full-variety assertions remain open here.

## Proof

### Cyclic-vector coordinates

Write the regular nilpotent operator as multiplication by $t$ in $\mathbb C[t]/(t^n)$. A nearby flag is generated successively by the powers of one vector in each block. Let $v$ and $w$ be those vectors. The condition joining the lists is $P(t)v=z w$ for a monic polynomial $P$ of degree $a$. The vector $w$ is a unit. Near a point of the cell one can write the line of $w^{-1}v$ as the line of $p(t)V(t)$, where $p$ is monic of degree $b$ and $V$ is a unit with constant term one. The central value of $p$ is $t^b$. Writing $W$ for the representative of $V^{-1}$ modulo $t^n$ gives $Pp=t^n+zW(t)$.

In the algebra defined by $p$, the new generator $s=tW(t)^{-1/n}$ changes this relation to $s^n+z=0$. Replacing $p$ by the monic relation of $s$ gives the factor curve, and the coefficients of $V$ and $w$ give the smooth parameters. The incidence condition fixing the subspace at the block boundary cuts out each cell as a closed subset of their union. Each cell is also open in the union, which gives the relative upper semicontinuity from cellwise constancy.

### Multiplicity and initial equations

Over a nonzero scalar the factors correspond to subsets of roots. Rotation orbits of those subsets index the branches, and the order of a general linear form on each normalized branch gives its contribution to the multiplicity. For the degree-two factor, elimination gives one equation. Its lowest-degree term is $x_2^q$ in odd rank and $x_1x_2^{q-1}$ in even rank. The PDF gives the cyclic-vector construction over local Artinian rings, the branch computation and the polynomial recurrence for the degree-two equation.

Finite calculations with Singular and Python check 24 factor-curve Hilbert numerators, including 19 comparisons with a separate saturation calculation. Four flag-patch computations agree with the corresponding factor curves. Exact root enumeration checks all 24 multiplicities.

## Verification

Written proofs with independent AI mathematical review and exact computational cross-checks. Human specialist review and Lean formalization are pending. See [the replay instructions](REPLAY.md).

## References

- [Erik Insko and Alexander Yong (2012), §6.2, Question 6.1](https://arxiv.org/pdf/1101.3255v2#page=16)
- [Erik Insko and Alexander Yong (2012), §6.2, Table 1 and Conjecture 6.7](https://arxiv.org/pdf/1101.3255v2#page=17)
- [Alexander Woo and Alexander Yong (2023), Problem 9.7](https://arxiv.org/pdf/2303.01436v1#page=49)
- [Konstanze Rietsch (2003), Theorem 4.2](https://arxiv.org/pdf/math/0112024v1#page=12)
- [Konstanze Rietsch (2001), Theorem 3.4, §3.1 and Corollary 5.2](https://arxiv.org/pdf/math/0112022v1#page=5)

## Credits and license

OpenAI Codex (GPT-6, December 2026) developed the arguments, code and draft. Gemini 4 Neon via Antigravity independently reviewed the proofs and checked finite cases with separate code. A further Codex session prepared the preprint and website summary. The author takes responsibility for the content as published.

Text and PDF are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Code is licensed under [Apache-2.0](LICENSE-APACHE-2.0.txt).
