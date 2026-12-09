# Exact cross numbers under an elementary Sylow 2-rank bound and low-rank transfer

The cross number of a sequence in a finite abelian group is the sum of the reciprocals of its terms' orders. We prove that the maximal cross number of a sequence with no nonempty zero-sum subsequence is the sum of $1-1/n$ over the orders $n$ of the cyclic prime-power summands. The maximum over nonempty minimal zero-sum sequences is that sum plus the reciprocal of the group exponent. These formulas hold for a direct sum of $r\ge1$ copies of the cyclic group of order two and a nontrivial group of odd prime-power order, with odd prime $q$, whenever $2^{r-1}\le r(q-1)$. They also hold when $r=5$ and the odd component has exponent three. For $r=1$ or $2$, the formulas transfer from a nontrivial odd component of exponent dividing $3q^b$, where $q\ge5$ is prime and $b\ge1$. The proof uses a character of the elementary abelian component to bound the weights of mixed terms.

## Introduction

The Krause–Zahlten cross number conjecture predicts the maximum on minimal zero-sum sequences from the prime-power elementary divisors. Its corresponding prediction for zero-sum-free sequences follows by adjoining the negative of a sequence's sum. The exact conjecture is stated by Gao and Geroldinger in Conjecture 9.4 and by He in Conjecture 1. Kim's Theorem 8 gives both maxima for groups with two primary components when at least one of them is cyclic. The cases below allow both primary components to be noncyclic. Geroldinger and Schneider's 1994 Theorems 1 and 2 cover earlier cases including the evaluation on $C_{30}\oplus C_2$. Bashir and Schmid announced the rank-one transfer and the rank-two odd-primary case in January 2024. [Geroldinger and Schneider, Theorems 1 and 2](https://doi.org/10.1006/eujc.1994.1043) · [Bashir, Remarks II, items 1 and 2](https://imsc.uni-graz.at/AlgNTh/slides/Slides_Bashir_250124.pdf#page=29) [Gao and Geroldinger, Conjecture 9.4](https://imsc.uni-graz.at/geroldinger/55-zero-sum-problems-survey.pdf#page=25) · [He, Conjecture 1](https://arxiv.org/pdf/1308.3896#page=4) · [Kim, Theorem 8](https://arxiv.org/pdf/1410.6867#page=6)

For a finite abelian group $B\cong\bigoplus_i C_{n_i}$, with the $n_i$ prime powers, write $k^*(B)=\sum_i(1-1/n_i)$ and $K^*(B)=k^*(B)+1/\exp(B)$. Write $k(B)$ for the maximum over sequences with no nonempty zero-sum subsequence and $K(B)$ for the maximum over nonempty zero-sum sequences with no nonempty proper zero-sum subsequence.

**Theorem 1.** Let $r\ge 1$ and let $H$ be a nontrivial finite abelian $q$-group with $q$ odd. Set $G=C_2^r\oplus H$. If $2^{r-1}\le r(q-1)$, then $k(G)=k^*(G)$ and $K(G)=K^*(G)$. Both equalities also hold when $q=3$, $\exp(H)=3$, and $r=5$.

**Theorem 2.** Let $H$ be a nontrivial finite abelian group of exponent dividing $3q^b$, where $q\ge5$ is prime and $b\ge1$. Suppose $k(H)=k^*(H)$ and $K(H)=K^*(H)$. For $r\in\{1,2\}$, the group $G=C_2^r\oplus H$ satisfies both conjectural equalities. In particular this gives both equalities for $C_2^2\oplus C_3\oplus H_q$ and $C_2^2\oplus H_3\oplus C_q$, where $H_q$ is any finite abelian $q$-group and $H_3$ is any elementary abelian 3-group.

The group-algebra product is classical. Our use combines character evaluation with a weighted degree and a bound on the number of available binary labels. For the order-counting argument the closest general antecedent is Girard's order-count integer program. [Gao, Geroldinger and Halter-Koch, Theorem A and §3](https://doi.org/10.1216/RMJ-2009-39-3-805) · [Girard, Theorem 2.1](https://arxiv.org/pdf/0712.0331)

The first proof uses a character of the 2-component to put a weighted degree constraint on part of a zero-sum-free sequence. The second counts mixed terms separately by their odd orders. Both arguments first quotient by the pure order-two terms and merge pairs with repeated labels. A bound that keeps track of the largest odd order among mixed terms also controls the weight lost when deleting a term of an atom.

## Proofs

Write $P=C_2^r$. A term is mixed if its projections in $P$ and $H$ are both nonzero, and pure otherwise. The odd order of a mixed term is the order of its $H$-projection.

**Reduction.** Let $S$ be zero-sum free, with $a$ pure terms of order two. These terms are linearly independent in $P$. Their subset sums fill their span $W$. Delete them and project the remaining terms to $(P/W)\oplus H$. A nonempty zero-sum in the projection would have a sum in $W\oplus 0$ before projection, and a subset of the deleted terms would cancel it. The projection preserves zero-sum freeness and can only increase the weight of the surviving terms.

Put $t=r-a$. In the quotient, if two mixed terms have the same $P/W$-projection and the same odd order $d$, replace them by their sum. Its order is a divisor of $d$, and its weight is at least $1/d$, the weight of the pair. The sum is nonzero and the replacement preserves zero-sum freeness, since any subsequence using the replacement can be expanded back to the original two positions. Iteration terminates and yields a sequence $T$ with no pure order-two terms and at most one mixed term of each odd order for each nonzero label in $P/W$. We have $k(S)\le a/2+k(T)$. Projection and replacement never introduce a new mixed odd order. When $t=0$, a mixed term of odd order $d$ increases the weight under projection by $1/(2d)$.

**Passing from zero-sum-free sequences to atoms.** Suppose $k(H)$ and $K(H)$ have their predicted values and $k(G)\le k^*(G)$. An atom means a nonempty minimal zero-sum sequence. An atom consisting entirely of pure terms lies in one component. The component maxima $K(H)$ and $(r+1)/2$ are both at most $K^*(G)$, using $k^*(H)\ge 1-1/\exp(H)$ and $r\ge1$. If an atom has exactly one mixed term of odd order $d$, its other order-two terms are independent and all of them sum to the 2-projection of that term. Replace the mixed term by its $H$-projection and discard the pure order-two terms. The resulting sequence is an atom in $H$. Indeed, a proper zero-sum in $H$ avoiding the projected mixed term also occurs in the original sequence. One containing it lifts to a proper zero-sum by adjoining all the pure order-two terms. Thus the original weight is at most
$$
r/2+K(H)-1/(2d)\le k^*(G)+1/(2\exp(H)).
$$
If the atom has at least two mixed terms, delete one with largest odd order $D$. Apply the reduction to the remaining zero-sum-free sequence, with the same $a$ as in the atom. When $t=0$, at least one remaining mixed term gains at least $1/(2D)$ upon projection, so the atom has weight at most $r/2+k(H)=k^*(G)$. For $t>0$, it is sufficient to prove
$$
k(T)\le k^*(H)+t/2-1/(2D)
\tag{1}
$$
when the remaining mixed odd orders are bounded above by $D$. If $H$ has prime exponent $q$, one can use $k(G)\le k^*(G)$ directly in this last case by deleting any mixed term, which has full order $2q$.

The lower bound $k(G)\ge k^*(G)$ uses $n_i-1$ copies of a generator of each cyclic prime-power summand. Adjoining the negative of the sum gives an atom because a proper subsequence containing the new term would leave a nonempty zero-sum complement among the original terms. The appended term is the sum of generators in all summands and has order $\exp(G)$. This gives $K(G)\ge K^*(G)$.

**Proof of Theorem 1.** Write $H=\bigoplus_i C_{q^{a_i}}$ and $m=\max_i a_i$. We first give the character constraint. In $\mathbb F_q[(P/W)\oplus H]$ the product $\prod_{g\in T}(1-X^g)$ has identity coefficient 1, since only the empty subsequence sums to zero. For each character $\chi:P/W\to\{1,-1\}$, evaluate $X^{(u,h)}\mapsto\chi(u)X^h$ in $\mathbb F_q[H]$. Some evaluation of the product is nonzero. If all evaluations vanished, orthogonality would recover each coefficient in $\mathbb F_q[H]$ as $2^{-t}$ times the sum of the evaluations weighted by the corresponding character values. Here the orthogonality sum is zero at each nonzero $u$ by pairing characters with their products by a character sending $u$ to $-1$.

Choose cyclic generators $e_i$ in $H$. Its group algebra is the truncated polynomial ring on $y_i=X^{e_i}-1$, with $y_i^{q^{a_i}}=0$. These relations follow by Frobenius, and the generators and equality of dimensions give the isomorphism. Give $y_i$ weight $q^{-a_i}$. The largest weight of a surviving monomial is $k^*(H)$. If $h$ has order $q^v$, all monomials of $1-X^h$ have weight at least $q^{-v}$. Indeed the coordinate exponent of $h$ at $e_i$ is divisible by $q^{\max(a_i-v,0)}$. The Frobenius identity applied to $(1+y_i)$ raised to this power bounds the first nonconstant degree in that coordinate. The same lower bound holds after taking the product over coordinates and dropping the constant term.

In a nonzero character evaluation, the factors with $\chi(u)=1$ therefore contribute a total minimum weight of at most $k^*(H)$, since weights of monomials add under products. If $A$ is the cross number of all pure odd terms and $B$ is the cross number of the mixed terms with $\chi(u)=1$, this says $A+2B\le k^*(H)$. For $t=0$ it also gives $k(H)\le k^*(H)$. For a nonzero atom in $H$, delete a term of maximal order $q^j$ and apply this same bound in $H[q^j]$. At least one cyclic summand of order $q^m$ shrinks to $q^j$, so $k^*(H[q^j])+q^{-j}\le k^*(H)+q^{-m}$. The atom consisting of zero has weight $1\le K^*(H)$. This proves both formulas in $H$.

For $t>0$, at most $2^{t-1}$ labels have $\chi(u)=-1$. If all mixed odd orders are at most $q^j$, the weight of those terms is at most
$$
\frac{2^{t-1}}2\sum_{i=1}^{j}q^{-i}
=\frac{2^{t-1}}{2(q-1)}(1-q^{-j}).
$$
A trivial character contributes zero to this part. The sequence $2^{t-1}/t$ is nondecreasing for positive integer $t$, so the hypothesis bounds the last expression by $t/2-t/(2q^j)$. Together with $A+B\le k^*(H)$ this proves the required zero-sum-free bound and (1) with $D=q^j$. The bounds for atoms above complete this case.

For $r=5$ and $H=C_3^s$, the same argument applies when $t\le4$. When $t=5$, consider the weight in units of $1/6$. The pure odd and kernel mixed terms contribute at most $4s$, and at most 16 outside terms are possible, each of weight 1. To exceed the target $4s+15$ requires exactly 16 outside terms and equality in $A+B\le k^*(H)$. As $A+2B\le k^*(H)$, one has $B=0$ and $A=k^*(H)$. The pure odd subsequence has every element of $H$ as a subset sum, including zero by the empty subset. Otherwise a term equal to the negative of a missing sum could be appended without producing a zero-sum, contradicting maximality in $H$. Any dependency among the 16 outside labels now gives a zero-sum by cancellation in $H$. There is such a dependency in dimension 5, so the target cannot be exceeded. The atom bound for exponent $2q$ applies.

**Proof of Theorem 2.** For $t>0$ the weight of all mixed terms of $T$, when their odd orders are at most $D$, is at most
$$
\frac{2^t-1}{2}\sum_{1<d\le D,\ d\mid 3q^b}\frac1d.
$$
Write $j=\max\{i\le b:q^i\le D\}$ for $D\ge1$. The sum is at most
$$
\frac13+\frac43\sum_{i=1}^j q^{-i}\le \frac23-\frac{1}{3q^j}.
$$
With $t=2$ this gives mixed weight at most $1-1/(2q^j)\le 1-1/(2D)$. With $t=1$ the weight is at most $1/3\le 1/2-1/(2D)$ for $D\ge3$. When there are no mixed terms we may take $D=3$, or retain the deleted term's $D\ge3$ in the atom argument. The pure terms of $T$ weigh at most $k(H)=k^*(H)$. This proves the zero-sum-free upper bound, including $t=0$ by projection, and (1). The atom argument applies, and the lower bounds give equality. Kim's Theorem 8(1) supplies the odd-part hypothesis for the two indicated families.

**A rank-one consequence.** The same divisor bound gives the transfer from $H$ to $C_2\oplus H$ when the odd integer $\exp(H)$ has at most two prime divisors and the two formulas hold in $H$. For $t=1$ the required inequality follows from
$$
\sum_{1<d\le D,\ d\mid\exp(H)}\frac1d+\frac1D\le1.
$$
For $D\ge9$ the sum without $1/D$ is at most $(3/2)(5/4)-1=7/8$. For odd $3\le D\le7$, only primes can contribute to the sum and it is at most $1/3+1/5$. The single-$C_2$ transfer overlaps an announced Bashir–Schmid result. Applied with Kim's Theorem 8(1), it gives both equalities on $C_{30}\oplus C_{3^s}$ and $C_{30}\oplus C_{5^s}$ for all $s\ge1$. The latter also follows from Theorem 2. [Bashir's slides, Remarks II](https://imsc.uni-graz.at/AlgNTh/slides/Slides_Bashir_250124.pdf#page=29) · [Kim, Theorem 8](https://arxiv.org/pdf/1410.6867#page=6)

In particular, the formulas give $(k,K)=(7/2,11/3)$ for $C_6^3$, $(47/15,19/6)$ for $C_2^2\oplus C_3^2\oplus C_5$, and $(37/15,5/2)$ for $C_{30}\oplus C_2$.

## Verification

OpenAI Codex (GPT-6, December 2026) developed the written proof and code. Separate Codex sessions reviewed the argument, ran finite spot checks and prepared the preprint and website summary. The mathematical proofs are independent of the finite computations. Human specialist review and Lean formalization are pending. The author takes responsibility for the content as published. See [the replay instructions](REPLAY.md).
