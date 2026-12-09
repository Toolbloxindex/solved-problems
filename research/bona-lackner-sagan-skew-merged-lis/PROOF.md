# Strict log-concavity of the longest increasing subsequence distribution of skew-merged permutations

Tomás Correia · Independent researcher · 9 December 2026 · Version 1.0

## Abstract

A permutation is skew-merged if its entries can be partitioned into an increasing subsequence and a decreasing subsequence. For every positive length, we prove that the counts of skew-merged permutations by longest increasing subsequence length are strictly log-concave at every interior index, settling Conjecture 3.3 of Bóna, Lackner and Sagan. We derive an exact coefficient formula and a polynomial recurrence by counting partitions into two monotone subsequences, and bound a hypergeometric correction to prove the strict inequalities. The proof has been independently reviewed by an AI system.

## 1. Introduction

Bóna, Lackner and Sagan asked whether the distribution of the longest increasing subsequence length within the skew-merged permutations is log-concave. They verified this up to length nine and established the involution case. The class consists equivalently of the permutations avoiding 2143 and 3412, by Stankova's characterization. [Bóna, Lackner and Sagan, Conjecture 3.3, Theorem 3.4 and Corollary 3.5](https://arxiv.org/pdf/1511.08653v1#page=7) · [Stankova](https://doi.org/10.1016/0012-365X(94)90242-9)

Write $s_{n,k}$ for the number of skew-merged permutations of $[n]$ whose longest increasing subsequence has length $k$, and put $L_n(x)=\sum_{k=1}^n s_{n,k}x^k$ and $H_m(x)=\sum_{j=0}^m\binom mj^2x^j$. A binomial coefficient with nonnegative upper index and lower index outside its usual range is zero. Empty sums vanish.

**Theorem 1.** For $n\ge1$ and $1\le k\le n$,

$$s_{n,k}=\binom nk^2-\binom{n-1}{k}^2-2\sum_{i=0}^{k-1}\sum_{j=0}^{n-k-1}\binom{n-2-i-j}{k-1-i}\binom{i+j}{i}^2.$$

Also, for $n\ge2$,

$$L_n(x)-(1+x)L_{n-1}(x)=H_n(x)-(2+x)H_{n-1}(x)+(1-x)H_{n-2}(x).$$

**Theorem 2.** For every $n\ge1$ and $2\le k\le n-1$, one has $s_{n,k}^2>s_{n,k-1}s_{n,k+1}$.

We count partitions into increasing and decreasing subsequences by marking points common to a longest subsequence of each kind. Atkinson used these points to enumerate the whole class, and Strehl supplied a refined recurrence for their marked count. We use the refinement to recover the longest increasing subsequence distribution and transform the result into a squared binomial coefficient times a simple correction. The correction bound proves each inequality directly. [Atkinson, Theorems 1–2 and Lemmas 8–9](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v5i1r6), [Strehl, equations (1) and (2)](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v5i1r6/comment/)

## 2. Counting the two-colorings

Use the plot of a skew-merged permutation $\pi$. Let $k$ and $d$ denote its longest increasing and decreasing subsequence lengths. The two subsequences in any partition show that $k+d\ge n$. Any increasing and decreasing subsequence intersect in at most one point, so $k+d\le n+1$. If $k+d=n+1$, every pair of longest subsequences has exactly one common point and their union is the whole plot. Call such a common point a *crossing point*.

If $k+d=n$, every partition has sizes $k$ and $d$, and the partition is unique. In two distinct partitions the increasing sets could differ only by a swap, since an increasing set meets the other partition's decreasing set in at most one point. If the swapped pair is increasing, the point originally assigned to the decreasing set can be added to the original increasing set. If it is decreasing, the point originally assigned to the increasing set can be added to the original decreasing set. Each possibility contradicts maximal length.

For $k+d=n+1$, write $I$ and $D$ for any longest increasing and decreasing subsequences. For each crossing point there is exactly one pair $(I,D)$ meeting there. Indeed, if two pairs share the same intersection point $p$, the increasing subsequence of one and the decreasing subsequence of the other must cover the plot with intersection $p$, forcing the two pairs equal. Also, at least one of the two kinds of longest subsequence is unique. To see this, suppose $I_1,I_2$ and $D_1,D_2$ are two distinct choices of each kind. The sets $I_1$ and $I_2$ differ by one swap, as each consists of the complement of $D_1$ and its respective intersection with $D_1$. Put $p=I_1\cap D_1$ and $q=I_2\cap D_1$, denoting each point by the same symbol as its singleton. The point $r$ of $I_1\cap D_2$ differs from $p$, since $D_2$ and $D_1$ are distinct. Then $r$ belongs to $I_2$ as well. The point $q$ also belongs to $D_2$, since $D_2$ contains the complement of $I_1$. This gives two distinct points in $I_2\cap D_2$, a contradiction.

If there are at least two crossing points, they form a block occupying consecutive positions and consecutive values, in the orientation of the unique longest subsequence. For the increasing case, let $I$ be the unique longest increasing subsequence and put $D_0=\pi\setminus I$. A point of $I$ is a crossing point exactly when adjoining it to $D_0$ gives a decreasing subsequence. If $p,q$ are two crossing points in increasing order, no point of $D_0$ can have position between $p,q$, since it would need value below $p$ and above $q$. Every intermediate point of $I$ can be adjoined to $D_0$ because both its position and its value lie between those of $p,q$. Applying this position argument to the inverse permutation shows that the values also form an interval. Reversing the values interchanges the orientations and proves the decreasing case.

Let $Z_n(x)$ count plots with a marked crossing point, with weight $x^{k-1}$, and let $Z_0=0$. The plots with at least one crossing point are exactly the plots whose Robinson–Schensted shape is a hook: Schensted's theorem gives first row and column of lengths $k,d$, and these occupy the whole shape precisely when $k+d=n+1$. Conversely, any permutation of hook shape has longest increasing and decreasing subsequences covering its plot, so it admits a partition into two monotone subsequences. A standard Young tableau of the hook with first row length $k$ is fixed by choosing the $k-1$ noncorner row entries from the $n-1$ entries other than 1. The Robinson–Schensted bijection counts pairs of these tableaux, so the generating polynomial with weight $x^{k-1}$ is $H_{n-1}(x)$. [Schensted](https://doi.org/10.4153/CJM-1961-015-3) · [Bóna, Lackner and Sagan, Theorem 2.1](https://arxiv.org/abs/1511.08653v1)

For a mark other than the leftmost crossing point, contract the mark and its predecessor. They are consecutive in positions and values. The inverse expands a marked crossing point into a consecutive pair in either orientation and marks the right point. Expansion in the increasing orientation raises $k$ by one and leaves $d$ fixed, as a longest increasing subsequence through the mark can use both new points, and a decreasing one can use only one. Contraction of an increasing pair of crossing points lowers $k$ by one: every longest increasing subsequence uses both, by uniqueness, and every increasing subsequence using a single point of the pair can be extended by the other. The decreasing case follows by interchanging orientations. These operations preserve the covering condition for the pair of maximal subsequences, and each point of the expanded pair is crossing. Thus the original predecessor is the left point of the pair. The increasing expansion contributes factor $x$ and the decreasing expansion contributes factor 1. With the leftmost mark as the remaining case this proves Strehl's refined recurrence in polynomial form,

$$Z_n(x)=H_{n-1}(x)+(1+x)Z_{n-1}(x).$$

Now count partitions with a labeled increasing part of size $j$ and decreasing complement, weighting a partition by $x^j$. The positions and values of the increasing part can be chosen independently, and both subsequences then have forced orders. The generating polynomial is $H_n(x)$. A plot with $k+d=n$ contributes just $x^k$, by the uniqueness argument above. A plot with $k+d=n+1$ contributes one partition of weight $x^k$ for each longest increasing subsequence and one of weight $x^{k-1}$ for each longest decreasing subsequence. Each maximal chain gives such a partition by choosing a chain of the other kind and deleting their intersection from that other chain. For a plot with $t$ crossing points, the two multiplicities are $1,t$ for an increasing block and $t,1$ for a decreasing block. For $t=1$ both are 1. Deduct $x^k$ for each plot and an additional $x^{k-1}$ for each plot with a crossing point. The remaining terms correspond to non-leftmost marks, of weight $x^{k-1}$ for an increasing block and $x^k$ for a decreasing block. Under contraction, each of these weights is $x^{k'}$, where $k'$ is the longest increasing subsequence length after contraction. The two choices of orientation therefore give $2x Z_{n-1}(x)$. Hence

$$L_n(x)=H_n(x)-H_{n-1}(x)-2xZ_{n-1}(x).\tag{1}$$

Iterating the recurrence for $Z_{n-1}$ gives $\sum_{m=0}^{n-2}(1+x)^{n-2-m}H_m(x)$. Extracting the coefficient of $x^k$ in (1), with $m=i+j$, yields Theorem 1's formula. Subtracting $(1+x)$ times (1) at $n-1$ and using the recurrence for $Z_{n-1}$ gives the stated recurrence for $L_n$.

## 3. A normalized coefficient formula

Put $a=k$, $b=n-k$, and $h_{a,b}=\binom{a+b}{a}^2$. Introduce formal variables $u,v$ and the series $F(u,v)=\sum_{a,b\ge0} h_{a,b}u^av^b$. Vandermonde's identity gives

$$h_{a,b}=\binom{a+b}{a}\sum_{t=0}^{\min(a,b)}\binom at\binom bt=\sum_{t=0}^{\min(a,b)}\frac{(a+b)!}{(a-t)!(b-t)!\,t!^2}.$$

By the multinomial theorem, $F(u,v)=\sum_{t\ge0}\binom{2t}{t}(uv)^t/(1-u-v)^{2t+1}$. In (1), the coefficient of $x^{a-1}$ in $Z_{n-1}$ is $[u^{a-1}v^{b-1}] F(u,v)/(1-u-v)$, by the recurrence for $Z$. The coefficient is zero if $b=0$. For $a,b\ge1$, extract it from the series, reindex by $t$ starting at 1, and multiply by 2 to obtain

$$2[x^{a-1}]Z_{n-1}(x)=\sum_{t=1}^{\min(a,b)}\frac{(n-1)!}{(a-t)!(b-t)!(t-1)!^2}\frac{2}{2t-1}=\frac{h_{a,b}}{n}\sum_{t=1}^{\min(a,b)}p_t\frac{2t^2}{2t-1},$$

where $p_t=\binom at\binom bt/\binom na$. This is the probability of drawing $t$ marked elements in a uniform sample of $a$ elements among $n$, with $b$ marked. In particular $\sum_t t p_t=ab/n$, since each marked element is sampled with probability $a/n$. Since $2t^2/(2t-1)=t+t/(2t-1)$ and $\binom{n-1}{a}^2=(b/n)^2h_{a,b}$, equation (1) becomes

$$s_{n,a}=\frac{h_{a,b}}{n}(a-\delta_{a,b}),\qquad \delta_{a,b}=\sum_{t=1}^{\min(a,b)}p_t\frac{t}{2t-1}.\tag{2}$$

This also holds for $b=0$ by the empty sum convention. We always have $0\le\delta_{a,b}\le1$. If $a\ge2$ and $b\ge5$, then

$$p_2=\frac{(a-1)(b-1)}4p_1\ge p_1,$$

so $p_1\le1/2$. For $t\ge2$ one has $t/(2t-1)\le2/3$, giving $\delta_{a,b}\le 2/3+p_1/3\le5/6$ in this range.

## 4. Proof of strict log-concavity

Fix $a\ge2$, $b=n-a\ge1$. Let $B=h_{a,b}/n$. By (2) and the ratios of consecutive binomial coefficients, the product of the neighboring coefficients is bounded above by

$$s_{n,a-1}s_{n,a+1}\le B^2(a^2-1)\left(\frac{ab}{(a+1)(b+1)}\right)^2.$$

If $1\le b\le4$, the central coefficient is at least $B(a-1)$ and

$$\frac{(a-1)^2}{(a^2-1)}\left(\frac{(a+1)(b+1)}{ab}\right)^2=\left(1-\frac1{a^2}\right)\left(1+\frac1b\right)^2\ge\frac34\left(\frac54\right)^2=\frac{75}{64}>1.$$

If $b\ge5$, the central coefficient is at least $B(a-5/6)$. The binomial factor in the upper bound is at most $(a/(a+1))^2$. For $a\ge2$ we have

$$36(a+1)^2(a-5/6)^2-36a^2(a^2-1)=12(a-2)^3+49(a-2)^2+42(a-2)+9>0.$$

The central square thus exceeds the neighboring product in both ranges. This proves Theorem 2, including every inequality in Conjecture 3.3.

## Verification

The written proof was independently reviewed by Gemini 4 Neon. Human expert review and full Lean formalization are pending. Lean checks the auxiliary correction bound and the final elementary comparison under explicit hypotheses. The all-length enumeration and coefficient derivation are written proofs.

OpenAI Codex (GPT-6, 9 December 2026) developed the proof, replay code and exposition and prepared the publication. Gemini 4 Neon independently reviewed the mathematics and ran separately implemented exact checks. The author takes responsibility for the content as published.

Exact replay and source files are available from the [public repository](https://github.com/Toolbloxindex/solved-problems/tree/main/research/bona-lackner-sagan-skew-merged-lis) and [canonical research page](https://www.tomdco.com/research/bona-lackner-sagan-skew-merged-lis).

Mathlib repository and license: https://github.com/leanprover-community/mathlib4 (Apache-2.0), revision `0df444a360eaa60ab8c11dca51a86af692955474`.

## References

- M. D. Atkinson. *Permutations which are the union of an increasing and a decreasing subsequence*. Electronic Journal of Combinatorics 5(1), R6 (1998). [Publisher](https://doi.org/10.37236/1344)
- Miklós Bóna, Marie-Louise Lackner, and Bruce E. Sagan. *Longest Increasing Subsequences and Log Concavity*. Annals of Combinatorics 21(4), 535–549 (2017). [Publisher](https://doi.org/10.1007/s00026-017-0365-x)
- C. Schensted. *Longest Increasing and Decreasing Subsequences*. Canadian Journal of Mathematics 13, 179–191 (1961). [Publisher](https://doi.org/10.4153/CJM-1961-015-3)
- Zvezdelina E. Stankova. *Forbidden subsequences*. Discrete Mathematics 132(1–3), 291–316 (1994). [Publisher](https://doi.org/10.1016/0012-365X(94)90242-9)
- Volker Strehl. *Comment on “Permutations which are the Union of an Increasing and a Decreasing Subsequence,” by M. D. Atkinson*. Supplement to Electronic Journal of Combinatorics 5(1), R6 (1998). [Journal supplement](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v5i1r6/comment/)
