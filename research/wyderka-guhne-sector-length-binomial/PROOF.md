# Linear bounds for Pauli sector thresholds and the exact fourth-order threshold of eight qubits

## Introduction

Anschuetz, Chen, Kiani and King proved threshold existence in their August 2024 preprint, Theorem B.1. The quantitative order-four item appears in Serrano-Ensástiga, Giraud and Martin, §V.3 after Theorem 2. [2024 preprint](https://arxiv.org/html/2408.15699v1) · [Quantitative question](https://arxiv.org/html/2507.12680v2#S5.SS3).

Let $\rho$ be an $n$-qubit density matrix and set
$$
 A_k(\rho)=\sum_{\operatorname{wt}(P)=k}(\operatorname{Tr}\rho P)^2.
$$
Here $P$ ranges over tensor products of $I,X,Y,Z$, and the weight counts nonidentity factors. Set $A_0(\rho)=1$. The product state $|0\rangle^{\otimes n}$ has $A_k=\binom nk$. Let $n_0(k)$ be the least integer $n\ge k$ for which $A_k\le\binom nk$ holds for every $n$-qubit state. If the bound holds at one size, it holds at every larger size by counting marginals. [Wyderka and Gühne, Eqs. (1)–(4) and Lemma 1][WG].

Wyderka and Gühne asked whether $n_0(k)$ is finite for every $k$. Anschuetz, Chen, Kiani and King proved that $(3^k-1)/2$ suffices by constructing anticommuting families from ternary trees. Serrano-Ensástiga, Giraud and Martin asked for the least threshold in every order. Their analytic fourth-sector bound starts at nine qubits. Their numerics indicated that eight might suffice. [Wyderka and Gühne, Conjecture 6][WG], [Anschuetz et al., supplement Proposition II.1 and §II C][ACKKS], [Serrano-Ensástiga et al., §V.3 and Table 3][SGM].

**Theorem 1.** For every integer $k\ge2$,
$$
 2k-1\le n_0(k)\le4k-5.
$$

**Theorem 2.** The fourth-sector threshold is $n_0(4)=8$. The sixth-sector threshold satisfies $n_0(6)\le13$.

Anschuetz et al. relate the maximum sector length to the Lovász theta number of an anticommutation graph. The spectrum of the matrices indexed by pairs of Pauli strings comes from the nonbinary Johnson scheme of Tarnanen, Aaltonen and Goethals. We give a dual certificate whose edge entry depends only on the two supports and prove its positivity at a linear threshold. A matching argument and a generating function for the ordinary Johnson eigenvalues give the needed sign estimates. At orders four and six we use separate rational certificates at the stated sizes. A padded Bell pair yields the lower bound in Theorem 1. [Anschuetz et al., supplement §II B][ACKKS], [Tarnanen, Aaltonen and Goethals, pp. 279–285][TAG], [Bannai, Kurihara, Zhao and Zhu, §3.2, Eq. (3.8)][BKZZ].

## 2. Bounds from anticommuting Pauli strings

Write $G_{n,k}$ for the graph whose vertices are the weight-$k$ Pauli strings and whose edges join anticommuting pairs. Let $J$ be the all-ones matrix on these vertices. A real symmetric matrix $Z=bI+Y-J$ gives $A_k(\rho)\le b$ if $Z$ is positive semidefinite and $Y$ is supported on the edges. This is the dual certificate for the Lovász theta upper bound. [Anschuetz et al., supplement §§II B–C][ACKKS].

Here is a direct proof. Put $v_P=\operatorname{Tr}(\rho P)$ and $R_{PQ}=\operatorname{Re}\operatorname{Tr}(\rho PQ)$. Then $R$ has diagonal entries $1$ and vanishes on edges. For any real vector $u$, the variance of the Hermitian operator $\sum_P u_P P$ is $u^\mathsf{T}(R-vv^\mathsf{T})u\ge0$. If $A_k>0$, set $X=\operatorname{diag}(v) R\operatorname{diag}(v)/A_k$. This matrix is positive semidefinite, has trace $1$, and vanishes on edges. We have
$$
 \operatorname{Tr}(JX)=v^\mathsf{T}Rv/A_k\ge A_k,
 \qquad
 0\le \operatorname{Tr}(ZX)=b-\operatorname{Tr}(JX).
$$
The case $A_k=0$ follows from $b\ge0$ for the certificates below. This argument works for mixed and pure states.

For two vertices with supports $S,U$, put $a=|S\setminus U|=|U\setminus S|$ and let $d$ count the positions in $S\cap U$ with different Pauli labels. Let $D_{a,d}$ be the zero-one matrix of pairs of this type. Anticommutation holds precisely when $d$ is odd.

We will use $n\ge2k$. Write $M=n-k$. For each $t\in\{0,\ldots,k\}$ set $r=k-t$. The matrices $D_{a,d}$ have simultaneous eigenvalues indexed by $(t,s)$, $0\le s\le r$. The eigenvalue is zero if $a>r$. For $a\le r$ it is
$$
 \lambda_{a,d}(t,s)=3^a[x^d](1-x)^t(1+2x)^{r-a} E_a(r,M;s),
 \quad
 E_a(r,M;s)=\sum_{h=0}^s(-1)^h\binom sh
              \binom{r-s}{a-h}\binom{M-s}{a-h}.
 \tag{1}
$$
Binomial coefficients with out-of-range lower indices are zero. The eigenvalue of $J$ is $3^k\binom nk$ at $(0,0)$ and is zero elsewhere. These are the nonbinary Johnson eigenvalues in the support and label coordinates above. We prove (1) here. [Tarnanen, Aaltonen and Goethals, pp. 279–285][TAG], [Bannai et al., Eq. (3.8)][BKZZ].

On a fixed support, write the real function space of the three labels as the orthogonal sum of constants and zero-sum functions. Over all supports, group the resulting tensor summands by the set $T$ of positions carrying zero-sum functions. Take $|T|=t$. The varying support off $T$ is an $r$-subset of an $(r+M)$-set. Summing over the other vertex's labels with a variable $x$ for a differing shared label gives $1-x$ on each zero-sum factor and $1+2x$ on each other shared factor. If a position of $T$ is missing from either support, the corresponding action is zero by zero-sum cancellation. The $a$ labels on newly selected sites contribute $3^a$. The remaining operator sums functions over the $r$-subsets at distance $a$ from a given $r$-subset. Distance here means the number of elements removed from the first subset.

For this ordinary Johnson operator, let $F_s$ be the span of functions $1_{\{W\subset S\}}$ with $|W|=s$, evaluated on the $r$-subsets $S$. The spaces are nested because for $s<r$ the sum of the indicators of all $(s+1)$-sets containing $W$ is $(r-s)1_{\{W\subset S\}}$. Also $F_r$ is the whole space. The image of $1_{\{W\subset S\}}$ under the distance-$a$ operator depends only on $|W\cap S|$. Expand that function on $\{0,\ldots,s\}$ in the basis $\binom{j}{i}$, $0\le i\le s$. Each $\binom{|W\cap S|}{i}$ is the sum of indicators indexed by the $i$-subsets of $W$. Therefore the operator on $F_s/F_{s-1}$ is scalar, with the coefficient at $i=s$ independent of $W$. By symmetry of the operator the same scalar acts on $F_s\cap F_{s-1}^\perp$, taking $F_{-1}=\{0\}$.

To compute the scalar, choose $s$ disjoint ordered pairs $(u_i,w_i)$ and use the function $\prod_{i=1}^s(1_{\{u_i\in S\}}-1_{\{w_i\in S\}})$. Its expansion belongs to $F_s$. It is orthogonal to each indicator for an $(s-1)$-set, since some pair avoids that set and exchanging its elements flips the sign. Evaluate at a set containing every $u_i$ and no $w_i$. A set making a nonzero contribution must select exactly one element of each pair. Switching $h$ of these pairs gives sign $(-1)^h$ and leaves $a-h$ removals and insertions off the pairs. The choices give $E_a$ in (1). For $s=0$ the function is constant. The orthogonal decomposition over $T$ and the levels $s$ accounts for the full spectrum.

## 3. Proof of Theorem 1

The lower bound follows from a Bell pair tensored with $n-2$ pure product qubits. Its sector generating polynomial is $(1+3x^2)(1+x)^{n-2}$, since the Bell pair has three unit-magnitude two-site expectations and vanishing one-site expectations. Tensor products multiply the polynomials by factorization of expectations. The difference from the pure product value at order $k$ is
$$
 2\left(\binom{n-2}{k-2}-\binom{n-2}{k-1}\right).
$$
At $n=2k-2$ it is positive for every $k\ge2$. For $k=2$ the upper bound $n_0(2)\le3$ is Wyderka and Gühne's Proposition 2. We prove the upper bound for $k\ge3$. [Serrano-Ensástiga et al., Proposition 2][SGM], [Wyderka and Gühne, Proposition 2][WG].

Suppose $n\ge4k-5$, so $M\ge3k-5\ge k$. Put $B=\binom nk$ and take
$$
 Z=B I+\sum_{a=0}^{k-1}\ \sum_{\substack{1\le d\le k-a\\d\ {\rm odd}}}
          \frac{B}{2^{k-1}\binom Ma}D_{a,d}-J .
 \tag{2}
$$
We prove $Z\succeq0$. For fixed $t,s$ define
$$
 L_s(z)=\sum_{a=0}^{r}\frac{z^a E_a(r,M;s)}{\binom Ma},
 \qquad r=k-t.
$$
Summing the odd label coefficients in (1) by evaluation at $x=1$ and $x=-1$ gives the eigenvalue of $Z/B$ as
$$
 1+\mathbf 1_{\{t=0\}}\frac{3^k}{2^k}L_s(1)
      -\frac{L_s(-3)}{(-2)^r}
      -\mathbf 1_{\{t=s=0\}}3^k .
 \tag{3}
$$
In this calculation the $a=k$ term may be included because its odd coefficient sum is zero.

We use two properties of $L_s$. First, $L_s(1)\ge0$. On $r$-subsets of an $(r+M)$-set, consider all matchings consisting of $r$ disjoint pairs. For each matching form the indicator vector of the $r$-subsets that select one vertex from each pair. Sum the outer products of these vectors and divide by the number of matchings selected by any fixed $r$-subset $S$. This number is positive and independent of $S$. Conditional on selecting $S$, the matching pairs each element of $S$ with a distinct uniformly assigned element of its complement. For a second set $U$ at distance $a$, the matching selects $U$ precisely when it matches $S\setminus U$ onto $U\setminus S$. This has probability $1/\binom Ma$. Thus the resulting positive semidefinite matrix has eigenvalues $L_s(1)$.

Second, put $b=r-s+1$. Then
$$
 L_s(z)=\frac{(1+z)^{r-s}}{\binom Ms}[u^s]
                 (1+u)^{M+b}(1+(1+z)u)^{-b}.
 \tag{4}
$$
To see this, put $a=j+h$ in the sum defining $L_s(z)$. The binomial ratio satisfies
$$
 \binom Ms\binom sh\binom{M-s}{j}\Big/\binom M{j+h}
      =\binom{j+h}{h}\binom{M-j-h}{s-h}.
$$
After extracting $[u^s]$, the sum over $h$ is the series
$$
 (1+u)^{M-j}\sum_{h\ge0}\binom{j+h}{h}
           \left(\frac{-zu}{1+u}\right)^h
       =(1+u)^{M+1}(1+(1+z)u)^{-j-1}.
$$
Multiplying by $\binom{r-s}{j}z^j$ and summing over $j$ proves (4).

Write
$$
 h_s^-=[u^s](1+u)^M\left(\frac{1+u}{1-2u}\right)^b,\qquad
 h_s^+=[u^s](1+u)^M\left(\frac{1+u}{1+2u}\right)^b.
$$
By (4), $L_s(-3)/(-2)^r=(-1)^s h_s^-/(2^s\binom Ms)$. For $s=0$ we have $L_0(1)=2^r$ and the eigenvalue (3) is zero. For odd $s$, $h_s^-\ge0$ and $L_s(1)\ge0$, so (3) is positive.

For even $s\ge4$ we prove $h_s^-\le2^s\binom Ms$. Put $g_i=[u^i]((1+u)/(1-2u))^b$. It suffices to show $g_i\le\binom{M-s+i}{i}$ for $0\le i\le s$. Indeed, multiplication by $\binom M{s-i}$ and summation then yield the bound by $\binom M{s-i}\binom{M-s+i}i=\binom Ms\binom si$.

For $s\ge6$, compare $(1+u)/(1-2u)$ coefficientwise with $(1-2u)^{-3/2}$. Both constant terms are $1$. For $i\ge1$ the first coefficient is $3\cdot 2^{i-1}$, and the second is $2^i(3/2)_i/i!$ with rising factorial $(c)_i=c(c+1)\cdots(c+i-1)$. The latter dominates because $(3/2)_i/i!\ge3/2$. Taking the $b$th power gives $g_i\le(3b)(3b+2)\cdots(3b+2i-2)/i!$. This is at most $\binom{M-s+i}{i}$ if $M\ge3b+s+i-2$, by comparing each factor. For $i\le s$ this follows from $M\ge3r-s+1$, which holds for $s\ge6$. For $s=4$, we have $M\ge3b+4$. At $i=0,1,2,3,4$ the differences $i!(\binom{3b+i}{i}-g_i)$, obtained by expanding $(1+u)^b(1-2u)^{-b}$, are
$$
 0,\quad 1,\quad 6b+2,\quad 27b^2+15b+6,\quad 108b^3+72b^2+60b+24 .
$$
This gives the bound for $s=4$ as well.

For $s=2$, $b=r-1$ and expansion to degree two gives
$$
 4\binom M2-h_2^-=\tfrac32(M+b)(M-3b-1),\qquad
 h_2^+=\tfrac12\big((M-b)^2-M+3b\big).
$$
If $t\ge1$, then $M\ge3k-5\ge3b+1$, so (3) is nonnegative. For $t=0$ it also is nonnegative when $M\ge3b+1$. In the remaining range $3b-2\le M\le3b$, we have $b=k-1\ge2$. The first displayed difference is at least $-18b$ and $h_2^+\ge2(b-1)^2$. By (4), the numerator of (3) over $4\binom M2$ is $4\binom M2-h_2^-+3^k h_2^+$. It is nonnegative because $3^k\cdot 2(b-1)^2\ge18b$ for $k\ge3$.

All eigenvalues of (2) are nonnegative. The certificate in Section 2 gives $A_k\le B$ as claimed.

## 4. Proof of Theorem 2

Use $Z=B I+\sum_{a,d} y_{a,d}D_{a,d}-J$ with the coefficients in the table. Divide each entry in the third column by $32$ and each entry in the fourth column by $3265920$. A blank denotes an absent orbit.

| $a$ | $d$ | $(n,k)=(8,4)$ numerator | $(n,k)=(13,6)$ numerator |
| ---: | ---: | ---: | ---: |
| 0 | 1 | 420 | 459625320 |
| 0 | 3 | 140 | 105498855 |
| 0 | 5 | | 122764950 |
| 1 | 1 | 35 | 55744920 |
| 1 | 3 | 105 | 2845755 |
| 1 | 5 | | -3119490 |
| 2 | 1 | 70 | -5811300 |
| 2 | 3 | | 6558255 |
| 3 | 1 | 35 | 9390612 |
| 3 | 3 | | 7068699 |
| 4 | 1 | | 5691840 |
| 5 | 1 | | 6248000 |

Substitute these numbers in
$$
 B\big(1-3^k\mathbf 1_{\{t=s=0\}}\big)+\sum_{a,d}y_{a,d}\lambda_{a,d}(t,s).
 \tag{5}
$$
For $(8,4)$ there are 15 entries indexed by $(t,s)$, of which eight are zero and the others are at least $1575/16$. For $(13,6)$ there are 28 entries, of which thirteen are zero and the others are at least $31834/105$. These finite calculations are specified by (1), (5) and the displayed rational coefficients. They certify $A_4\le70$ at eight qubits and $A_6\le1716$ at thirteen qubits.

For $n\ge m\ge k$, each weight-$k$ expectation in the original state enters exactly $\binom{n-k}{m-k}$ of the $m$-site marginal sector lengths. Thus a bound $\binom mk$ on all $m$-qubit states gives $\binom nm\binom mk/\binom{n-k}{m-k}=\binom nk$ on all $n$-qubit states. The pure product state attains the upper bounds.

For the lower bound at order four, take the published six-qubit state with sector generating polynomial $1+45x^4+18x^6$ and tensor with one pure product qubit. The fourth sector is $45>\binom74=35$. This proves $n_0(4)=8$. [Serrano-Ensástiga et al., Eq. (135)][SGM].

## Verification

The general theorem has a written proof. Independent AI review and exact rational checks cover the finite certificates. OpenAI Codex (GPT-6) assisted with the proof, exposition, search and checks. A separate Codex session independently reviewed the argument and ran separate checks. Human expert review and Lean kernel verification are pending. [Replay instructions](REPLAY.md).

## References

1. Nikolai Wyderka and Otfried Gühne, *Characterizing quantum states via sector lengths*, J. Phys. A **53** (2020), 345302. [Preprint, v3][WG].
2. Eric R. Anschuetz, Chi-Fang Chen, Bobak T. Kiani and Robbie King, *Strongly Interacting Fermions Are Nontrivial yet Nonglassy*, Phys. Rev. Lett. **135** (2025), 030602. [Published supplement][ACKKS].
3. Eduardo Serrano-Ensástiga, Olivier Giraud and John Martin, *Multiqubit monogamy relations beyond shadow inequalities*, Phys. Rev. A **113** (2026), 012415. [Preprint, v2][SGM].
4. Hannu Tarnanen, Matti J. Aaltonen and Jean-Marie Goethals, *On the nonbinary Johnson scheme*, European J. Combin. **6** (1985), 279–285. [Journal article][TAG].
5. Eiichi Bannai, Hirotake Kurihara, Da Zhao and Yan Zhu, *Bivariate $Q$-polynomial structures for the nonbinary Johnson scheme and the association scheme obtained from attenuated spaces*, J. Algebra **657** (2024), 421–455. [Preprint][BKZZ].

[WG]: https://arxiv.org/abs/1905.06928v3
[ACKKS]: https://journals.aps.org/prl/supplemental/10.1103/cbqf-d24r/supp.pdf
[SGM]: https://arxiv.org/html/2507.12680v2
[TAG]: https://doi.org/10.1016/S0195-6698(85)80039-1
[BKZZ]: https://arxiv.org/html/2403.05169
