# A Rank-Three Cubic Coefficient Congruence and Leaf-Degree Bounds for Rotating SmallGroup(275,3) Actions on the Degree-57 Moore Graph

**Theorem.** Let a simple undirected strongly regular graph with parameters $(3250,57,0,1)$ admit a faithful action of $G=\operatorname{SmallGroup}(275,3)=C_5\times(C_{11}\rtimes C_5)$ rotating the pentagon fixed by its order-11 subgroup. Choose the fixed-point-free complement $t$ that advances the pentagon by one edge, and use the leaf base for which the leaf edges have labels $t^{\pm2}$. Let $B=C-2I$ over $\mathbf F_5$, with $C$ the compressed moving block. For $i\in\mathbf F_5^*$ let $v_i$ be the transpose of the stabilized mixed row indexed by the class $tz^i$, where $z$ generates the central $C_5$.

Suppose all ten central leaf charts have degree at most three. If $B$ has rank three, their vector $a$ of cubic coefficients satisfies

$$
 a-\sum_{i\ne0} i v_i\ \in\ \operatorname{im}B.
$$

In particular, at rank three with two stabilized matching edges, at least eight charts are nonaffine and at least four are cubic. If exactly four are cubic, the other six are quadratic. At every eligible rank and matching size, the number of nonaffine charts is either five or at least eight. With a nonempty stabilized matching and exactly five nonaffine charts, all five are quadratic. With two matching edges, the exactly-five case has rank four even without a degree assumption, by the prior exclusion of quartic support one through five.

## Source and scope

Yawara Ishida, order-275 tracker and problem context. Tomás Correia, statement author for this result. These are necessary conditions. Coherent lifts, the unrestricted order-275 action and the existence of the degree-57 Moore graph remain open.

Project provenance, Tomás Correia, 5 December 2026. [Five-nonaffine-chart lower bound](https://doi.org/10.5281/zenodo.24873018) · [Quartic support restriction](https://doi.org/10.5281/zenodo.24874228) · [Matched-row cap](https://doi.org/10.5281/zenodo.24875103) · [Rank-four sectors and degree bounds](https://doi.org/10.5281/zenodo.24876052). The dated [rotating quotient](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-rank-three-cubic-coset/ORDER275-ROTATING-QUOTIENT.md), [leaf coordinates](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-rank-three-cubic-coset/ORDER275-LEAF-ANCHORS.md) and [Stage 13 rank cut](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-rank-three-cubic-coset/STAGE-13.md) give the compressed input.

## Proof

The fixed-subgraph, order-11 displacement and ordinary-character inputs use Ishida v2, Lemma 2.2, Theorem 1.2 and equation (12). The character, quotient, girth and cyclic inputs use Mačaj and Širáň, Lemmas 3, 5–6, 11 and 15 and Proposition 8. [Ishida](https://arxiv.org/html/2606.29183v2) · [Mačaj–Širáň](https://doi.org/10.1016/j.laa.2009.07.018)

Write $c_b(s)$ for the central coordinate of the unique leaf neighbor of the regular representative $w_b$ in phase $s$. The four stabilized far orbits have representatives fixed by $tz^i$, with $i\in\mathbf F_5^*$. Edges among these stabilized orbits form the matching. [Rotating quotient](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-rank-three-cubic-coset/ORDER275-ROTATING-QUOTIENT.md) · [Leaf coordinates](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-rank-three-cubic-coset/ORDER275-LEAF-ANCHORS.md)

### The ordinary Fourier block

Use the cyclic order-55 subgroup $H=C_{11}\times\langle z\rangle$. For regular moving orbits $j,b$, write $e_{jb}(r)$ for the number of neighbors of a chosen representative $w_j$ in $Ht^r w_b$, and set $E_r=(e_{jb}(r))$. Thus $E_{-r}=E_r^\top$ and $\sum_r E_r=C$. The far quotient by $H$ has a nontrivial $t$-character block $\sum_r E_r\zeta^r$ for a primitive fifth root $\zeta$. Its spectrum is $7^6,(-8)^4$ by the rotating quotient identities and phase trace. Hence $F=\sum_r E_r\zeta^r-7I$ has rank four and is Hermitian. [Far quotient and Fourier calculation](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-rank-three-cubic-coset/STAGE-13.md#fourier-and-degree-cuts)

Work in $\mathbb Z[\zeta]_{(\pi)}$ with $\pi=\zeta-1$. Its residue field is $\mathbf F_5$, $5$ has valuation four, and conjugation sends $\pi$ to $-\pi$ modulo $\pi^2$. The residue of $F$ is $B$. Define $W=\ker B$, and write $M_1=\sum_r r E_r$ and $M_2=\sum_r r^2 E_r$ over the residue field. The first is skew-symmetric and the second is symmetric. The first-order coefficient of $F$ is $M_1$. Its second-order coefficient is $(M_2-M_1)/2$.

Assume $\operatorname{rank}B=3$. Take the Schur complement of a three-dimensional unit block in a lifted basis adapted to $W$. Its rank is at most one. Its first-order residue is alternating and so vanishes. In particular $M_1 W\subseteq W^\perp=\operatorname{im}B$. The second-order Schur residue is a symmetric form $S$ of rank at most one on $W$. If $x,y\in W$ and $B w=M_1 y$, the Schur formula gives

$$
 S(x,y)=\tfrac12 x^\top M_2 y-x^\top M_1 w.
$$

The $M_1$ term in the uncorrected second-order coefficient vanishes on $W\times W$. In adapted coordinates the unit block solves for the component of $w$ off $W$. Adding an element of $W$ to $w$ leaves the displayed value unchanged because $M_1 W\subseteq W^\perp$.

### The central leaf sum

Write the central leaf chart on orbit $b$ as $c_b(s)=a_b s^3+p_b s^2+l_b s+e_b$. Put $L=\sum_{i\ne0} i v_i$. From each regular representative, the direct edges and two-step paths into each leaf phase $s$ cover its 55 vertices once. The sum of their central coordinates is zero in $\mathbf F_5$. A regular neighbor in phase $r$ contributes its label's central coordinate plus $c_b(s-r)$. The direct leaf and the two leaf intermediates contribute $c_j(s)+c_j(s-2)+c_j(s+2)$. A neighbor in stabilized row $i$ contributes $is$ plus a constant. Comparing the coefficients of $s^3,s^2,s$ gives

$$
 Ba=0,\qquad Bp=3M_1 a,\qquad Bl-2M_1p+3M_2a+4a+L=0.
$$

Here $C+3I=B$ over $\mathbf F_5$. The term $4a$ comes from $3(2^2+(-2)^2)a$. If $Bw=M_1a$, then $p-3w\in W$. Apply $x^\top$ for any $x\in W$ to the last coefficient equation. The terms involving $M_1$ and $M_2$ combine to $6S(x,a)=S(x,a)$ over $\mathbf F_5$. Thus

$$
 S(x,a)=-x^\top(4a+L)=x^\top(a-L).
$$

### The diagonal of the cubic column

Let $m_b=-\sum_s c_b(s)^2$. More generally $-\sum_s(c_b(s)-is)^2=m_b-2i a_b$ for every $i\in\mathbf F_5$. Sum the squares of the central endpoints from the stabilized representative in row $i$ into a fixed leaf phase. The direct path, the paths via the two adjacent leaves and the paths via the two internal stabilized neighbors contribute one of each central value. A matched partner contributes another one of each central value. Each mixed label to orbit $b$ contributes five terms of the form $\text{constant}+c_b(u)-iu$ as $u$ runs over $\mathbf F_5$. The sum of $c_b(u)-iu$ is zero, so the sum of those five squares is $-(m_b-2i a_b)$. Uniformity of the endpoints gives $v_i^\top m=2i\,v_i^\top a$.

Use the selected sector's second-moment test. Write $\delta=0$ for displacement profile 125, or $\delta\in\mathbf F_5^*$ for the index of the displacement-85 class. Then $m\in\operatorname{im}B$ if $\delta=0$, and $m-2\delta a-2\delta^2v_\delta\in\operatorname{im}B$ otherwise. The compressed identities give $V B=0$ and $V V^\top=0$ over $\mathbf F_5$. Applying $v_i^\top$ to the selected-sector condition and comparing with the stabilized sum yields $(i-\delta)v_i^\top a=0$. [Selected-sector second moment](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-rank-three-cubic-coset/ORDER275-QUARTIC-CHARTS.md#a-second-moment-cut-when-q0) · [Compressed identities](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-rank-three-cubic-coset/ORDER275-ROTATING-QUOTIENT.md#compressed-orbit-matrix-test)

The 56 rank-three matrices retained after imposing the matched-row cap have the following property. Either all four mixed rows lie in $\operatorname{im}B$ or all four have nonzero classes in one common line modulo $\operatorname{im}B$. The two exact checks verify this directly by ranks or by sizes of explicit spans. When the rows lie in the image, $a\in W$ implies $Va=0$. In the second case any of the at least three indices $i\ne\delta$ supplies a nonzero representative of the line, so again $Va=0$.

The first leaf differences $c_b(s+1)-c_b(s)$ have leading term $3a_b s^2$. Their squared sum over $s$ equals $-9a_b^2=a_b^2$ in $\mathbf F_5$. The two-step leaf identity gives ten appearances of every residue across the ten moving charts. Consequently $a^\top a=0$. Since $Va=0$ also gives $a^\top L=0$, it follows that $S(a,a)=0$. In a symmetric form of rank at most one the minor on $x,a$ then reads $-S(x,a)^2=0$. Thus $a-L$ annihilates $W$, proving the claimed coset. [Leaf difference identity](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-rank-three-cubic-coset/ORDER275-QUARTIC-CHARTS.md#1-inputs-and-central-derivative-identity)

### Exact chart-degree consequences

The earlier complete quotient ledger has 134 compressed matrices. The rank bound and matched-row cap leave **45, 7 and 4** rank-three matrices at matching sizes zero, one and two. Eight rank-four matrices remain before the Stage 19 mixed-row test. Each matrix is tested with both possible stabilized index orders, $(1,2,4,3)$ and $(1,3,4,2)$. For each order take the 125 elements of $L+\operatorname{im}B$ for $a$. For each displacement profile the second-moment test gives 125 candidates for $m$ at each $a$. Profile 125 also requires the prior diagonal cap.

A cubic chart can be rephased to have $p_b=0$. Its remaining linear coefficient is then $m_b/(2a_b)$. A noncubic coordinate must have $m_b$ equal to a square. Nonzero squares give a quadratic chart, whose linear coefficient can be removed by rephasing. The remaining affine charts can complete the step-one and step-two central derivative histograms exactly when the two remaining histograms agree with counts divisible by five and at most ten in each bin. With no cubic coordinates, retain the previous necessary condition that some square root $p$ of $m$ satisfies $Bp=0$. The established five-chart lower bound applies throughout. [Moment and histogram tests](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-rank-three-cubic-coset/ORDER275-RANK-FOUR-SECTORS.md#no-quartic-charts)

With two matching edges the rank-three pairs (cubic count, quadratic count) that pass this relaxation are

$$
 (4,6),\ (7,2),\ (8,0),\ (8,1),\ (8,2),\ (9,0),\ (9,1),\ (10,0).
$$

With one edge the rank-three pairs are $(0,5)$, $(4,5)$, $(6,4)$, $(7,2)$, $(8,0)$, $(8,1)$, $(8,2)$, $(9,1)$ and $(10,0)$. With no edge the rank-three scan has no total of six or seven. The rank-four scan of Stage 19 gives the corresponding exclusions at rank four. With two edges the matched-row cap excludes quartic supports one through five, so exactly five nonaffine charts implies the degree hypothesis there. The previously retained 28,640 indexed rank-three exactly-five placements with two edges have 160 indexed cubic vectors. Each of the 160 fails the coset test. [Full moment table](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-rank-three-cubic-coset/data/stage20/coset-scan.txt) · [Placement replay](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-rank-three-cubic-coset/data/stage20/rejected-placements.txt) · [Rank-four degree list](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-rank-three-cubic-coset/ORDER275-RANK-FOUR-SECTORS.md#exact-finite-restriction-on-degrees) · [Quartic-support bound](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-rank-three-cubic-coset/ORDER275-MATCHED-ROW-CAP.md#quartic-support)

## Credits and license

OpenAI Codex (GPT-6) derived the proof, implemented the exact tests and wrote the result on 5 December 2026 UTC. A separate OpenAI Codex (GPT-6) session independently reviewed it and wrote a third checker. OpenAI Codex prepared this edition. Tomás Correia takes responsibility for the content as published.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); Lean code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
