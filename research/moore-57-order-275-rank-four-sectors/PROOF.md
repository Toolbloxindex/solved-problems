# Rank-Four Rotating SmallGroup(275,3) Actions on the Degree-57 Moore Graph Force Mixed Rows into im(C−2I) and Restrict Chart Degrees When Quartics Are Absent

**Theorem.** Let a simple undirected strongly regular graph with parameters $(3250,57,0,1)$ admit a faithful action of $G=\operatorname{SmallGroup}(275,3)=C_5\times(C_{11}\rtimes C_5)$ rotating the pentagon fixed by the order-11 subgroup $K$. Write $z$ for a generator of the central $C_5$. Choose the fixed-point-free complement $t$ that advances the pentagon by one edge, and the leaf base for which the leaf edges have labels $t^{\pm2}$. Let $B=C-2I$ over $\mathbf F_5$, with $C$ the compressed moving block and $V$ the mixed block. Assume $\operatorname{rank} B=4$.

1. Every row of $V$, regarded as a column, belongs to $\operatorname{im}B$. One of the eight compressed rank-four matrices left by the matched-row cap is impossible, irrespective of the degrees of the leaf charts.
2. If all ten central leaf charts have degree at most three, either exactly **five** are nonaffine and all five are quadratic, or **at least eight** are nonaffine and at least six are cubic. In the five-quadratic case, one stabilized matching edge requires the displacement-85 profile. With two matching edges, the new inverse-form test leaves precisely the two endpoints of one matching edge as candidates for the displacement-85 class, with the edge determined by the matrix and the squared quadratic coefficients. The displacement-125 profile passes this test in the two-edge case.

## Source and scope

Yawara Ishida, order-275 tracker and problem context. Tomás Correia, statement author for this result. These are necessary conditions. Rank three, the remaining rank-four patterns, the unrestricted action and the existence of the degree-57 Moore graph remain open.

Project provenance, Tomás Correia, 5 December 2026. [Five-nonaffine-chart lower bound](https://doi.org/10.5281/zenodo.24873018) · [Earlier quartic support restriction](https://doi.org/10.5281/zenodo.24874228) · [Matched-row cap](https://doi.org/10.5281/zenodo.24875103). The dated [rotating quotient](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-rank-four-sectors/ORDER275-ROTATING-QUOTIENT.md), [leaf coordinates](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-rank-four-sectors/ORDER275-LEAF-ANCHORS.md) and [Stage 13 rank cut](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-rank-four-sectors/STAGE-13.md) give the compressed input.

## Proof

The fixed-subgraph, order-11 and character inputs come from Ishida v2, Lemma 2.2, Theorem 1.2 and equation (12). The character, quotient, girth and cyclic methods use Mačaj and Širáň, Lemmas 3, 5–6, 11 and 15 and Proposition 8. [Ishida](https://arxiv.org/html/2606.29183v2) · [Mačaj–Širáň](https://doi.org/10.1016/j.laa.2009.07.018)

## Character sectors

Write $H=K\times\langle z\rangle$. The four stabilized far $H$-orbits have representatives $x_i$ fixed by $tz^i$, for $i\in\mathbf F_5^*$. Their internal edges have labels $z^{\pm i}$. The ten regular far $G$-orbits have representatives $w_b$. Define $c_b(s)$ as the central coordinate of the unique leaf neighbor of $w_b$ in phase $s$ based at $t^s y_0$. Let $v_i$ be the transpose of the corresponding row of $V$. Put $\delta=0$ in displacement profile $(125;10,10,10,10)$, and put $\delta$ equal to the class index of displacement 85 in the profile $(50;85,10,10,10)$. The rotating quotient reduction, full ledger and previous mixed cap apply here. [Displacement and compressed identities](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-rank-four-sectors/ORDER275-ROTATING-QUOTIENT.md) · [Leaf coordinates](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-rank-four-sectors/ORDER275-LEAF-ANCHORS.md) · [Matrix coverage and ordinary rank cut](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-rank-four-sectors/data/stage13/REPLAY.md) · [Matched-row cap](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-rank-four-sectors/ORDER275-MATCHED-ROW-CAP.md)

Use a primitive fifth root $\zeta$. For **each** $d\in\mathbf F_5$, consider the $K$-invariant function space with $f(zx)=\zeta f(x)$ and $f(tx)=\zeta^{-d}f(x)$. It has a coordinate for each regular far orbit and for the regular leaf orbit. A stabilized coordinate is present exactly for $d\ne0$, from $U_d$. The fixed pentagon gives zero. The adjacency operator $A$ has eigenvalues $57,7,-8$. Its $7$-eigenspace character is $(8a_0+a_1-65)/15$. As in the previous sector calculation, its $K$-average is 159 on the identity and 4 on the other elements of the central $C_5$. On classes of $z^a t^r$ with $r\ne0$ it is $-1+5[a=\delta r]$. The nontrivial $z$-character cancels each baseline $-1$ over $a$. The four exceptional terms now contribute $5\sum_{r=1}^4\zeta^{(d-\delta)r}$ to the projection numerator. Thus the $7$-multiplicity is $7$ at $d=\delta$ and $6$ otherwise. The $57$-eigenspace gives zero. For the restriction $F_d$ of $A-7I$ this gives
\[
 \operatorname{rank}F_d=4+[d\ne0]+[d\ne\delta].
\]
[Earlier character computation](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-rank-four-sectors/ORDER275-QUARTIC-CHARTS.md#2-a-character-sector-selected-by-displacement) · [Ishida v2, equation (12)](https://arxiv.org/html/2606.29183v2)

## Leaf and stabilized elimination

Work over $R=\mathbb Z[\zeta]_{(\pi)}$ with $\pi=\zeta-1$. The residue field is $\mathbf F_5$, $5/\pi^4\equiv-1$, and $\overline\pi/\pi\equiv-1$ modulo $\pi$. Use the Hermitian matrix of $F_d$ in the orbit basis normalized by orbit sizes. The moving residue block is $B$. Each entry touching the stabilized coordinate and a regular coordinate is $\sqrt5$ times a sum of roots of unity. This follows by rescaling the row from a regular representative by $\sqrt{275/55}$. Hence such an entry has valuation at least two. The moving-to-stabilized leading vector, divided by $\sqrt5$, is $v_d$ modulo $\pi$. The leaf-to-stabilized entry is $\sqrt5$ times a single root of unity since the leaf has one neighbor in $U_d$.

For $d\ne0$, put $x=\zeta^d+\zeta^{-d}$ and $y=\zeta^{2d}+\zeta^{-2d}$. The stabilized diagonal is $x-7$ and the leaf diagonal is $y-7$. Since $x+y=-1$ and $xy=-1$, their two-by-two principal determinant is exactly
\[
 (x-7)(y-7)-5=50.
\]
The pivot $x-7$ has valuation two, with $(x-7)/\pi^2\equiv d^2$. Eliminate it first. All remaining entries stay in $R$ and the moving residue stays $B$. The new leaf diagonal is $50/(x-7)$ of valuation six. The correction to the moving-to-leaf column at order two is **$+d^{-2}v_d$**, because the product of the two unscaled $\sqrt5$ entries gives $5$ with $5/\pi^4\equiv-1$. For $d=0$ there is no stabilized pivot and the leaf diagonal is $-5$ of valuation four. Call the resulting matrix $H_d$. It has rank $4+[d\ne\delta]$ in both cases.

Use the same lifted moving basis for all $d$, adapted to $W=\ker B$. In that basis take the Schur complement $T_d$ of the moving four-by-four unit block $D_d$ of $H_d$. Its rank is at most one, and $T_\delta=0$. Its entries have valuation at least one. The residue of $T_d/\pi$ is alternating because $T_d$ is Hermitian and conjugation negates $\pi$ at first order. Rank at most one forces this alternating matrix to vanish. In the leaf column, the original order-one term is $-q$ with $q_b=[s^4]c_b(s)$, from $\sum_s(c_b(s)-ds)=-q_b$ in $\mathbf F_5$. The moving elimination changes the order-one term on $W$ by zero. Thus $q$ annihilates $W$, so $q\in\operatorname{im}B$.

For a vector $u\in\operatorname{im}B$ define $Q(u)=u^T w$ for any $Bw=u$. Symmetry makes this independent of $w$. The unit block calculates the same value in the adapted basis. The diagonal of $T_d/\pi^2$ at the leaf is $Q(q)$ modulo $\pi$, since the original leaf diagonal has valuation at least four and conjugation negates the first-order leaf coupling. This value is independent of $d$ and is zero since $T_\delta=0$. The residue of $T_d/\pi^2$ is symmetric of rank at most one with zero leaf diagonal. Its entire leaf column is zero, by the two-by-two principal minors.

## All five sectors constrain the mixed rows

The raw moving-to-leaf entry is $g_b(d)=\sum_s\zeta^{c_b(s)-ds}$. Its first coefficient is independent of $d$. Its second-order coefficient after subtracting the first-order term is affine in $d$ over $\mathbf F_5$. In the binomial expansion, the quadratic term in $d$ is proportional to $\sum_s s^2=0$ in $\mathbf F_5$. Choosing integer representatives for $c_b(s)$ and $d$ changes no root of unity. If the order-one coefficient changes by a multiple of five, it has no effect at order two. The moving entries before eliminating the stabilized pivot are sums over labels of $\zeta^{v-dr}$ plus the diagonal subtraction of 7. Their order-one coefficients are affine in $d$. The stabilized elimination changes these only at order two or higher. In computing the order-two leaf column on $W$, the moving elimination multiplies the first-order moving coupling by the constant residue of $D_d^{-1}$ and the $d$-independent first-order leaf coupling. Consequently the second-order leaf column on $W$ is
\[
 R_0+dR_1+[d\ne0]d^{-2}v_d|_W
\]
with covectors $R_0,R_1$ independent of $d$. Here the last term is absent at zero. This whole column is zero for all five sectors. The $d=0$ equation gives $R_0=0$. For $d\ne0$, division by $d$ and $d^{-3}=d$ give
\[
 d v_d|_W=-R_1.
\]
In particular $d v_d-e v_e\in\operatorname{im}B$ for every $d,e\ne0$. This restriction uses the rank-one remainder in the nonselected sectors and allows arbitrary chart degrees.

The rank test and the matched-row cap leave eight rank-four compressed matrices, with zero, three and five at matching sizes zero, one and two. Under the normalization of the compressed ledger the row indices are $(1,j,4,5-j)$ for $j=2,3$, after choosing $z$ to make the first index one. Line 31 of `all-1.txt` violates $v_1-4v_4\in\operatorname{im}B$ for both labelings. The row functional $(1,0,0,0,0,0,1,4,0,0)$ vanishes on all columns of its $B$, and takes value two on this target. The remaining seven matrices all have $v_i\in\operatorname{im}B$ individually. Column relabelings preserve the statement. [Independent matrix checks](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-rank-four-sectors/data/stage19/degree-three-replay.txt) · [Lean witness](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-rank-four-sectors/code/Stage19Sectors.lean)

## No quartic charts

Write $c_b(s)=a_b s^3+p_b s^2+l_b s+e_b$. Then
\[
  m_b(d)=-\sum_s(c_b(s)-ds)^2=p_b^2+2a_b(l_b-d).
\]
The moving-to-leaf entry starts at order two, with coefficient $-m_b(d)/2$. The moving elimination therefore contributes zero to the order-two column on $W$. Write $a=(a_b)_b$ and $m=m(0)$. The vanishing leaf columns show $m\in\operatorname{im}B$. Since all $v_d$ are in the image, the $d=1$ equation shows $a\in\operatorname{im}B$ as well.

The full zero matrix $T_\delta$ gives an additional condition at order **four**. Before eliminating the moving block, the leaf coupling at order two is $-m(0)/2$ for $\delta=0$ and $-(m(\delta)-2\delta^{-2}v_\delta)/2$ for $\delta\ne0$. Conjugation preserves this even-order coefficient. The unit moving-block elimination subtracts its inverse form from the coefficient of the leaf diagonal at order four. The latter coefficient is one at $\delta=0$, from $-5/\pi^4$, and zero otherwise, from valuation six. The resulting equation is
\[
 Q(m)=4\quad(\delta=0),\qquad
 Q(m-2\delta a-2\delta^2v_\delta)=0\quad(\delta\ne0).
\]
These are tests for the actual displacement profile.

### Exact finite restriction on degrees

For each retained matrix, enumerate the $625^2$ ordered pairs $(a,m)$ in $\operatorname{im}B\times\operatorname{im}B$. A cubic chart can be rephased to have $p_b=0$, so $a_b\ne0$ fixes its remaining linear coefficient as $m_b/(2a_b)$. If $a_b=0$ then $m_b$ is a square. Nonzero squares give a quadratic chart whose linear term can be removed by rephasing. The remaining coordinates are affine. These rephasings preserve $a$ and $m$. In the all-degree-at-most-two case the vector $p$ must satisfy $Bp=0$. This follows by summing central endpoint coordinates from each regular far representative into each target leaf phase. In the coefficient of the square of that phase, ordinary moving neighbors contribute $Cp$, and the direct and two leaf-intermediate terms contribute $3p$. Stabilized neighbors give affine terms. Thus $(C+3I)p=Bp=0$. Test every square root of $m$ in this case.

For each step $h=1,2$ the multiset of normalized leaf differences $(c_b(s+h)-c_b(s))/h$ contains ten of each residue across all moving charts. The affine charts contribute five copies at their slope in both steps. Sum the nonaffine contributions and test equality of the two histograms, with each bin at most ten and divisible by five. These conditions are equivalent to completing the central derivative histograms with some affine slopes. All solutions have at least five nonaffine charts by the earlier chart bound. The last test uses the order-four equation for $\delta=0,1,2,3,4$ and the previously proved diagonal cap in the displacement-125 profile. [Two-step derivative identity](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-rank-four-sectors/ORDER275-QUARTIC-CHARTS.md#1-inputs-and-central-derivative-identity) · [Five-chart bound](https://doi.org/10.5281/zenodo.24873018) · [Displacement-125 diagonal cap](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-rank-four-sectors/STAGE-13.md#fourier-and-degree-cuts)

The union of the surviving pairs of (cubic count, quadratic count) is
\[
 (0,5),\ (6,3),\ (7,3),\ (8,0),\ (8,1),\ (8,2),\ (9,0),\ (9,1),\ (10,0).
\]
When $(a,m)$ gives $(0,5)$ there are two moment vectors per matrix. The five nonzero entries of each moment vector are equal. For the one-edge matrices both have $Q(m)=0$ and so exclude the displacement-125 profile. For the two-edge matrices both have $Q(m)=4$. For each of these latter vectors the four nonzero-$\delta$ inverse forms are zero on exactly the two endpoints of one edge, and four at the other two endpoints. The same norm pattern was checked on all 4,800 indexed five-quadratic placements from Stage 18. The central derivative and orbit-matrix tests do not establish that the remaining profiles lift. [Per-matrix results](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-rank-four-sectors/data/stage19/degree-three.txt) · [Five-quadratic join](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-rank-four-sectors/data/stage19/five-quadratic.txt)

## Credits and license

OpenAI Codex (GPT-6) derived the proof, implemented the exact tests and wrote the result on 5 December 2026 UTC. A separate OpenAI Codex (GPT-6) session independently reviewed it and wrote a third checker. OpenAI Codex prepared this edition. Tomás Correia takes responsibility for the content as published.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); Lean code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
