# Exactly Four Nonaffine Central Leaf Charts Force an Empty Stabilized Matching in a Faithful SmallGroup(275,3) Action on an srg(3250,57,0,1) Rotating the C11-Fixed Pentagon

**Theorem.** Let a simple undirected strongly regular graph with parameters $(3250,57,0,1)$ admit a faithful action of $G=C_5\times(C_{11}\rtimes C_5)=\operatorname{SmallGroup}(275,3)$ rotating the pentagon fixed by its order-11 subgroup. Use the [rotating quotient](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-four-chart-matching/ORDER275-ROTATING-QUOTIENT.md) and [central leaf charts](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-four-chart-matching/ORDER275-NONAFFINE-CHARTS.md). If exactly four of the ten regular far orbits have nonaffine central leaf charts, then the stabilized matching $X$ is empty. In particular, using the project's [earlier four-chart bound](https://doi.org/10.5281/zenodo.24868573), a nonempty $X$ requires at least five nonaffine central leaf charts. The case of exactly four with $X=0$, the group-action problem, and the existence of the graph remain unresolved.

## Source and scope

Yawara Ishida, order-275 tracker and problem context. Tomás Correia, statement author for this result. The four-chart case with an empty matching, the unrestricted rotating action, and the existence of the degree-57 Moore graph remain open.

## Proof

## 1. Notation and shape of the four-chart case

Write $Z=\langle z\rangle$ for the central factor, $K=C_{11}$ and $H=ZK$. Let $t$ be the fixed-point-free representative that rotates the pentagon by one edge, and use the leaf phases $L_s=Ht^s y_0$ for $s\in\mathbf F_5$. The matching between leaf phases separated by two is given by the exact internal pair $t^{\pm2}$, so the two steps preserve the $H$ coordinates in these charts ([leaf-pair result](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-four-chart-matching/ORDER275-LEAF-ANCHORS.md#1-a-leaf-difference-sum-fixes-the-class)). Take the representative $x_i$ of the stabilized row $U_i$ fixed by $tz^i$, for $i\in\mathbf F_5^*$. Its central leaf chart can be taken as $is$. A regular far orbit $j$ has representative $w_j$ and central chart $c_j(s)$. Let $p_{jk}(r)$ count neighbors of $w_j$ in $Ht^r w_k$, so $p_{kj}(-r)=p_{jk}(r)$, $C_{jk}=\sum_r p_{jk}(r)$, and $V_{ij}$ counts neighbors in $U_i$ of $w_j$. The neighbors of $x_i$ in each of the five $H$ rows of regular orbit $j$ also number $V_{ij}$.

The first- and second-difference central histograms of the ten charts each contain ten at each residue (for the second histogram write the bins using half the difference). This is the [central derivative restriction](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-four-chart-matching/ORDER275-NONAFFINE-CHARTS.md#central-derivative-restriction). To replay exactly four nonaffine charts, enumerate all $5^4$ charts with constant at zero set to zero and group the nonaffine charts by their two histograms (71 pairs). For each multiset of four histogram pairs the two aggregate histograms must coincide, with entries in $\{0,5,10\}$, and they fix the six affine slope multiplicities. The [direct chart enumeration](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-four-chart-matching/code/stage14_charts.py) verifies five profiles: for each $d\in\mathbf F_5$, the affine slopes comprise every residue once and $d$ a second time. Each of the four histogram pairs has a unique chart up to cyclic rephasing and a constant. The four charts are $s\mapsto a s^3+d s$, $a=1,2,3,4$, after independent rephasings of the regular representatives. Such rephasings do not change $C,V$, and they are allowed in the full phase blocks. Additive chart constants will not affect the ensuing tests.

Write $a$ for the vector of cubic coefficients, zero on the six affine charts; $b$ for the vector of linear coefficients minus $d$, zero on all four cubic charts as well as the two affine charts of slope $d$. Let $w$ be the indicator vector of those two affine columns. Write $\iota$ for the vector of the four row indices, and $e_d$ for the coordinate vector of $U_d$ if $d\ne0$ and the zero vector if $d=0$. Use $B=C-2I$ over $\mathbf F_5$, and set
\[
 M_{jk}=\sum_r r p_{jk}(r),\qquad S_{jk}=\sum_r r^2p_{jk}(r)\qquad(\bmod 5).
\]

## 2. Central endpoints and the ramified-rank cut

From any far vertex there are 55 endpoints in each $L_s$, counted by a direct edge or a two-step path, with every endpoint counted once. In central coordinates this means eleven endpoints per residue. From $w_j$ the direct path and the two paths through leaves contribute $c_j(s)$ and $c_j(s\pm2)$. A neighbor $h t^r w_k$ contributes $h_Z+c_k(s-r)$; a neighbor $h x_i$ contributes $h_Z+is$. These account for all paths. Summing the central coordinates gives the zero function of $s$ over $\mathbf F_5$. Compare coefficients in the reduced polynomial of degree at most four (here at most three). The coefficients of $s^3,s^2,s$ give respectively
\[
 B a=0,\qquad M a=0,\qquad B b+3 S a-a+V^\top(\iota-d\mathbf1)=0. \tag{1}
\]
For the last equation the two leaf shifts give the second-moment term $3(2^2+(-2)^2)a=24a=-a$, and $(C+3I)\mathbf1=-V^\top\mathbf1$ modulo 5. All unspecified edge-label central offsets are constants and disappear.

From $x_i$ the direct path, two paths through $U_i$ internally, and two paths through leaves have central coordinates $is+\{0,\pm i,\pm2i\}$. A stabilized matching partner contributes one per residue, because its cross block has central shift $i-j\ne0$ per phase. For a mixed label from $x_i$ into $H w_k$, its orbit under $tz^i$ gives five paths with coordinates $v+ir+c_k(s-r)$, where $v$ is its central coordinate. Put $u=s-r$. Apart from an additive constant these are $a_k u^3+(d-i)u$ for a cubic chart, or a linear function for an affine chart. Over $\mathbf F_5$ the sum of squares of the five values for a cubic chart is $-2a_k(d-i)$ (only the exponent 4 term survives); the sum of squares for an affine chart is zero. Both assertions are independent of the additive constant since the unshifted functions sum to zero. Thus uniformity implies
\[
 (i-d)(Va)_i=0\quad\text{for all }i\ne0. \tag{2}
\]
In particular $a^\top V^\top(\iota-d\mathbf1)=0$. Also $a^\top a=1^2+2^2+3^2+4^2=0$ modulo 5, so (1) gives $a^\top S a=0$.

**Rank step.** For the rotation Fourier matrix let $E_{jk}=\sum_r p_{jk}(r)\zeta^r$ at a primitive fifth root $\zeta$. By [Stage 13](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-four-chart-matching/STAGE-13.md), $E-7I$ is Hermitian of rank four over $\mathbf Q(\zeta)$, and reduces to $B$ at $\pi=\zeta-1$. The retained compressed matrices have $r=\operatorname{rank}B$ equal to three or four. We claim $S a\in\operatorname{im} B$.

Work in $\mathbb Z[\zeta]_{(\pi)}$, with residue field $\mathbf F_5$. The relation $\Phi_5(1+\pi)=0$ gives $5\in(\pi^4)$, and $\overline\pi/\pi\equiv-1\pmod\pi$. Lift an $\mathbf F_5$ basis adapted to the radical $\ker B$ by integers. In this basis the Hermitian matrix $F=E-7I$ has an invertible $r\times r$ block $A$, off-diagonal block $R$, and lower block $L$; only $A$ is nonzero modulo $\pi$. Its Hermitian Schur complement $G=L-R^*A^{-1}R$ has rank $4-r\le1$ over the fraction field and is divisible by $\pi$. The reduction of $G/\pi$ is skew-symmetric, of rank at most one, hence zero (any nonzero skew entry would give a nonzero principal two-by-two minor). Thus $G/\pi^2$ has symmetric reduction $T$ of rank at most one. All reductions preserve the rank upper bound since the corresponding minors vanish in the domain.

In the radical coordinates $a'$ of $a$, $T a'$ equals the pairing of $\ker B$ with $S a/2$. Indeed the second Taylor coefficient of $F$ is $(S-M)/2$ modulo $\pi$, the first is $M$, and the integer constant term in the radical block is divisible by $5$. Lift $a'$ by integers. The condition $M a=0$ makes $R a'$ divisible by $\pi^2$, so $R^*A^{-1}R a'$ vanishes modulo $\pi^3$. This proves the pairing assertion, including when $r=3$. Now $a'^\top T a'=a^\top S a/2=0$. A symmetric rank-at-most-one matrix over a field has $T v=0$ whenever $v^\top T v=0$ (in rank one, write it as a nonzero scalar times $u u^\top$). Hence $S a$ annihilates $\ker B$, which is the same as membership in $\operatorname{im} B$ since $B$ is symmetric. Equation (1) now yields the phase-independent cut
\[
 a-V^\top(\iota-d\mathbf1)\in \operatorname{im} B. \tag{3}
\]

## 3. Two placement cuts from permutation tallies

For each target phase $s$, subtract $ds$ from the central coordinate of all 55 endpoints; the multiplicity at each residue is still eleven. Now vary $s$ and tally one residue modulo 5. Each path function that is a permutation of $\mathbf F_5$ contributes one, and a constant contributes zero modulo 5. A cubic chart after subtracting $ds$ contributes a shifted nonzero multiple of $s^3$, hence a permutation. An affine chart contributes a permutation except at slope $d$, when it contributes a constant. The same test on $is$ distinguishes $i=d$ from all other stabilized rows. The paths from a regular orbit therefore give
\[
 B(\mathbf1-w)+V^\top(\mathbf1-e_d)=0,
 \quad\text{or equivalently}\quad B w+V^\top e_d=0. \tag{4}
\]
If $d\ne0$, at the stabilized vertex $x_d$ the five endpoints associated with a single mixed label are distributed once per residue, unless it goes into one of the two doubled affine charts, in which case all five land at the same residue. The non-mixed contributions are uniform as above. Consequently the two doubled columns have a number of labels in row $d$ divisible by five:
\[
 (Vw)_d=0\pmod5. \tag{5}
\]
This last test needs no hypothesis about $K$-coordinates.

## 4. Exact finite test and scope

Take all 134 indexed compressed completions in [Stage 13](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-four-chart-matching/data/stage13/REPLAY.md). Recomputed ranks leave 91, of ranks three and four only; all 91 have at least one Stage 13 displacement profile, so this filter does not depend on the Cayley-label choices. Normalize the generator of $Z$ to give index 1 to the first row, then the row order is $(1,2,4,3)$ or $(1,3,4,2)$ because the colors in the canonical key are $\{0,2\}$ and $\{1,3\}$. For each row order and each $d$, enumerate the $10\cdot9\cdot8\cdot7$ placements of the four distinct nonzero cubic coefficients. Test $Ba=0$, (2) and (3). Then enumerate the unordered pair of doubled columns disjoint from the cubic support, and apply (4) and (5). The totals are counts of indexed placements, not isomorphism classes (matrices represented in parentheses).

| Edges in $X$ | Input matrices | Cubic placements | With doubled pair (4) | Also (5) |
|---:|---:|---:|---:|---:|
| 0 | 45 | 4,840 (35) | 1,608 (35) | 968 (35) |
| 1 | 23 | 85 (6) | 0 (0) | 0 (0) |
| 2 | 23 | 760 (22) | 32 (1) | 0 (0) |

The last 32 placements are all at line 1 of `all-2.txt`; in each, the two entries in row $d$ are $0,2$ in that column order. The balance test rejects them. The [primary search](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-four-chart-matching/code/stage14_slots.py) tries placements directly and eliminates vectors modulo the image. The [second implementation](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-four-chart-matching/code/stage14_slot_replay.cpp) enumerates a kernel from free coordinates and explicitly builds the image as a span; it reproduces every per-matrix count through (5). The independent review reproduced these counts and all 32 placements immediately before the final test. See [replay commands and claim limits](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-four-chart-matching/data/stage14/REPLAY.md).


## Credits and license

OpenAI gpt-6.2-sol high via the Responses API produced the derivation, search code, checks and write-up on 5 December 2026 UTC. A separate session of the same model independently reviewed the argument and reproduced the finite checks. OpenAI Codex prepared this edition. Tomás Correia takes responsibility for the content as published.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); Lean code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
