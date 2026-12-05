# Exactly Four Nonaffine Central Leaf Charts Force at Least Two Higher Modes in One Chart and Zero Doubled Slope in a Faithful SmallGroup(275,3) Action Rotating the C11-Fixed Pentagon of an srg(3250,57,0,1)

**Theorem.** Suppose a simple undirected strongly regular graph with parameters $(3250,57,0,1)$ admits a faithful action of $G=\operatorname{SmallGroup}(275,3)=C_5\times(C_{11}\rtimes C_5)$ rotating the pentagon fixed by its order-11 subgroup. Use leaf phases $s\in\mathbf F_5$ indexed by the fixed-point-free complement $t$ that moves the pentagon by one edge, and the leaf base for which the leaf edges have labels $t^{\pm2}$. Let $\mu$ be the order-five multiplier of conjugation by $t$ on $C_{11}$. Suppose exactly four of the ten regular far orbits have a nonaffine $C_5$ leaf chart. In at least one of those four orbits the $C_{11}$ leaf chart has at least two nonzero coefficients among $\mu^{2s},\mu^{3s},\mu^{4s}$ in its expansion over $\mathbf F_{11}$.

In this branch the two affine charts at the doubled slope both have slope zero. Their orbits have no stabilized neighbors, contain two neighbors per vertex internally, have ten to one another and have five to each other moving orbit. Exactly one of the two orbits has a central internal inverse pair. The two inverse pairs have equal nonzero absolute central offset. Their mutual block has central multiplicities zero at 0, two at the two internal offsets, and three at the two other residues.

## Source and scope

Yawara Ishida, order-275 tracker and problem context. Tomás Correia, statement author for this result. The general four-chart branch, actions with more nonaffine charts, the full rotating action and the existence of the degree-57 Moore graph remain open.

## Proof

The theorem excludes the branch where each of the four nonaffine central charts has at most one higher Fourier term in its C11 coordinate. It covers unrelated first Fourier coefficients, all four order-five multipliers and both displacement profiles. Tomás Correia’s [rotating leaf constraints](https://doi.org/10.5281/zenodo.24867715) and [four-chart matching exclusion](https://doi.org/10.5281/zenodo.24869909) are project dependencies dated 5 December 2026.

### Orbit data and doubled slope

Use $H=C_{11}\times C_5$ and identify its coordinates with $\mathbf F_{11}\times\mathbf F_5$. Thus $t$ multiplies the first coordinate by $\mu$ and fixes the second. Write $L_s=Ht^s y_0$. The stabilized representative $x_i$ in $U_i$ is fixed by $tz^i$, with $i\ne0$ and central generator $z$. Its leaf chart is $(\mu^s k_i,is)$, after removing a central constant. A regular far representative $w_j$ has chart $(\kappa_j(s),c_j(s))$. Each pair of vertices in the graph is joined once by an edge or a two-edge path if distinct. Its adjacency matrix satisfies $A^2+A=56I+J$. The rotating quotient and the leaf-pair normalization are the inputs from Stages 10 and 11. [Rotating quotient](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-four-chart-fourier-modes/ORDER275-ROTATING-QUOTIENT.md) · [Leaf constraints](https://doi.org/10.5281/zenodo.24867715)

By Stage 14 the stabilized matching is empty. The central derivative restrictions put the four nonaffine charts in the form $a s^3+ds$ for $a=1,2,3,4$ after rephasing their own representatives. There are two affine charts of slope $d$ and one at each other slope. Translating representatives removes the additive central constants. The compressed data $(V,C)$ give the $4\times 10$ stabilized-to-one-phase degrees and the symmetric $10\times 10$ moving degrees. Stage 14's necessary cuts use $B=C-2I$ over $\mathbf F_5$, the vector $a$ of indexed cubic coefficients, the indicator $w$ of the two doubled columns, and the index vector $\iota$. They require
$$
 Ba=0,\quad (i-d)(Va)_i=0,\quad a-V^\top(\iota-d\mathbf 1)\in\operatorname{im}B,
 \quad Bw+V^\top e_d=0,\quad (Vw)_d=0\text{ if }d\ne0,
$$
where $e_0=0$ and $e_d$ is otherwise the stabilized row indicator. The central endpoint histogram in each stabilized row adds the test described in Stage 14 §4. In the empty matching the five diagonal difference bins are used once each. Grouping by absolute central difference gives capacities $(1,2,2)$. There are five unordered within-column label pairs, since each $V$ row has sum 10 and squared norm 20. This gives equality in the three capacities in any passed row. [Stage 14 theorem and cuts](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-four-chart-fourier-modes/ORDER275-FOUR-CHART-MATCHING.md) · [Stage 14 review](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-four-chart-fourier-modes/REDTEAM-14.md)

Two enumerations of these necessary cuts give exactly 2,936 indexed assignments on 28 compressed matrices, with agreement on the entire assignment set. Every assignment has $d=0$ and doubled columns 0 and 1 in the input indexing. Those two columns have $V_{ij}=0$, $C_{00}=C_{11}=2$, $C_{01}=10$ and $C_{0j}=C_{1j}=5$ for $j\ge2$. The enumerations start from the complete Stage 13 compressed lists. Their counts refer to indexed data. [Cases](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-four-chart-fourier-modes/data/stage15/cases.jsonl) · [Independent replay](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-four-chart-fourier-modes/data/stage15/cases-replay.txt) · [Inherited matrix coverage](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-four-chart-fourier-modes/data/stage13/REPLAY.md)

For a vertex of either doubled orbit, sum its endpoint counts into $L_s$ over all five phases. Every central coordinate occurs 55 times. The 40 neighbors in the eight other regular orbits each give a permutation of the central coordinate as $s$ varies, because their central charts are pure cubics with nonzero coefficient or affine with nonzero slope. Each coordinate therefore occurs three times among the central-constant path functions. The direct leaf and two routes via a leaf contribute three copies of 0. The internal pair contributes its opposite central offsets; the mutual block contributes its central labels. It follows that the internal offsets are nonzero and the mutual block has multiplicities $0,2,2,3,3$ as stated. Reverse labels negate the central coordinate. Comparing the two rows gives equality of the unordered internal offsets. The rotating quotient requires distinct moving central markers of opposite colors. In all 28 matrices at least one color's eligible slots are confined to the doubled columns. In 15 matrices both colors are confined there, which is impossible by the equality of offsets. The other 13 matrices pass this marker-slot test. In them, at least one doubled internal pair must be central. If both pairs were central, they would give the same absolute offset, but the two central marker pairs require different absolute offsets. Thus exactly one doubled internal pair is central. [Exact marker check](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-four-chart-fourier-modes/data/stage15/audit.txt)

### Exact leaf-difference classification

Since $\mu$ has order five, the five functions $1,\mu^s,\ldots,\mu^{4s}$ are a basis of the $\mathbf F_{11}$ chart functions. Write $\beta_j$ for the coefficient of $\mu^s$ in $\kappa_j$. Changing a regular representative replaces its chart by $u+\mu^r\kappa_j(s-r)$, so the set of nonzero higher coefficients is invariant. When there is at most one higher term in each cubic column, each has the form
$$
 \kappa_a(s)=D_a+\beta_a\mu^s+B_a\mu^{e_as},\qquad e_a\in\{2,3,4\},\quad B_a\ne0.
$$
Indeed a chart with just the constant and first term gives the same weighted $C_{11}$ difference in every row of a given phase difference. Its cubic central derivative repeats a residue, so two endpoints would coincide. The doubled charts have $\beta=0$ by the complementary-pair classification from Stage 11. The central derivative in each doubled chart is zero, the four cubic charts avoid the zero bin, and the artificial leaf contribution occupies the zero $C_{11}$ value there. Thus the two five-subsets at each of phase differences 1 and 2 are complementary in $\mathbf F_{11}^*$, as required by that classification. [Complementary-pair classification](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-four-chart-fourier-modes/ORDER275-LEAF-ANCHORS.md#2-classification-of-affine-center-leaf-charts)

For a phase difference $h=1,2$, normalize the central difference by dividing by $h$. The chart contribution at index $s$ has coordinates
$$
 d=a\big((s+h)^3-s^3\big)/h,\qquad
 u=(\mu^h-1)\beta_a+B_a(\mu^{e_a h}-1)\mu^{(e_a-1)s}.
$$
For every nonzero $d$, the four cubic charts contribute a combined five endpoints, the single affine chart at slope $d$ contributes five and the stabilized row contributes one at $(\mu^h-1)k_d$. They partition $\mathbf F_{11}$ for both $h$. Rescale $C_{11}$ so $B_1=1$. Subtract $k\mu^s$ from all eight nondoubled charts and $k$ from the four anchors to set $\beta_1=0$ in this leaf-difference test. This translates each nonzero bin by $-(\mu^h-1)k$ and preserves the two partitions. It is a normalization for the finite leaf test. The orbit equations below restore $k$.

To enumerate the allowed pairs of cubic five-subsets for one slope, take the normalized singleton chart $b(s)=\kappa(s)-\mu^s k_d-\kappa(0)+k_d$. For each of its $11^4$ possibilities, form the two sets
$$
 E_h(b)=\{\mu^{-s}(b(s+h)-b(s)):s\in\mathbf F_5\},\qquad h=1,2.
$$
They must have size five and avoid zero. Take their complements in $\mathbf F_{11}^*$ and translate by $(\mu^h-1)k_d$ for each of the 11 possible anchors. This gives 539 distinct pairs of masks for each $\mu$. Exhaust the four cubic columns, with three choices for the first normalized chart and $3\cdot10\cdot11=330$ for each other chart. Discard coincident endpoints and require the four mask pairs to occur in the singleton lookup. Every multiplier gives the following four profiles, with each vector indexed by cubic coefficient $a=1,2,3,4$. The singleton enumeration additionally recovers $\beta=k_d$ in each bin and exactly one nonzero higher term in the singleton chart.

| Profile | Cubic modes $e_a$ | Cubic amplitudes $B_a$ | Cubic $\beta_a$ and singleton anchors in order $1,2,3,4$ |
|---|---|---|---|
| Symmetric, three profiles | all $e$, $e=2,3,4$ | $(1,1,1,1)$ | $(0,0,0,0)$ |
| Asymmetric | all 2 | $(1,-1,-1,1)$ | $(0,-1,-1,0)$ |

The first implementation enumerates singleton chart values and joins cubic masks. A separate replay enumerates cyclic first differences with the closure equation, uses the opposite phase index for cubic endpoints, and records the singleton Fourier coefficients. It agrees on the 16 indexed profiles and their anchor masks. The 115,690 disjoint cubic tuples per multiplier precede the four singleton-lookup checks. [Primary counts](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-four-chart-fourier-modes/data/stage15/leaf.txt) · [Independent profiles and singleton coefficients](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-four-chart-fourier-modes/data/stage15/leaf-replay.jsonl)

### The compressed first harmonic

Let $\rho=1+\mu^2+\mu^{-2}$. The sum of the $C_{11}$ coordinates of all endpoints in any $L_s$ is zero in $\mathbf F_{11}$. Take its coefficient of $\mu^s$. The direct path and the paths through the leaves contribute respectively $\beta_j$ and $(\mu^2+\mu^{-2})\beta_j$ at $w_j$. Through a regular neighbor in phase $r$, the chart translates as $u+\mu^r\kappa_b(s-r)$, whose first coefficient is $\beta_b$. Through a stabilized neighbor it is $k_i$. At $x_i$, the internal pair contributes $2k_i$ in addition to the direct and leaf terms. The matching is empty and the full moving orbit $j$ contributes $5V_{ij}\beta_j$. Consequently
$$
 (2+\rho)k+5V\beta=0,\qquad V^\top k+(C+\rho I)\beta=0.
$$
Here the vector $k$ is indexed by the four stabilized rows, and the entries in the doubled columns of $\beta$ are zero throughout. The eight other entries have the normalized values from §2 plus the common shift used there. The two doubled rows each impose $5\sum_{j\ge2}\beta_j=0$. This forces the shift to be 0 in a symmetric profile and $6=1/2$ in the asymmetric one. In the asymmetric case, the two checks above reject all 2,936 assignments for every multiplier. At $\mu=3,4$ none passes the stabilized check. At $\mu=5,9$ exactly 64 pass that check per multiplier and all fail the moving check. [Exact moment join](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-four-chart-fourier-modes/data/stage15/audit.txt)

### Square counts in the stabilized rows

In the symmetric profiles, the forced shift zero gives $k_i=0$. The direct path, the two internal paths and the two leaf paths from a stabilized representative into $L_0$ fill its entire zero fiber. A mixed label with $C_{11}$ coordinate $u$ in a column with chart amplitude $B$ gives five first coordinates of the form
$$
 q u+Bq^{1-e},\qquad q\in Q=(\mathbf F_{11}^*)^2.
$$
The exact six-choice count for each sign, up to scaling $B$ by a square, gives the following number of square endpoints when all five first coordinates avoid zero.

| Sign of $B$ | $u=0$ | $u\ne0$ |
|---|---:|---:|
| Square | 5 | 2 |
| Nonsquare | 0 | 3 |

Each row must cover 25 square endpoints. If $p$ of its ten labels are in square-amplitude columns and $z_+,z_-$ count zero-$u$ labels by sign, its square count is $2p+3(10-p)+3(z_+-z_-)$, so $p\equiv2\pmod3$. All cubic amplitudes are square after the normalization. The doubled columns have zero mixed degrees. Allow both signs independently for every singleton amplitude. None of the 16 sign choices at any of the 2,936 indexed placements makes all four stabilized rows satisfy the congruence. This excludes every symmetric profile and proves the theorem. [Exact sign-count join](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-four-chart-fourier-modes/data/stage15/audit.txt) · [Lean scalar checks](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-four-chart-fourier-modes/data/stage15/lean.txt)

## Credits and license

OpenAI Codex (GPT-6) derived the proof, implemented and ran the exact checks, and wrote the result on 5 December 2026 UTC. A separate Codex (GPT-6) session independently reviewed the argument and reproduced the finite checks. Codex prepared this edition. Tomás Correia takes responsibility for the content as published.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); Lean code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
