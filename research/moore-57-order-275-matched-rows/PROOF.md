# Three Doubles per Matched Row, Quartic Support Zero or at Least Six with Two Edges, and Ranks Three and Four at Supports Four and Five with One Edge in the Rotating SmallGroup(275,3) Action on the Degree-57 Moore Graph

**Theorem.** Let a simple undirected strongly regular graph with parameters $(3250,57,0,1)$ admit a faithful action of $G=\operatorname{SmallGroup}(275,3)=C_5\times(C_{11}\rtimes C_5)$ rotating the pentagon fixed by the order-11 subgroup $K$. Write $H=K\times Z$ with $Z=C_5$. Choose the fixed-point-free complement $t$ that advances the pentagon by one edge, and use the leaf base with internal labels $t^{\pm2}$.

1. In each **matched** stabilized row of the compressed orbit matrix, the mixed entries $V_{ib}$ into one $H$-phase of a regular far orbit are at most two. The row has exactly three entries equal to two, three equal to one, and four equal to zero. The three pairs of labels in the double columns have absolute central differences $0,1,2$ in some order.
2. Write $q$ for the ten-vector of quartic coefficients of the central leaf charts in these coordinates and $B=C-2I$ over $\mathbf F_5$, with $C$ the compressed moving block. If the stabilized matching has **two edges**, either $q=0$ or $q$ has support **at least six**. If the matching has **one edge**, support four requires $\operatorname{rank} B=3$ and support five requires $\operatorname{rank} B=4$.

In particular, exactly five nonaffine charts with two stabilized matching edges would all have degree at most three. The conclusions apply to both displacement profiles and every multiplier of $t$ on $K$. The unrestricted action and the degree-57 Moore graph remain open. [Ishida's order-275 tracker](https://yawara.github.io/moore57/orders/275.html) · [Earlier quartic restriction](https://doi.org/10.5281/zenodo.24874228)

## Source and scope

Yawara Ishida, order-275 tracker and problem context. Tomás Correia, statement author for this result. These necessary conditions cover both displacement profiles and every multiplier of the complement on the order-11 subgroup. The unrestricted action and existence of the degree-57 Moore graph remain open.

Project provenance, Tomás Correia, 5 December 2026. [Rotating leaf constraints](https://doi.org/10.5281/zenodo.24867715) · [Five-nonaffine-chart lower bound](https://doi.org/10.5281/zenodo.24873018) · [Earlier quartic support restriction](https://doi.org/10.5281/zenodo.24874228). The dated [rotating quotient](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-matched-rows/ORDER275-ROTATING-QUOTIENT.md) and [Stage 13 rank cut](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-matched-rows/STAGE-13.md) give the compressed input.

## Proof

## Mixed-entry cap

Use the [rotating-quotient notation](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-matched-rows/ORDER275-ROTATING-QUOTIENT.md#the-four-stabilized-rows). For $i\ne0$, the representative $x_i$ of a stabilized row $U_i$ is fixed by $tz^i$ and its internal labels are $z^{\pm i}$. The chart of $U_i$ identifies its vertices with $H=\mathbf F_{11}\times\mathbf F_5$ by translating $x_i$. Let $i$ be matched to $j$. For a moving representative $w_b$, let $S_{ib}$ consist of the $H$-labels of neighbors of $x_i$ in $H w_b$. Its size is $V_{ib}$. The projections of these labels to $K$ are injective. Otherwise a single vertex of $H w_b$, after translation by $H$, would meet two vertices in one of the internal pentagons of $U_i$. Those vertices already have an edge or a two-edge path within their pentagon, contrary to girth five. [Mixed label convention](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-matched-rows/ORDER275-LEAF-ANCHORS.md#3-mixed-leaf-equations-and-equal-anchors)

Write $\mu$ for the order-five multiplier of $t$ on $K$. Translating the edges to each phase gives the labels $\bigl(\mu^r u,v+ir\bigr)$ of the neighbors of $x_i$ in $H t^r w_b$, for $(u,v)\in S_{ib}$. An **ordered** pair of distinct labels $(u,v),(u',v')$ therefore gives, via these five phases, five two-step endpoints in $U_i$ with labels
\[
 \bigl(\mu^r(u-u'),\ v-v'\bigr),\qquad r\in\mathbf F_5.
\]
For example, the intermediate vertex in phase $r$ using the first label is also adjacent to the translate of $x_i$ whose label is the difference of the two phase-$r$ labels. The $K$-coordinates form one coset of the nonzero squares of $\mathbf F_{11}$ because $u\ne u'$ and $\langle\mu\rangle$ is the group of squares. If the central difference is zero, reversing the pair uses the other coset, since $-1$ is a nonsquare. Thus all moving columns together allow at most one unordered pair with central difference zero.

The matched block from $U_i$ to $U_j$ is a single orbit of length five under the map on labels $(u,v)\mapsto(\mu u,v+i-j)$ induced by $tz^i$. Its $K$-projection is a nonzero coset of the squares. For each fixed nonzero central difference $c$, the five ordered pairs in this block with central difference $c$ have $K$-differences in a single nonzero coset. Indeed, they are the differences of two labels whose phase indices differ by $c/(i-j)$, so their $K$-differences are the five multiples by powers of $\mu$ of one nonzero difference. They already use one coset of two-step endpoints back in $U_i$ for that $c$. Any unordered pair from a moving column with absolute central difference $d\in\{1,2\}$, oriented to difference $d$, uses an entire coset. Only one coset remains available at $c=d$. Two such pairs would repeat a two-step endpoint. Distinct ordered pairs at a fixed orientation and phase use distinct intermediate vertices whenever their endpoints agree, since a fixed intermediate vertex and a fixed lift of the endpoint determine both labels uniquely. Hence the capacities of the three absolute difference bins are $(1,1,1)$. [Square cosets in a matched block](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-matched-rows/ORDER275-ROTATING-QUOTIENT.md#the-four-stabilized-rows)

If three labels occurred in one $S_{ib}$, the three pairwise absolute differences of their central coordinates would have to be distinct. If no two coordinates agree, all three differences lie in $\{1,2\}$. If two coordinates agree, their differences to the third agree. So such a triple is impossible and $V_{ib}\le2$. The compressed row-sum and diagonal Gram equations give $\sum_b V_{ib}=9$ and $\sum_b V_{ib}^2=15$ for a matched row. Subtracting these equations gives exactly three entries equal to two, then three equal to one. The three unordered pairs must use all three difference bins. This argument uses the matched partner and the mixed block only.

## Quartic support

The complete compressed search covers every allowed matching under the row and moving column relabelings of the rotating quotient. It gives 50 indexed matrices with one edge and 39 with two edges. The Stage 13 rank restriction leaves 23 of each. The cap just proved leaves ten one-edge matrices and nine two-edge matrices. The latter are lines 16, 17, 19, 20, 22, and 36–39 in `data/stage13/all-2.txt` and have only two mixed blocks. No chart degree restriction was used to obtain this list. [Compressed-system coverage](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-matched-rows/ORDER275-ROTATING-QUOTIENT.md#finite-search-completeness-and-replay) · [Rank restriction and complete input](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-matched-rows/data/stage13/REPLAY.md)

The [earlier quartic theorem](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-matched-rows/ORDER275-QUARTIC-CHARTS.md) gives $q\in\operatorname{im}B$, $q^\top q=0$, and $q^\top u=0$ at rank four whenever $Bu=q$. The last value is independent of $u$ since $B$ is symmetric. For each surviving matrix choose a basis of actual columns $B[:,I]$. The coefficient tuple $a$ defines $q=B[:,I]a$ and the preimage $u$ supported at $I$ with coordinates $a$. Thus the inverse form is $a^\top q_I$. Enumerating all $5^{|I|}$ tuples gives the following counts across indexed matrices. The nonzero counts are necessary orbit-matrix conditions.

| Stabilized edges | Rank of $B$ | Matrices after the cap | Vectors of support 1–3 | Support 4 | Support 5 |
|---:|---:|---:|---:|---:|---:|
| 1 | 3 | 7 | 0 | 12 | 0 |
| 1 | 4 | 3 | 0 | 0 | 8 |
| 2 | 3 | 4 | 0 | 0 | 0 |
| 2 | 4 | 5 | 0 | 0 | 0 |

As a check, the twelve two-edge support-four vectors from the previous audit all came from line 1 of `all-2.txt`. It has an entry three in each of two matched rows. The new argument removes the entire matrix. [Stage 17 character and moment proof](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-matched-rows/ORDER275-QUARTIC-CHARTS.md) · [Exact span check](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-matched-rows/data/stage18/span.txt)

## Credits and license

OpenAI Codex (GPT-6) derived the proof, implemented the exact checks and wrote the result on 5 December 2026 UTC. A separate OpenAI Codex session independently reviewed the proof and replayed the finite checks. OpenAI Codex prepared this edition. Tomás Correia takes responsibility for the content as published.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); Lean code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
