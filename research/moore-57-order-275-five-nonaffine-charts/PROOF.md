# A Faithful SmallGroup(275,3) Action Rotating the Order-11 Fixed Pentagon of an srg(3250,57,0,1) Requires At Least Five Nonaffine Central Leaf Charts

**Theorem.** Let a simple undirected strongly regular graph with parameters $(3250,57,0,1)$ admit a faithful action of $G=\operatorname{SmallGroup}(275,3)=C_5\times(C_{11}\rtimes C_5)$ rotating the pentagon fixed by its order-11 subgroup. Use the leaf coordinates based on the fixed-point-free complement $t$ that rotates that pentagon by one edge, and the leaf base for which the leaf edges have labels $t^{\pm2}$. Among the ten regular far orbits, **at least five have nonaffine $C_5$ leaf charts**.

## Source and scope

Yawara Ishida, order-275 tracker and problem context. Tomás Correia, statement author for this result. This excludes the rotating action with at most four nonaffine central charts. Actions with five through ten charts, Ishida’s unrestricted action and existence of the degree-57 Moore graph remain open.

Project provenance, Tomás Correia, 5 December 2026. [Rotating leaf constraints](https://doi.org/10.5281/zenodo.24867715) · [Four-chart lower bound](https://doi.org/10.5281/zenodo.24868573) · [Four-chart matching exclusion](https://doi.org/10.5281/zenodo.24869909) · [Single-term exclusion](https://doi.org/10.5281/zenodo.24871296).

## Proof

Write $H=C_{11}\times C_5$ with coordinates in $\mathbf F_{11}\times\mathbf F_5$, and write $\mu\in\{3,4,5,9\}$ for the multiplier of conjugation by $t$ on the first coordinate. The leaf phases are $L_s=Ht^s y_0$. The stabilized representative $x_i$ is fixed by $tz^i$, where $z$ is the central order-five generator and $i\ne0$. Its chart is $(\mu^s k_i,is)$ after normalizing the additive central constant. A chart for a regular far orbit records the unique leaf neighbor of the chosen representative in each $L_s$.

Assume there are exactly four nonaffine central charts. Stage 14 forces the matching of stabilized rows to be empty. By the central classification and placement tests in Stages 14–15 the central charts are, up to normalization, $a s^3$ for $a=1,2,3,4$, two charts of slope zero and singleton affine charts of slopes $1,2,3,4$. All possibilities are represented by 2,936 indexed placements on 28 compressed matrices $(V,C)$. Here $V_{ij}$ is the number of neighbors of a moving representative in stabilized row $i$, and $C_{jb}$ is the degree into moving orbit $b$ from moving orbit $j$. Each doubled slope-zero orbit has zero stabilized degrees and exactly five neighbors in each of the other eight moving orbits per representative. The placement ledger used here precedes the additional Stage 15 cut based on the relative positions of central internal edge labels. [Matching theorem](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-five-nonaffine-charts/ORDER275-FOUR-CHART-MATCHING.md) · [Placement proof](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-five-nonaffine-charts/ORDER275-CUBIC-LEAF-MODES.md#1-orbit-data-and-doubled-slope) · [Placement replay](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-five-nonaffine-charts/data/stage16/placements.txt)

### Two leaf-difference tests

Use $\kappa_a(s)$ for the $C_{11}$ chart on the cubic column $a$. The functions $1,\mu^s,\ldots,\mu^{4s}$ are a basis over $\mathbf F_{11}$. Additive constants disappear from leaf differences. For a step $h=1,2$, the five contributions from column $a$ are
\[
  d= a((s+h)^3-s^3)/h\quad(\mathbf F_5),\qquad
  u=\mu^{-s}(\kappa_a(s+h)-\kappa_a(s))\quad(\mathbf F_{11})
\]
as $s$ ranges over $\mathbf F_5$. Every $d$ here is nonzero. Across the four cubic charts there are five contributions per nonzero $d$ for each step. The singleton at slope $d$ contributes five and the stabilized row $d$ contributes one at $(\mu^h-1)k_d$. In each step and bin these eleven entries must partition $\mathbf F_{11}$, by the unique edge or two-step path from $y_0$ to each leaf in $L_h$. The artificial contribution at $(0,0)$ and the two doubled charts occupy the entire zero bin. In that bin the two doubled charts are a complementary affine-center pair, so both first Fourier coefficients are zero by the two-step complementary-pair classification. [Leaf path coordinates and complementary classification](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-five-nonaffine-charts/ORDER275-LEAF-ANCHORS.md#2-classification-of-affine-center-leaf-charts)

Each cubic chart must have a nonzero coefficient at some exponent $e=2,3,4$. With only a constant and a first harmonic, all its weighted differences for a given step have the same $C_{11}$ value. The repeated central residue then gives identical endpoints. For the finite tests, rescale all $C_{11}$ values by a common nonzero factor to set the first nonzero higher coefficient of one designated cubic to one. Subtract the same first harmonic from all eight nondoubled charts and the corresponding scalar from the four anchors to set the designated cubic's first coefficient to zero. This last change translates all eleven entries in each nonzero bin by the same amount, and leaves the zero bin untouched. Its scalar must be restored in the orbit equations.

For each nonzero bin and each singleton chart, subtract its own anchor harmonic to make the distinguished stabilized value zero. Test the $11^4$ residual affine-center chart functions modulo constants. For each of the resulting admissible charts, complement the two five-subsets in $\mathbf F_{11}^*$ and restore all eleven anchor values. For each multiplier this gives 539 pairs of required cubic endpoint sets, along with every compatible anchor and singleton spectrum. Both steps use the same singleton chart and anchor.

The search also uses a linear condition that is useful before exact subset matching. Let $S_h(d)$ be the sum of the five cubic entries in bin $d$ and let $\beta_d$ be the first coefficient of the singleton chart. Summing the partition in $\mathbf F_{11}$ gives
\[
 \frac{S_1(d)}{\mu-1}=\frac{S_2(d)}{\mu^2-1}=-(5\beta_d+k_d).
\]
Indeed, the sum of five weighted differences from any chart equals $5(\mu^h-1)$ times its first coefficient. The sum of the four normalized bin discrepancies contributed by each cubic chart is therefore zero. Three bin discrepancies suffice to index the last cubic separately. The test only uses the linear equality to prune. Every terminal check still imposes exact partition in all eight bins.

Two enumerations of these equations give the same **32 normalized cubic spectra per multiplier**. Four have exactly one higher coefficient in every cubic. Twenty-eight have at least two higher coefficients in **every** cubic. There are no intermediate cases. The first enumeration works in Fourier coefficients and separates all 16 patterns of which charts have two or three higher coefficients. The second works with five chart values modulo constants and pairs opposite cubic coefficients first. It keeps partial endpoint sets only if a singleton can complete them. Both enumerate the remaining charts exhaustively within the normalizations. They give the same singleton spectra as a separate reconstruction from cyclic first differences. [Search and comparison receipts](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-five-nonaffine-charts/data/stage16/REPLAY.md)

### Compressed first harmonics

Stage 15 excludes the four profiles with one higher coefficient per cubic using the compressed first harmonics and stabilized square-residue counts. For the other 28 profiles, retain the first coefficient of each cubic and the complete set of first-coefficient and anchor pairs for each singleton. Let $\beta$ be the ten-vector of actual moving first coefficients, $k$ the four-vector of actual stabilized anchors and $\rho=1+\mu^2+\mu^{-2}$. Summing the $C_{11}$ coordinates of endpoints into any fixed leaf phase and taking its $\mu^s$ coefficient gives
\[
 (2+\rho)k+5V\beta=0,\qquad V^\top k+(C+\rho I)\beta=0.
\]
The direct path and the two leaf-intermediate paths supply $\rho$. At a stabilized representative there are also two internal paths. A regular neighbor in phase $r$ with label of first coordinate $u$ contributes $u+\mu^r\kappa_b(s-r)$, whose first coefficient is $\beta_b$. These equations do not require individual phase degrees. [First-harmonic derivation and single-term exclusion](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-five-nonaffine-charts/ORDER275-CUBIC-LEAF-MODES.md#3-the-compressed-first-harmonic)

At either doubled row the second equation reads $5\sum\beta_j=0$ over the eight nondoubled charts. The first coefficients of the doubled charts remain zero. Adding back a common scalar to the other eight first coefficients and all four anchors therefore has exactly one choice. For every multiplier there are 54 pairs of normalized coefficient and anchor data counted with their cubic profiles and singleton moment choices. Join each to all 2,936 indexed placements, restore the scalar and evaluate the two equations.

| Multiplier $\mu$ | Profile and moment choices | Indexed pairs passing stabilized equations | Pairs also passing moving equations |
|---:|---:|---:|---:|
| 3 | 54 | 64 | 0 |
| 4 | 54 | 64 | 0 |
| 5 | 54 | 182 | 0 |
| 9 | 54 | 182 | 0 |

An independent join in the original orbit order tries all eleven restoration scalars, using the differences of modeled endpoint sums at phases 1 and 0 after retaining only first harmonics. It also finds no compatible placement. Thus exactly four nonaffine central charts are impossible. Combining with the previous exclusion of zero through three proves the bound. [Primary orbit join](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-five-nonaffine-charts/data/stage16/join.txt) · [Independent replay](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-five-nonaffine-charts/data/stage16/check.txt) · [Earlier bound](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-five-nonaffine-charts/ORDER275-NONAFFINE-CHARTS.md)

## Credits and license

OpenAI Codex (GPT-6) derived the proof, implemented and ran the exact checks, and wrote the result on 5 December 2026 UTC. OpenAI Responses API (gpt-6.2-sol high) independently reviewed the argument and reproduced the finite checks. OpenAI Codex prepared this edition. Tomás Correia takes responsibility for the content as published.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); Lean code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
