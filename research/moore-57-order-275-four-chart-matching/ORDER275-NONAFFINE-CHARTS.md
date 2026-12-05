# A lower bound on nonaffine central charts in the rotating order-275 action

Internal result from Stage 12, 5 December 2026 UTC. OpenAI Codex (GPT-6) derived the arguments, implemented both finite row-cover searches and wrote this document. The graph-to-finite reduction is written mathematics and has machine-only review. Both exact row-cover searches completed and their receipts agree byte for byte.

## Precise statement and inputs

Let a simple undirected strongly regular graph with parameters $(3250,57,0,1)$ admit a faithful action of $G=Z\times(K\rtimes C_5)=\operatorname{SmallGroup}(275,3)$, with $Z=\langle z\rangle=C_5$ and $K=C_{11}$. Suppose $G$ rotates the common $K$-fixed pentagon $F$. In the leaf charts of the [rotating leaf theorem](https://doi.org/10.5281/zenodo.24867715), **at least four of the ten regular far $G$-orbits have a nonaffine central leaf chart**. Affineness means $c_b(s)=a_b s+d_b$ over $\mathbf F_5$, with $s$ the pentagon phase. The claim is conditional on the rotating action and does not decide the remaining nonaffine actions or the existence of the graph.

Use the [rotating quotient reduction](ORDER275-ROTATING-QUOTIENT.md). Write $H=ZK$, and use $\mathbf F_{11}\times\mathbf F_5$ coordinates for $H$. There is an order-five $t$ outside $H$ rotating $F$ by one edge, fixed-point-free, whose conjugation multiplies the $K$ coordinate by $\mu$ of order five. Its four translates $tz^i$, $i\ne0$, fix pentagons in the four stabilized $H$-orbits $U_i$. Each $U_i$ has only the internal pair $z^{\pm i}$. The stabilized block is $2I+5X$ where $X$ is a matching across the colors $\{\pm1\}$ and $\{\pm2\}$. A block from $U_i$ to its partner $U_j$ is a five-cycle of labels
\[
  (\mu^r b, w+(i-j)r),\qquad r\in\mathbf F_5,\ b\ne0.
\]
Let $V_{ib}$ count neighbors from $U_i$ into one $H$-orbit in moving $G$-orbit $b$. We use the complete list of canonical $V$ keys (13, 35, 6 for matching sizes 0, 1, 2) from the exact compressed search and its [independent review](REDTEAM-11.md). The subsequent row test depends solely on these mixed keys.

The leaf theorem gives a base leaf $y_0$ with internal neighbors $t^{\pm2}y_0$. Write $L_s=H t^s y_0$. Choose $x_i\in U_i$ fixed by $tz^i$ and use a central translation so its neighbor in $L_0$ has coordinates $(k_i,0)$. Its neighbor in $L_s$ has coordinates $(\mu^s k_i,is)$. In each moving orbit choose a representative and write $f_b(s)=(\kappa_b(s),c_b(s))$ for its five leaf neighbors. Replacing that representative by an $H$-translate of $t^r$ times it replaces the central chart by $c_b(s-r)$ plus a constant. Thus affineness does not depend on the representative.

## Central derivative restriction

For $d=1,2$, every endpoint of $L_d$ is accounted for once by a direct edge or a two-edge path from $y_0$. The one leaf-only path or edge contributes central coordinate zero, and the paths through the stabilized rows contribute $id$, one at each nonzero coordinate. The moving charts together must therefore give ten occurrences of each central value in each of the two differences. More explicitly, define $e_b(s)=c_b(s+1)-c_b(s)$. The two derivative words are $e_b(s)$ and $e_b(s)+e_b(s+1)$. Their sums vanish in $\mathbf F_5$. A nonaffine chart has neither word constant. A nonconstant word of length five with sum zero has at least three distinct values: if it has exactly two, with one value appearing $r$ times, the sum is $r$ times a nonzero difference, with $1\le r\le4$.

An affine chart contributes five of one value in each derivative word. The nonaffine charts must supply a multiple of five at every value. One or two nonaffine charts cannot do this because their supports already have at least three values. With three nonaffine charts, all three first-derivative words would have common support of size three and the total would be five at each support value. In the first derivative, translate and scale the set to $\{-1,0,1\}$, using the induced translation and scaling in the second derivative. The sum-zero condition forces equal multiplicities for $-1$ and $1$. Thus there is one word with multiplicities $(1,3,1)$ and two with $(2,1,2)$. The former has second-derivative support $\{-1,0,1\}$ regardless of the positions of $\pm1$. All three second derivatives must have that support. Each of the latter two first words therefore has neither adjacent $1,1$ nor adjacent $-1,-1$. Removing the unique zero from either cyclic word leaves four alternating signs. Its second derivative has three zero entries. Two such words already exceed the required total of five zeros. This excludes exactly three nonaffine charts.

As an additional finite check, [the central projection](code/stage12_center.py) enumerates all $5^4$ zero-sum first-derivative words. It gives 71 distinct pairs of histograms for nonaffine words. In a combined histogram for the nonaffine charts, the first-derivative count at $a$ must equal the second-derivative count at $2a$, be a multiple of five and be at most ten. There are exactly five unordered multisets of histogram pairs satisfying these conditions with four nonaffine charts. Among the six affine charts there is one doubled slope and one chart of every other slope, and the four nonaffine first derivatives all avoid the doubled slope. For each histogram pair in these five multisets the derivative word is unique up to cyclic shift of its own chart. The stored words realize the central projection only. [Exact profiles](data/stage12/center.jsonl)

## All-affine charts with nonzero anchors

The [earlier result and corrected proof](REDTEAM-11.md) exclude all zero anchors when every chart is affine and establish the following affine reduction. There are two moving charts of each slope. Index them by $a_b\in\mathbf F_5$ and set $k_0=0$. After changing moving representatives, the $K$ part of each chart is
\[
  \kappa_b(s)=\mu^s k_{a_b}+\epsilon_b\mu^{e_b s},
  \qquad e_b\in\{2,3,4\},\ \epsilon_b\in\{\pm1\}.
\]
The column chart types at a slope form one of the five unordered pairs
\[
 (2^+,2^-),\ (2^+,3^+),\ (2^-,3^-),\ (3^+,3^-),\ (4^+,4^-).
\]
Here the rephasing normalizes a nonzero coefficient modulo the five squares of $\mathbf F_{11}^*$ while preserving the slope and its anchor term. All four order-five multipliers were checked by complementary-set enumeration. [Chart classification](code/stage11_charts.py) · [Replay](data/stage12/charts.txt)

The five fixed contributions from $x_i$ into $L_0$ are
\[
 (k_i,0),\quad (k_i,\pm i),\quad (\mu^{\pm2}k_i,\pm2i).
\]
The last two go via the leaves in $L_{\pm2}$ and use the exact leaf step preserving both coordinates. Write $q_r=\mu^r$. A mixed label $(u,v)$ in column $b$ contributes one endpoint for each $r$:
\[
  \big(q_r u+\epsilon_b q_r^{1-e_b}+k_{a_b},\ v+(i-a_b)r\big).
\]
The matched partner contributes its block of five labels with $k_j$ added to the first coordinate. These are all the direct and two-step contributions to $L_0$.

If $a_b=i$, one label goes to five sites with the same central coordinate. At each of the three coordinates $0,\pm i$, the requirement of five distinct $K$-values avoiding $k_i$ forces $u=0$, by the exhaustive 11-residue check for each of the six chart types. Two distinct labels in one column cannot have equal $u$: their endpoints in $U_i$ reached in reverse would belong to one pentagon, and a vertex off a pentagon cannot have two neighbors in it in a graph of girth five. The five fixed contributions occupy one of each central coordinate. All non-own-slope labels and the partner, if any, also occupy one of each. The number of own-slope labels contributing to each coordinate must therefore be identical. A positive number needs three labels of $u=0$ at the protected coordinates, but there are just two own-slope columns, each allowing one. Hence $V_{ib}=0$ if $a_b=i$.

Sum the $K$ endpoints of $L_0$. With $W_{ba}=[a_b=a]$ for $a\ne0$, this gives
\[
  (\lambda I+X+VW)k=0,\qquad
  \lambda=(3+\mu^2+\mu^{-2})/5\in\mathbf F_{11}.
\]
The first term includes both shifted endpoints, the partner contributes $5k_j$ and a mixed label contributes $5k_{a_b}$. The nonconstant powers of $\mu$ sum to zero. The coefficient is 10 for $\mu=3,4$ and 2 for $\mu=5,9$.

## Finite row-cover test

For each canonical $V$, assign four pairs of columns to the indexed nonzero slopes, using only zero entries of the respective rows. The remaining pair has slope zero. For each such assignment, enumerate every projective nonzero moment kernel direction, normalized by setting its first nonzero coordinate to one. Changing the generator of $K$ realizes this normalization without changing $\mu$ or any count. The projective counts, by matching size, are

| $\lambda$ | Matching 0 | Matching 1 | Matching 2 |
|---|---:|---:|---:|
| 10 | 43 | 90 | 141 |
| 2 | 24 | 311 | 6 |

The six rank-two kernels are all for $\lambda=2$ and matching size 1. Each contributes twelve projective directions. Elimination and an independent count by exact minors verify the rank and direction check. [Moment files](data/stage12/moments.txt) · [Verifier](code/stage12_verify.py)

For each direction use both possible row index maps $(1,2,4,3)$ and $(1,3,4,2)$. Indeed the first and third rows share a color, the second and fourth rows share the other, and the generator of $Z$ may be chosen so the first row is indexed by 1. This covers any representative of the compressed symmetries, including color interchange, without presuming that an arbitrary color-preserving row permutation acts as a field symmetry. There are enough multipliers with $\mu=3,5$: replace $t$ by $t^{-1}$ and $z$ by $z^{-1}$, and reverse the pentagon chart sequence. This leaves the four subgroups and their indices intact, replaces $\mu$ by $\mu^{-1}$, and preserves affineness. Thus the cases with $\mu=4,9$ follow from those with $\mu=3,5$.

Assign the two oriented chart types at each slope, giving $10^5$ type vectors per indexed kernel direction. The following necessary condition is tested separately in every stabilized row, retaining a vector only if all four row tests pass:

1. Select the five known endpoints and cover the other 50 once using the stated mixed transversals, with exactly $V_{ib}$ labeled choices in column $b$. If the row is matched, one additional five-site transversal is required. Allow both signs and all five shifts in this partner block. Choices in a mixed column must have distinct $K$-coordinates $u$.
2. In the diagonal equation of $U_i$, every target with nonzero $K$-coordinate is reached once by a two-step path. Paths through the five leaves only return to the base vertex (the reverse leaf-to-$U_i$ matching has valency one). The internal pair gives only central displacements. Each unordered pair of labels in a single moving column gives two reflected cosets of difference endpoints in $U_i$, by varying $r$. The inverse pairs of difference cosets are encoded by a bin in $\mathbf F_5$, taking the central difference in the orientation with square $K$-difference. There are five bins, one per central difference. Every selected pair of labels uses a distinct bin. A matched block occupies the two bins of the exponent differences 1 and 2, using its chosen sign. Distinctness and exhaustion can be tested using a five-bit set. The diagonal counts of $VV^\top$ give $5-2\deg_X(i)$ unordered label pairs across the moving columns, so those pairs and a matched block use exactly five bins in a feasible row.
3. Branch on an uncovered endpoint and try all compatible labels covering it. This excludes a row only after exhausting the choices. Independent code regenerates the transversals using the inverse phase convention and uses packed bitsets for the still-eligible endpoint choices. Each zero in the completed receipt follows from an exhausted exact search.

Each stabilized row is tested separately. Any graph would pass all four row tests with the same chart types. The two implementations agree on all 1,230 indexed cases. Zero of the 123,000,000 indexed type assignments passed both of the first two row tests. The all-zero direction uses the earlier independent refutation, since a generator rescaling cannot make it a projective nonzero direction.

## Reproduction and limits

The completed run status, exact counts, tool receipts and hashes are in [the stage report](STAGE-12.md). The graph reductions, degree-57 fixed-subgraph facts and the previously checked compressed V list are explicit dependencies. The written graph deduction has exact finite replays. An end-to-end Lean replay and human expert review are pending. The central projection witnesses satisfy only the stated derivative restrictions.

From the campaign directory:

```sh
nice -n 10 python3 -B code/stage12_moments.py > data/stage12/moments.txt
nice -n 10 python3 -B code/stage12_center.py
nice -n 10 g++ -O3 -std=c++20 -Wall -Wextra -Werror code/stage12_rows.cpp -o .scratch/stage12/rows
nice -n 10 g++ -O3 -std=c++20 -Wall -Wextra -Werror code/stage12_replay.cpp -o .scratch/stage12/replay
nice -n 10 .scratch/stage12/rows 3 < data/stage12/moments.txt
nice -n 10 .scratch/stage12/rows 5 < data/stage12/moments.txt
nice -n 10 .scratch/stage12/replay 3 < data/stage12/moments.txt
nice -n 10 .scratch/stage12/replay 5 < data/stage12/moments.txt
nice -n 10 python3 -B code/stage12_verify.py --final
```
