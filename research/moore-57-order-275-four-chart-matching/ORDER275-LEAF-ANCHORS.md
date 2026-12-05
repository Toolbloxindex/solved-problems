# Leaf constraints for the rotating order-275 action

Internal result, 5 December 2026 UTC. AI-assisted derivation, exact computations and exposition (OpenAI Responses API, gpt-6.2-sol high). The graph reduction is a written proof, not a full Lean verification or a human-reviewed result.

## Result

Let $\Gamma$ be a simple undirected $\mathrm{srg}(3250,57,0,1)$ with a faithful action of $G=Z\times(K\rtimes C_5)=\operatorname{SmallGroup}(275,3)$, where $Z=\langle z\rangle=C_5$, $K=C_{11}$, and the action rotates the $K$-fixed pentagon $F$. Write $H=ZK$, use additive coordinates $\mathbf F_{11}\times\mathbf F_5$ on $H$, and take the order-five fixed-point-free complement representative $t$ which moves $F$ by one edge. Conjugation by $t$ on $K$ is multiplication by $\mu$ of order five. Use the stabilized far $H$-rows $U_i$ ($i\in\mathbf F_5^*$) and the ten regular far $G$-orbits of the [rotating quotient reduction](ORDER275-ROTATING-QUOTIENT.md).

1. With a suitable base leaf $y_0$, the two neighbors of $y_0$ in the leaf $G$-orbit are $t^{\pm2}y_0$. Thus the leaf inverse pair belongs to the fixed-point-free complement class (and its inverse), not to a class that fixes a pentagon. In particular the Stage 10 leaf parameter $h$ is zero, in **both** displacement profiles.
2. Choose leaf charts based at $y_s=t^s y_0$ and a representative $x_i\in U_i$ fixed by $tz^i$. Let $(k_i,c_i)$ be the coordinate of the unique neighbor of $x_i$ in the leaf chart at $s=0$. In each regular far orbit $b$, choose a representative $w_b$, and write $f_b(s)=(\kappa_b(s),c_b(s))$ for the coordinate of its neighbor in leaf chart $s$. **It is impossible that the four $k_i$ are all equal and all ten functions $c_b\colon\mathbf F_5\to\mathbf F_5$ are affine.** Equality of the four $k_i$ includes the all-zero case. Affineness is in the cyclic order of the pentagon, i.e. $c_b(s)=a_b s+d_b$ for some $a_b,d_b\in\mathbf F_5$.

These conditions do not exclude the rotating action in general and do not eliminate either displacement profile. The proof of (2) exhausts the stated subfamily, not the unrestricted leaf charts. The original group action and the degree-57 Moore graph remain open.

## 1. A leaf difference sum fixes the class

Use Stage 10's fact that the leaf orbit is free and the internal pair is conjugate to the inverse pair of $(tz^h)^2$ for some $h$. Before proving $h=0$, take $y_0$ so that the positive-step label is exactly $(tz^h)^2$. In coordinates $(u,v)$ on $L_s=Hy_s$, an internal step by $+2$ sends $(s,u,v)$ to $(s+2,u,v+2h)$; the inverse step subtracts $2$. (This follows by translating the edge from $y_0$ by $(u,v)t^s$.)

For $d=1,2$, count direct edges and two-step paths from $y_0$ to the 55 vertices of $L_d$. Since $A^2+A=56I+J$, each endpoint occurs once. There is one contribution from each far $H$-row, whose label is the difference between the two leaves of its representative in phases $d$ and $0$. There is no two-step contribution through $F$, since the two leaf phases have distinct neighbors in $F$. For $d=1$ the single remaining contribution is two successive leaf-internal $-2$ steps; for $d=2$ it is the direct $+2$ edge. Their labels are $(0,dh)$ in the two cases.

On $U_i$ the action satisfies $t x_i=z^{-i}x_i$. Hence the leaf of $x_i$ in phase $s$ has coordinate $(\mu^s k_i,c_i+is)$. Its contribution to the phase-$d$ difference is $((\mu^d-1)k_i,id)$. In the moving orbit $b$, take representatives $t^r w_b$ for the five $H$-rows. The contribution from phase $r$ is $\alpha^r(f_b(d-r)-f_b(-r))$, where $\alpha(u,v)=(\mu u,v)$. Summing the central coordinates for $d=1$ gives zero, because the endpoints run over $H$. The regular-row terms telescope separately in every moving orbit, and the four stabilized terms sum to $1+2+3+4=0$ in $\mathbf F_5$. The remaining term is $h$, so $h=0$. Lean checks this arithmetic, not the path count.

From now on, the leaf step $+2$ preserves both $H$ coordinates; shift each $x_i$ centrally if needed to set $c_i=0$. Starting from $x_i$ and ending in $L_0$, the direct edge and the two paths through $U_i$ end at $(k_i,0)$ and $(k_i,\pm i)$. The two paths through the leaf orbit (intermediate phase $\pm2$) end at $(k_i,\pm2i)$. They fill the **whole fiber** $\{k_i\}\times\mathbf F_5$. No other contribution can end there.

## 2. Classification of affine-center leaf charts

Assume now that the ten central charts are affine. In the leaf differences from $L_0$ to $L_d$, the artificial contribution and those from $U_i$ exhaust one entry of each central coordinate. In a moving orbit of slope $a$, all five contributions have central coordinate $ad$. Since exactly ten entries of each central coordinate remain, there are two moving orbits of each slope $a\in\mathbf F_5$. Put $k_0=0$. For this slope, in each of $d=1,2$ the two sets of five $K$-differences must partition $\mathbf F_{11}$ minus the single value $(\mu^d-1)k_a$.

Subtract $\mu^s k_a$ from both $K$ charts at slope $a$ and translate each by a constant to normalize its value at 0 to zero. For a normalized chart $b(s)$, define
\[
E_d(b)=\{\mu^{-s}(b(s+d)-b(s)):s\in\mathbf F_5\},\qquad d=1,2.
\]
The two charts must produce complementary five-subsets of $\mathbf F_{11}^*$ in **both** tests. For every $\mu$ of order five the following finite classification holds. Of the $11^4=14,641$ normalized charts, 280 give two five-subsets, using 54 distinct ordered pairs of subsets. Only 30 of these charts have a complement; they give 250 ordered pairs of compatible charts. The 30 charts with complements are precisely $b(s)=B(\mu^{es}-1)$ for $e=2,3,4$ and $B\ne0$.

Indeed, direct enumeration records the two subsets and looks up their complements; an independent enumeration uses consecutive differences of $b$, closing the cycle at the fifth difference. For the remaining tests the moving orbit representative can be rephased by $t^r$ and shifted by $H$. This preserves the term $\mu^s k_a$ and changes the coefficient $B$ by $\mu^{(1-e)r}$, which runs over the five nonzero squares. After removing constants, one may take
\[
 f_b(s)=(\mu^s k_{a_b}+\epsilon_b\mu^{e_b s},\ a_b s),\qquad \epsilon_b=\pm1.
\]
Here $-1$ is a nonsquare. Writing $e^\pm$ for $(e,\epsilon=\pm1)$, the compatible unordered pairs are $\{2^+,2^-\}$, $\{2^+,3^+\}$, $\{2^-,3^-\}$, $\{3^+,3^-\}$ and $\{4^+,4^-\}$. This classification holds without the equality assumption on the four $k_i$.

## 3. Mixed leaf equations and equal anchors

Write $V$ for the $4\times10$ mixed block, $X$ for the matching on the four stabilized rows, and $S_{ib}\subset H$ for the labels on edges from $x_i$ to $H w_b$. Thus $|S_{ib}|=V_{ib}$. The projections of $S_{ib}$ onto $K$ are injective: two neighbors from the same $K$-coordinate would give some vertex in $H w_b$ two neighbors in a single pentagon of $U_i$. For $(u,v)\in S_{ib}$, the five paths via the moving orbit end at coordinates
\[
  (\mu^r u+\epsilon_b\mu^{(1-e_b)r}+k_{a_b},\ v+(i-a_b)r),\quad r\in\mathbf F_5.
\]
If $i$ has a stabilized partner $j$, the path via that row gives five endpoints in $L_0$: one of each central coordinate, with $K$-coordinates $k_j+Q_i$, where $Q_i$ is the coset of squares of the direct block from $U_i$ to $U_j$. The reverse direction has coset $-Q_i$. Otherwise there is no such contribution.

**Own-slope zeros.** In the two columns with $a_b=i$, a single label in $S_{ib}$ gives five endpoints with the same central coordinate. At that slope the relative $K$-coordinates after subtracting $k_i$ are $q u+\epsilon_b q^{1-e_b}$ with $q\in Q=(\mathbf F_{11}^*)^2$. Avoiding zero requires $u\in\{0\}\cup\epsilon_b Q$ (for $u\ne0$, test $u=-\epsilon_b q^{-e_b}$). Among these six choices, the five coordinates are distinct only when $u=0$, as checked by the direct six-choice table for each of $e=2,3,4$. Hence each such column contributes at most one label. The remaining endpoints after removing the filled fiber and any stabilized partner have a uniform central distribution, and every label of slope different from $i$ contributes one of each central coordinate. Therefore the total number of labels of slope $i$ is divisible by five. With at most two it is zero. This proves $V_{ib}=0$ whenever $a_b=i$.

**First moment.** Sum the $K$-coordinates of the 55 endpoints from $x_i$ to $L_0$. The filled fiber gives $5k_i$, a stabilized partner gives $5k_j$ (its coset sums to zero), and each moving label gives $5k_{a_b}$. Thus, with $W_{ba}=[a_b=a]$ for $a\ne0$,
\[
  (I+X+VW)\,k=0\qquad\text{over }\mathbf F_{11}.
\]
If all $k_i=k\ne0$, the row sum $\sum_bV_{ib}=10-\deg_X(i)$ gives $k\sum_{b:a_b=0}V_{ib}=0$ in $\mathbf F_{11}$. These integer sums are between 0 and 10, so both slope-zero columns have $V_{ib}=0$ for every $i$. Thus for **equal anchors of any value** every active entry has $k_{a_b}=k_i$, and $k_j=k_i$ on a stabilized partner.

**Projected covers for equal anchors.** Regard each $S_{ib}$ as a set of distinct allowed residues $u\in\{0\}\cup\epsilon_b Q$. The relative coordinates to $L_0$ have histogram $p\mapsto\#\{q\in Q:q u+\epsilon_b q^{1-e_b}=p\}$. Summed over $b,u$ this must equal 5 for each nonzero $p$, less one for each $p\in Q_i$ if $i$ is matched. Between $U_i$ and $U_j$, the paths via the five leaves fill $(0,\mathbf F_5)$, since $k_i=k_j$ and $i-j\ne0$. Thus labels of any two distinct stabilized rows into a moving column have disjoint $K$-projections. In particular every column of $V$ has sum at most six. Each pair of projected labels $u$ from $S_{ib}$ and $u'$ from $S_{jb}$ contributes one endpoint per member of the coset of $u-u'$ as $r$ varies. For an unmatched pair there must be five label pairs of each sign across the ten columns. For a matched pair all five label pairs must have sign opposite to $Q_i$: the direct block and the paths through the ends already fill $Q_i\times\mathbf F_5$ by the [Stage 10 cut](ORDER275-ROTATING-QUOTIENT.md#the-four-stabilized-rows). These are necessary equations on the same labels, not marginal tests with separate choices for each pair.

## 4. Exhaustion of the projected cover

The exact [compressed system of Stage 10](ORDER275-ROTATING-QUOTIENT.md#compressed-orbit-matrix-test) supplies canonical $V$ keys for matchings of sizes $m=0,1,2$. It tests existence of a symmetric compressed moving block $C$ including the two central markers, and outputs one witness $C$ per surviving $V$. We need only the list of $V$ keys: no later test depends on that witness $C$, its phase split, or a choice of a central marker. Use rows with indices $(1,2,4,3)$ and match consecutive pairs, starting with the first pair. Row/column canonicalization of $V$ is valid here: the colors and matching are preserved; slopes are assigned freely to pairs of columns, and the projected cuts depend only on signs and matching, not the numerical indexing within a color. In particular the four own-slope restrictions can be indexed by the four row numbers.

| Matching size | Compressed $V$ keys | Column sums at most 6 | Pass all projected leaf row histograms and slope pairing, but not the cross-row cover |
|---:|---:|---:|---:|
| 0 | 13 | 10 | 0 |
| 1 | 35 | 5 | 0 |
| 2 | 6 | 4 | 1 |

Details of the finite exhaustion:

- **Single-row histograms.** For counting histograms on a single row, $3^\pm$ and $4^\pm$ have the same multiset of six possible endpoint histograms, with a bijection on the six allowed input residues. This follows by the small table in [the chart code](code/stage11_charts.py). It does **not** give a simultaneous relabeling of input residues preserving cross-row differences. Coalesce exponents 3 and 4 only for this step, writing $A^\pm$ for $2^\pm$ and $B^\pm$ for the coalesced type. A slope receives one column from $\{A^+,B^-\}$ and one from $\{A^-,B^+\}$, with all four pair types allowed. Each side has five columns, and on each side the four nonzero slopes must admit distinct zero columns for their respective rows. The fifth column receives slope zero.
- **Row domains and type assignments.** A row requires 10 labels if unmatched or 9 if matched. Take all nonnegative multiplicities of the six endpoint histograms per type with each multiplicity at most five (there are at most five columns of a type; each allows at most one copy of that input residue). Use meet-in-the-middle on these multiplicities and keep only the required histogram (5 each, or 4 on the matched coset and 5 elsewhere). A type's multiset can be assigned to its columns exactly when the degrees on the column side and the multiplicities on the residue side give a bipartite 0–1 incidence matrix. The implementation tests the prefix inequalities on decreasing column sizes, using equal totals; the independent implementation actually assigns the residues to the slots. Enumerate the five-column sides and the two type choices at each column, testing the four row shapes and both possible signs for each matching edge. The one remaining key is the fifth line (zero-based index 4) in `compressed-2.txt`; it has 36 coalesced column-type/sign assignments.
- **Actual residue covers.** For those assignments, pair the sides at the five slopes with the appropriate zeros. Restore exponents 3 and 4 before computing cross differences: a $B^+/B^-$ pair can be either $3^+/3^-$ or $4^+/4^-$, while a mixed $A,B$ pair uses exponent 3. This gives 522 expanded concrete type/sign assignments, 78 up to permutations of identical $V$ columns. For each actual type and each slot size, generate all subsets of the six eligible residues. A meet-in-the-middle over slots yields *all* single-row residue assignments with the required endpoint histogram. Join these domains using disjointness and the two sign-count rules. All 78 cases fail. A separate C++ search using direct recursive residual histograms certifies that even rows 0 and 2 alone (the same-color $U_1,U_4$) cannot meet their common cross equation in any of those cases. Together these necessary cuts give the claimed contradiction without assigning central phases in the moving blocks.

For general affine charts, the own-slope zero and first-moment rules leave a small but untested unequal-anchor branch. Among the 54 canonical $V$ keys and disjoint assignments of two zero columns to each of the four indexed nonzero slopes (the leftover two receive slope zero), the counts of matrix ranks over $\mathbf F_{11}$ are $(313,1376,125)$ for rank 4 and $(21,154,16)$ for rank 3, ordered by matching size. No lower rank occurs. Rank 4 gives $k=0$, already excluded. The 191 rank-3 cases have a one-dimensional kernel with unequal coordinates. The choice of the generator of $K$ scales all these coordinates, so one can normalize the first nonzero coordinate to one. [Exact list of kernels](data/stage11/moments.jsonl). These are candidate indexings for a relaxation, not graph realizations or counts up to graph isomorphism.

### Reproduction and limits

From the campaign directory (the compressed input and its exact replay are documented in Stage 10):

```sh
mkdir -p .scratch/stage11
nice -n 10 python3 -B code/stage11_charts.py
nice -n 10 g++ -O3 -std=c++20 -Wall -Wextra code/stage11_profiles.cpp -o .scratch/stage11/profiles
nice -n 10 .scratch/stage11/profiles list > .scratch/stage11/new-domains.txt
cmp .scratch/stage11/new-domains.txt data/stage11/profile-domains.txt
OPENBLAS_NUM_THREADS=1 nice -n 10 python3 -B code/stage11_independent.py
nice -n 10 python3 -B code/stage11_cross.py
nice -n 10 g++ -O3 -std=c++20 -Wall -Wextra code/stage11_pair_replay.cpp -o .scratch/stage11/pair
nice -n 10 .scratch/stage11/pair <data/stage11/pair-input.txt
nice -n 10 python3 -B code/stage11_moments.py
```

The [arithmetic kernel](code/Stage11Leaf.lean) was checked with Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` via `lake env lean` from `/srv/lts-research/lean`. Its axioms are `propext`, `Classical.choice`, and `Quot.sound`. It proves the finite sum implication in §1, without formalizing the graph reduction or the finite exhaustion. C++ used GCC 15.2.0; Python used 3.14.4 and NumPy 2.3.5 for the independent shape/assignment scan. The solves and replays compare exact integer data. No solver timeouts were used as evidence for the theorem. The alternative implementations were written by the same stage agent; there has been no independent mathematical reviewer or human expert check. No material was published.
