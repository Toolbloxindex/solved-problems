# Displacements and the stabilized quotient in the rotating order-275 action

Internal result, 5 December 2026. OpenAI Responses API, gpt-6.2-sol high, assisted the derivation, code and exposition. The graph arguments are written, not Lean-verified or human-reviewed.

## Exact result

Suppose the group $G=C_5\times(C_{11}\rtimes C_5)=\operatorname{SmallGroup}(275,3)$ acts faithfully on a simple undirected strongly regular graph with parameters $(3250,57,0,1)$ and rotates the pentagon $F$ fixed by the subgroup $K=C_{11}$. Set $Z=\langle z\rangle$ for the central $C_5$ factor, and $H=ZK$. One can choose an element $t$ of order five outside $H$ which is fixed-point-free and rotates $F$ by one edge. For $a\in\mathbf F_5$ let $g_a=tz^a$. Then:

1. $g_0$ has no fixed vertices and each $g_a$ for $a\ne0$ fixes a pentagon. The four $H$-orbits in the far set stabilized by $t$ are exactly the $H$-orbits $U_a$ of those pentagons ($a\ne0$). The internal labels in $U_a$ are precisely the pair $z^{\pm a}$. Each $U_a$ is therefore a disjoint union of eleven pentagons. The submatrix on these four rows of the equitable quotient by $H$ is $2I+5X$, where $X$ is a matching and every edge joins one of the classes $\{1,-1\}$ to one of $\{2,-2\}$.
2. Write $a_1(g)=|\{v:v\sim gv\}|$. Among the five numbers $a_1(g_a)$ the only profiles, in order of the fixed-point-free class followed by the four pentagon classes, are $(125;10,10,10,10)$ and $(50;85,10,10,10)$ up to the position of $85$. The same numbers apply to all conjugates and nonidentity powers in each class. If the unique class with the higher count (125 or 85) is $a_*$, the free orbit on the 275 neighbors of $F$ outside $F$ has an internal inverse pair of the form $g_h^2$ and its inverse, up to conjugacy, where $h=0$ or $h=a_*$. If $a_*=0$, necessarily $h=0$. This is a restriction, not an existence claim.

The rotating action and the degree-57 Moore graph remain open. The accompanying computation tests a compressed orbit-matrix relaxation, not a lift to a graph.

## Input from earlier results

[Ishida, arXiv:2606.29183v2](https://arxiv.org/pdf/2606.29183v2), Lemma 2.2 and Theorem 1.2, give the possible order-five fixed graphs (empty, pentagon, Hoffman–Singleton), and the order-11 data $(a_0,a_1)=(5,55)$. Use also equation (12) there: the rational character of the 7-eigenspace takes the integer value $(8a_0(g)+a_1(g)-65)/15$. Rationality and Galois conjugacy give $a_1(g^j)=a_1(g)$ for $j$ coprime to the order of $g$ (fixed counts agree). See also Mačaj and Širáň [2010](https://doi.org/10.1016/j.laa.2009.07.018), Lemmas 3, 5 and 11. The campaign's [cyclic-55 reduction](ORDER275-ORBIT-CONSTRAINTS.md#1-cyclic-quotient) shows that $H$ fixes $F$ pointwise and acts freely off it; for $z\ne1$ in the central factor the displacement is 385 and for all other nonidentity elements of $H$ it is 55. In particular there are seven internal $H$-rows of each central inverse-pair color. That reduction also shows that the 54 far rows of the $H$-quotient have symmetric nonnegative integer matrix $D$ with row sum 52, trace 78, and $D^2+D=56I+50J$. Every far vertex has one neighbor in each of the five leaf rows $L_x$ ($x\in F$). The leaf rows and the far rows all have size 55. The [order-11 normalizer obstruction](ORDER11-NORMALIZER.md) excludes a Hoffman–Singleton fixed graph for any order-five element outside $H$ in the rotating branch. Its [quotient corollary](ORDER11-NORMALIZER.md) leaves four far rows stabilized by the complement, with $\operatorname{tr}(DT^j)=28$ for $1\le j\le4$, where $T$ is the induced rotation of the rows. The trace value can equivalently be read from the $f=4$ line of the [stage-4 trace table](ORDER275-ORBIT-CONSTRAINTS.md#2-complement-orbits-and-the-two-trace-candidates).

On a stabilized free $H$-row the complement acts affinely, multiplying the $K$-coordinate by some $\mu$ of order five in $\mathbf F_{11}^*$ and translating the central coordinate. A translate by $z^a$ cancels the central translation for exactly one $a$, giving five fixed points in that row. There are no fixed points on $F$ or on the leaf rows for any outside element. Thus four classes fix one row's pentagon each, and one class is fixed-point-free. Taking the generator of its line that moves $F$ by one edge, label this fixed-point-free element $t$. Then $g_a=tz^a$ gives all five conjugacy classes over the coset $Ht$ (each of size 11). Necessarily $g_a$ fixes a pentagon in $U_a$ for $a\ne0$. That pentagon is a free transitive $Z$-set since $Z$ commutes with $g_a$ and acts freely off $F$. Every row has internal valency at most two (two distinct inverse pairs in a cyclic Cayley graph give a quadrangle), so each $U_a$ has just the internal labels of its fixed pentagon. Denote this central inverse pair $z^{\pm s_a}$. Two of the four rows have color $\pm1$, and two color $\pm2$: for each color the seven total occurrences leave exactly two stabilized rows modulo five.

## Comparing displacement of $g_a$ and $g_a^2$

On a stabilized row $U_i$, use a base vertex fixed by $g_i$. The action of $g_a$ in coordinates is $(u,v)\mapsto(\mu u,v+a-i)$. Its $j$th power sends vertices to neighbors in that row exactly when $u=0$ and $j(a-i)=\pm s_i$ in $\mathbf F_5$ (for $j=1,2$). Write $d_a$ for the number of such rows at $j=1$ and $e_a$ for the number at $j=2$. Thus $d_a+e_a=4-[a\ne0]$. There are five vertices per contributing row. On $F$ the contributions are respectively five and zero.

The ten moving far $G$-orbits are free (five free $H$-orbits in each, and their size is $|G|$). The 275 leaves likewise form one free $G$-orbit. In each free orbit, the induced graph is a Cayley graph of $G$: a vertex with coordinate $x$ is displaced to a neighbor by $g$ if $x^{-1}gx$ belongs to the base vertex's label set. Each label conjugate to $g_a$ or $g_a^2$ contributes exactly 25 vertices, since the centralizer of these elements has order 25. In the leaf orbit there are no internal edges for the coset $Ht$ since their endpoints would lie in leaf sets of adjacent pentagon vertices, creating a quadrangle. Between leaf sets of pentagon vertices at distance two there is a perfect matching: a leaf and the other pentagon vertex have exactly one common neighbor, which must be in the other leaf set. Thus the leaf orbit contributes nothing to $a_1(g_a)$; for $a_1(g_a^2)$ it contributes 25 in exactly one class $h$, since its internal valency is two, with one base neighbor in each of $Ht^2,Ht^3$.

Use $a_1(g_a)=a_1(g_a^2)$ modulo 25. It gives $1+d_a\equiv e_a\pmod5$. For $a\ne0$ this forces $d_a=1,e_a=2$, and for $a=0$ it forces $d_0=4,e_0=0$. Every row therefore contributes to $d_0$, proving $s_i=\pm i$ as inverse pairs.

Let $N_a$ count the regular far internal labels over $Ht$ in the class of $g_a$ (sum over all ten free orbits), and $M_a$ count the labels over $Ht^2$ in the class of $g_a^2$. Then
\[
 a_1(g_0)=25+25N_0,\qquad a_1(g_a)=10+25N_a\quad(a\ne0).
\]
The four stabilized rows contribute 8 to $\operatorname{tr}(DT)$, and each moving row cycle contributes five times the number of its internal labels over $Ht$ (or over $Ht^{-1}$, which is equal by inversion). Hence $\sum_a N_a=(28-8)/5=4$; likewise $\sum_a M_a=4$. The character congruence gives $N_0\equiv1\pmod3$ and $N_a\equiv0\pmod3$ for $a\ne0$. This gives precisely the two displayed profiles as necessary alternatives. Exact power invariance gives
\[
 M_a=N_a+[a=0]-[a=h].
\]
Nonnegativity of $M_h$ forces $h=0$ or $h=a_*$, as claimed.

## The four stabilized rows

Let $i,j\ne0$ be distinct. A block from $U_i$ to $U_j$ is described by its $H$-label set: the neighbors in $U_j$ of the representative $(0,0)$ of $U_i$. Invariance under $t$ gives an affine action $(u,v)\mapsto(\mu u,v+i-j)$ on that block's labels. (The sign is negative if the opposite block orientation is chosen; it must be used consistently.) All its orbits have five labels. The Rayleigh bound $D\preceq7I+(5/6)J$ on the sum of the two row indicators gives $D_{ij}\le6$, since $D_{ii}=D_{jj}=2$. Thus $D_{ij}$ is 0 or 5. If it is five, the orbit of labels must have $u\ne0$, for otherwise a vertex outside a pentagon would have five neighbors in it. In a girth-five graph such a vertex has at most one neighbor in a pentagon (all pairs in it have distance at most two). If $i,j$ have the same color then any cross edge would give a quadrangle with its translate by $z^{s_i}$ and the two internal edges. So $X_{ij}=D_{ij}/5$ (off diagonal) is bipartite between the two colors.

Suppose $i$ has two neighbors $j,l$ in $X$. Set $\delta=i-j$ and $\delta'=i-l$. Consider two-step paths from the representative of $U_i$ through $U_j$ back to $U_i$. For each nonzero prescribed central difference $c$, the five ordered pairs of distinct block labels with that central difference have $K$-differences in one coset of $(\mathbf F_{11}^{*})^2$: with labels $(u\mu^k, v+k\delta)$, their differences in the orientation with central coordinate $c$ are
\[
 u\mu^k(\mu^{c/\delta}-1),\qquad k\in\mathbf F_5.
\]
The paths through $U_l$ must give the *other* coset for each $c$, or a pair of vertices has two common neighbors. Let $\chi$ be the quadratic character of $\mathbf F_{11}^*$. Therefore the sign vectors $(\chi(1-\mu^{c/\delta}))_{c=1}^4$ and $(\chi(1-\mu^{c/\delta'}))_{c=1}^4$ must be equal up to a common overall sign, after factoring out the two base $u$ signs and the common sign $\chi(-1)$. It suffices to tabulate for $\mu=3$: replacing $3$ by $3^j$ permutes the coordinates $c$ for all rows simultaneously. The rows for $\delta=1,2,3,4$ respectively are
\[
 (++--),\quad(-+-+),\quad(+-+-),\quad(--++).
\]
Because $\delta\ne\delta'$, only opposite differences can agree up to sign. This forces $2i=j+l$. But the two neighbors have the opposite color from $i$, so they are $j$ and $-j$, giving $2i=0$, a contradiction. This proves that $X$ is a matching.

Two additional consequences are useful for a label lift. For an edge $ij$ of $X$, the size-five cross label set $B$ has one label over each point of a nonzero multiplicative coset $Q$ of squares in $\mathbf F_{11}^*$. The possible endpoints for a direct edge and for two-step walks through $U_i$ or $U_j$ at the two ends are exactly the five translated blocks $B$, $B\pm(0,s_i)$, $B\pm(0,s_j)$. Since the two colors differ, these fill $Q\times\mathbf F_5$ completely. Consequently every two-step path from a base vertex in $U_i$ to $U_j$ through a different row must end at $K$-coordinate in $\mathbf F_{11}\setminus Q$ in these charts. This is a necessary local cut, including for paths through leaves. Also, when $X$ has two edges, let $f$ be $+1$ on the two rows of one edge, $-1$ on the two rows of the other, and zero elsewhere. The Rayleigh quotient of $D$ on this vector is $7$ and it is orthogonal to constants, so $Df=7f$. The lift to the original graph also has eigenvalue $7$ since the leaf entries to the four rows are all $1$ and $F$ has no far neighbors.

## Compressed orbit-matrix test

Let $V$ be the $4\times10$ mixed block, with each entry counting neighbors from a stabilized row into one of the five $H$-rows of a moving cycle. Let $C$ be the symmetric $10\times10$ matrix of neighbors between whole moving cycles. The compressed quotient is
\[
 \begin{pmatrix}2I+5X&5V\\V^\top&C\end{pmatrix}.
\]
The following nonnegative integer system was tested, with $X$ a matching of size 0, 1 or 2 on the four rows:
\[
\begin{aligned}
 V\mathbf1&=10\mathbf1-X\mathbf1, &VV^\top&=10I+10J-5X-5X^2,\\
 C\mathbf1&=52\mathbf1-V^\top\mathbf1, &VC+(3I+5X)V&=50J,\\
 C^2+C+5V^\top V&=56I+250J, &\operatorname{tr}C&=30.
\end{aligned}
\]
The first five conditions follow by compressing the row sum and quadratics for $D$; for the last, the projector onto the $T$-invariant space gives trace $(78+4\cdot28)/5=38$, of which $8$ is stabilized. Every $C_{jj}$ is even and at most $10$ by the Rayleigh bound on the five rows of a cycle, which gives $C_{jj}\le 67/6$. At least seven $C_{jj}$ are positive: $D$ has 35 positive diagonal entries not on the four stabilized rows, partitioned into moving cycles of five. The count 35 is $(78-8)/2$. Each of the two central colors occurs in exactly one moving cycle (five of the seven original rows). Such a cycle must have $C_{jj}=2$: a Cayley graph on the regular $G$-orbit cannot contain another inverse pair along with a central one, which would give a quadrangle by commutation. For its own color the mixed coordinates are zero, by the same simultaneous central translate quadrangle as in the stabilized block. Thus there must be distinct marked columns, each with $C_{jj}=2$ and zero $V$-coordinates in the two stabilized rows of its color. No cap specific to the pointwise branch is imposed on mixed column sums.

For each matching size, fix the row representatives so the colors are $\{0,2\}$ and $\{1,3\}$, and take the matching edges successively $(0,1)$, $(2,3)$. Any colored matching is equivalent to its representative under separate permutations of each color. Canonical keys then identify blocks only by column permutations and the permutations of rows preserving the matching and unordered color partition. The results were:

| Edges of $X$ | Column-sorted $V$ | Canonical $V$ | Pass distinct zero-pattern markers | Canonical $V$ admitting $C$ |
|---:|---:|---:|---:|---:|
| 0 | 25,917 | 3,377 | 3,202 | 13 |
| 1 | 2,383 | 1,195 | 1,122 | 35 |
| 2 | 51 | 21 | 19 | 6 |

For all three sizes, feasibility of the displayed relaxation was checked by retained witness matrices. The implementation keeps one $C$ per surviving $V$ rather than enumerating all $C$. For **these 54 witnesses only**, exact convolution of the cyclic phase autocorrelations shows all 54 pass the one-row-at-a-time phase conditions including the summed diagonal and phase traces; none passes the separate stronger pilot which requires all four nonzero phases of every moving-to-moving block to be equal in a common chart. This equality is not necessary for a group action, and even its failure here is not claimed for other $C$. No unconstrained 54-row quotient or graph lift was found or excluded.

### Finite search completeness and replay

Each $V$ row is generated by its remaining row sum, squared norm, and dot products with already chosen rows; lexicographic column order loses no blocks. An entry is at most three because an entry $4$ gives squared norm at least $16+(10-\deg(i)-4)>20-5\deg(i)$. To compute a column $c$ of $C$, the rows of $L$ are $\mathbf1^\top$ and the rows of $V$ (omitting the fourth row when $X$ is a two-edge matching, by the eigenvector relation above). The row-sum and mixed equations give $LC=B_0$. Here $L$ has full row rank (its Gram matrices and inverse numerators are fixed by the moments), and its row space is $C$-invariant since the rows of $B_0$ lie in it. Set $P=I-L^\top(LL^\top)^{-1}L$ and $C_0=L^\top(LL^\top)^{-1}B_0$. On the complement, $C^2+C=56I$; hence
\[
 |C_{ij}-(C_0)_{ij}+P_{ij}/2|^2\le (15/2)^2 P_{ii}P_{jj}.
\]
All tests are integer after clearing denominators. Meet-in-the-middle matches the exact linear sums and the norm equation $\|c\|^2+c_j=306-5\|V_{*,j}\|^2$. The search assembles a column from each domain, imposing symmetry and the quadratic dot-product equation on every pair, the stated diagonal constraints, and the two marker placements. An alternative safe coordinate bound uses $|c_i-(C_0)_{ij}|^2\le P_{ii}(306-5\|V_{*,j}\|^2-\|(C_0)_{*,j}\|^2)$, from the linear constraints, norm and $c_j\ge0$. This bound replayed the same survivor keys for sizes 1 and 2; the size-0 run was stopped at 120 s and is not claimed as a second reproduction. Both variants share the same search routine.

The independent Python verifier recovers the $V$ counts by enumerating multiset row permutations on supports, directly evaluates every scalar identity on the 54 retained witnesses, and checks the phase pilots. For those pilots an off-diagonal phase entry is bounded by 7 (an $H$-label set of size $b$ has $b(b-1)$ distinct nonzero differences in $H$ by girth, so $b(b-1)\le54$). For the marginal test it convolves the norm and autocorrelations for cyclic shifts one and two for each moving row, conserving the compressed sum of each block. It uses the [Stage 6 phase routine](code/stage6_phase.py) for computing those local choices. For the equal-phase pilot the nontrivial Fourier block is an integer symmetric matrix $E$ whose entries are phase zero minus phase one. It must satisfy $E^2+E=56I$. The verifier enumerates its possible rows by norm, and imposes the quadratic cross-row dot products and symmetry. These tests are not a second search over all $C$.

```sh
mkdir -p .scratch/stage10
nice -n 10 g++ -O3 -std=c++20 -Wall -Wextra code/stage10_rotating.cpp -o .scratch/stage10/rotating
for m in 0 1 2; do
    nice -n 10 .scratch/stage10/rotating "$m" > "data/stage10/compressed-$m.txt" 2> "data/stage10/compressed-$m.log"
done
OPENBLAS_NUM_THREADS=1 nice -n 10 python3 -B code/stage10_verify.py --all-rows --phases
nice -n 10 "$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean" code/Stage10Rotating.lean
```

[Receipts and hashes](data/stage10/). Lean verifies the two small mod-5 deductions, the five residue counts, and the finite quadratic-character sign table, not the graph reduction or exhaustive matrix search. No independent mathematical review of the written proof or human expert verification has taken place.
