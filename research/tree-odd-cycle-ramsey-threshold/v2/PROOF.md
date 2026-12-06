# Two explicit tree–odd-cycle Ramsey threshold bounds and the exact value nine at cycle length 13

## Result

For odd $m\ge5$, let $f(m)$ be the least threshold such that $R(T_n,C_m)=2n-1$ for every tree on $n\ge f(m)$ vertices. Then

$$f(m)\le\min\!\left\{\left\lceil \frac{2+\sqrt2}{4}m\right\rceil,\ m-1-\left\lfloor\frac{\sqrt{8m+9}-1}{4}\right\rfloor\right\}.$$

The exact values are $f(5)=3$, $f(7)=5$, $f(9)=6$, $f(11)=7$ and $f(13)=9$. Also $10\le f(15)\le11$. The block criterion below gives a sufficient condition for other orders in the long-cycle range.

## Source and scope

Original question by Burr, Erdős, Faudree, Rousseau and Schelp. Conjecture 1 by Ting Huang, Yanbo Zhang and Yaojun Chen. The exact threshold at cycle length 15 and the finite range left open by Lin and You’s eventual theorem remain open in this edition. The two explicit bounds complement the sharp eventual theorem. [Burr et al., p. 511](https://www.renyi.hu/~p_erdos/1982-28.pdf#page=11), [Huang, Zhang and Chen, Conjecture 1](https://arxiv.org/html/2607.17831v1#S1), [Lin and You, Theorem 1.3 and concluding remarks](https://arxiv.org/html/2609.00944v2).

## Proof

### Block criterion

Suppose $m=2k+1$ is odd, $n+3\le m\le 2n-\lfloor n/2\rfloor$, and $m\ge9$. Define
$$
 N=2n-1,\qquad Q=\lfloor n/2\rfloor-1,\qquad D=n(n-1)+\lfloor n/2\rfloor+1,
 \qquad h(b,m,j)=\binom{m-j}{2}+j(b-m+j).
$$
If
$$
 D-\binom{q+1}{2}>h(N-q,m,j)
 \qquad (q\in\{0,Q\},\ j\in\{3,k-1\}),
 \tag{1}
$$
then $R(T_n,C_m)=2n-1$ for every $n$-vertex tree $T_n$.

### Proof of the block criterion

The lower bound is the coloring with two disjoint red $(n-1)$-cliques and blue edges between them. For the upper bound suppose a coloring on $N$ vertices avoids a fixed red $T_n$ and a blue $C_m$. If $T_n$ is a star, the blue minimum degree is at least $n>N/2$. Bondy's pancyclicity corollary yields $C_m$. For a nonstar, the Erdős–Sós theorem bounds the average red degree by $n-2$. Its equality theorem for a nonstar requires a disjoint union of $(n-1)$-cliques, and $n-1$ does not divide $2n-1$ for $n\ge3$. Consequently the blue graph $B$ has $e(B)>nN/2$, hence $e(B)\ge D$. [John Adrian Bondy, pancyclicity corollary, p. 83](https://www.sciencedirect.com/science/article/pii/0095895671900165), [David R. Wood, Theorem 1](https://arxiv.org/html/2609.17877v1#S1), [Oliver Riordan and Alex Scott, Theorem 2 and §4](https://arxiv.org/html/2609.15893v3#S4).

Let $W$ be the vertex set of a largest blue block, with bridges counted as blocks of order two. Write $b=|W|$ and $q=N-b$. The sum of $|V(F)|-1$ over the blocks $F$ of $B$ is $N$ minus the number of components. This follows by successively removing leaf blocks from each component's block-cut tree. If every block has order at most $n$, then the edge count is at most $n(N-1)/2=n(n-1)$ by summing $\binom{|V(F)|}{2}\le n(|V(F)|-1)/2$ over blocks. Thus $b\ge n+1$. Every vertex outside $W$ has at most one blue neighbor in $W$, because adjoining a vertex with at least two neighbors to a 2-connected graph preserves 2-connectivity.

Write $a$ for the size of a smaller bipartition class of $T_n$. If $q\ge a$, place that class into distinct vertices outside $W$. Every vertex of the other class has at most $a$ forbidden images in $W$, since each placed neighbor forbids at most one image. At least $b-a\ge n-a$ images are available for each, so they can be placed greedily. Hence $q\le a-1\le Q$, which gives $b\ge 2n-\lfloor n/2\rfloor\ge m$.

There are at most $\binom q2+q$ edges outside the block, so $e(B[W])\ge D-\binom{q+1}{2}$. The block has more than $b^2/4$ edges because
$$
 \frac{nN}{2}-\binom{q+1}{2}-\frac{(N-q)^2}{4}
 =\frac{N}{4}+q(n-1)-\frac{3q^2}{4}>0
$$
for $0\le q\le Q$. A bipartite graph on $b$ vertices has at most $b^2/4$ edges. Also $b^2/4>(b-1)^2/4+1$ since $b\ge9$. Brandt's theorem supplies every cycle length from three up to the circumference of $B[W]$. As $C_m$ is absent, its circumference is less than $m$. [Stephan Brandt, A sufficient condition for all short cycles, Theorem 2 in the author’s preprint](https://ftp.mi.fu-berlin.de/pub/math/publ/pre/1995/pr-a-95-24.ps), [journal article, pp. 63–66](https://www.sciencedirect.com/science/article/pii/S0166218X97000322).

For each fixed $j$, the difference $D-\binom{q+1}{2}-h(N-q,m,j)$ is concave in $q$, so (1) makes it strictly positive throughout $[0,Q]$. The odd case of the stability theorem of Füredi, Kostochka, Luo and Verstraëte now puts $B[W]$ inside one of $H_{b,m,2}$ and $H_{b,m,k}$ on the same vertex set. In $H_{b,m,j}$ the clique has order $m-j$, the remaining vertices form an independent set, and every edge between the two sets meets a distinguished set of $j$ clique vertices. [Zoltán Füredi, Alexandr Kostochka, Ruth Luo and Jacques Verstraëte, §§1–2, Theorem 2.2](https://arxiv.org/pdf/1704.02866#page=3).

- If $B[W]\subseteq H_{b,m,2}$, let $U$ be the $m-4$ clique vertices outside the distinguished pair. The union of the model's independent set and the vertices outside $W$ has size $N-(m-2)=2n+1-m\ge a$. Place the smaller class there. Among the placed vertices, only those outside $W$ can forbid images in $U$, at most $q$ per target vertex. Each remaining vertex has at least $m-4-q\ge n-a$ eligible images in $U$ because $m\ge n+3$ and $q\le a-1$. Greedy placement gives the tree.
- If $B[W]\subseteq H_{b,m,k}$, the model has an independent set of order $b-k$: take its independent part and the one clique vertex outside the distinguished $k$. Together with the $q$ exterior vertices this gives a set of order $s=N-k$ with at most $\binom{q+1}{2}$ blue edges. Its induced red graph has average degree at least $s-1-q(q+1)/s>n-2$. Indeed $k\le (3n-1)/4$ since $m\le\lfloor(3n+1)/2\rfloor$, so $s\ge (5n-3)/4$ and
  $$
  s(s-n+1)-q(q+1)
     \ge \frac{(5n-3)(n+1)}{16}-\frac{n(n-2)}4
     =\frac{n^2+10n-3}{16}>0.
  $$
  The Erdős–Sós theorem embeds $T_n$ in this red graph.

Both possibilities contradict a missing red tree. This proves Theorem 2.

### Explicit bound and small values

For any odd $m\ge5$ and $n\ge m-2$, Erdős–Sós alone makes $e(B)\ge n(2n-1)/2$ when the red tree is absent. On $2n-1$ vertices the extremal number for $C_m$ is $n(n-1)$ for $n\ge m-1$ and $n(n-1)+1$ for $n=m-2$. In the second case the two cactus blocks in equation (1) have orders $m-1=n+1$ and $m-3=n-1$. Both extremal numbers are strictly below $n(2n-1)/2$ since $n\ge3$. Thus the Ramsey equality holds throughout this short-cycle range. [Füredi and Gunderson, Theorem 1 and equation (1)](https://arxiv.org/pdf/1310.6766#page=3), [Wood, Theorem 1](https://arxiv.org/html/2609.17877v1#S1).

Set $c=(2+\sqrt2)/4$ and suppose $n\ge\lceil cm\rceil$. The remaining case has $m\ge n+3$. Here $n\ge 4m/5$ gives $m\le 2n-\lfloor n/2\rfloor$ and these bounds imply $m\ge9$. We check both values of $j$ in (1).

For $j=k-1=(m-3)/2\ge n/2$, the difference in (1) at $q$ is its value at zero plus $q(j-(q+1)/2)\ge0$. At zero the difference equals
$$
 n^2-mn+m^2/8+2n+\lfloor n/2\rfloor-25/8>0.
$$
The quadratic is nonnegative for $n\ge cm$, since $c$ is the larger root of $x^2-x+1/8=0$, and the remaining term is positive for $n\ge2$.

For $j=3$, substitution gives the difference
$$
 n^2-7n+\lfloor n/2\rfloor-11-m^2/2+13m/2
 +3q-q(q+1)/2.
$$
Using $m\ge n+3$, $\lfloor n/2\rfloor\ge(n-1)/2$ and $q(q+1)\le n^2/4$ bounds it below by $7n^2/8-m^2/2+8>0$ for $n\ge4m/5$. This proves the claimed uniform bound.

The finite checks use the minima over $j\in\{3,k-1\}$ at the two endpoints. The short-cycle argument covers the higher tree orders shown below.

| $(m,n)$ | $D$ | $Q$ | Margin at $q=0$ | Margin at $q=Q$ |
|---|---:|---:|---:|---:|
| $(13,9)$ | 77 | 3 | 4 | 13 |
| $(13,10)$ | 96 | 4 | 13 | 23 |
| $(15,11)$ | 116 | 4 | 8 | 22 |
| $(15,12)$ | 139 | 5 | 19 | 34 |

Below the conjectured threshold take $n=\lceil(2m-1)/3\rceil-1$. Form a red graph by joining a clique of order $\lfloor n/2\rfloor-1$ to an independent set of order $m-1$. It has no $P_n$ since a path has at most $2(\lfloor n/2\rfloor-1)+1<n$ vertices. Its blue graph consists of a clique of order $m-1$ and isolates. The host has at least $2n-1$ vertices, equivalently $m-1+\lfloor n/2\rfloor\ge2n$, which follows from $3n\le2m-2$ with integral rounding. Restricting to $2n-1$ yields $f(m)\ge\lceil(2m-1)/3\rceil$. This gives the stated exact value and the lower bound for $f(15)$.

### Square-root bound and first-edition finite deductions

The following proof appeared in the first edition on 6 December 2026. The block criterion independently covers the values at 9 and 11. For 5 and 7, the short-cycle bound above and the path obstruction already give equality. The nonstar result at 5 also follows using a five-cycle with a pendant edge. [Correia, version 1](https://doi.org/10.5281/zenodo.24900666), [Lortz and Mengersen, Theorem 2.1, p. 334](https://bibliotekanauki.pl/articles/59604085.pdf#page=4).

#### Uniform upper bound

Set $x_m=\lfloor(\sqrt{8m+9}-1)/4\rfloor$. For $n\ge m-1-x_m$, color the edges of $K_N$, where $N=2n-1$, and suppose the red graph lacks a fixed $T_n$. The sizes considered below satisfy $m\le N$. If $T_n$ is a star, the blue minimum degree is at least $n>N/2$, so Bondy's pancyclicity corollary gives a blue $C_m$. [Bondy, Corollary, p. 83](https://www.sciencedirect.com/science/article/pii/0095895671900165).

For a nonstar $T_n$, Erdős–Sós bounds the red edge count by $(n-2)N/2$. By the equality theorem, equality would require a union of disjoint $(n-1)$-cliques. This is impossible because $N=2(n-1)+1$ and $n\ge3$. The blue edge count is therefore at least
$$
\left\lfloor\frac{nN}{2}\right\rfloor+1=n(n-1)+\lfloor n/2\rfloor+1.
$$
[Wood, Theorem 1](https://arxiv.org/html/2609.17877v1#S1) · [Riordan and Scott, Theorem 2](https://arxiv.org/html/2609.15893v3#S4).

For $n\ge m-1$, this exceeds the odd-cycle extremal number $\lfloor N^2/4\rfloor=n(n-1)$. For $n<m-1$, write $x=m-1-n\ge1$. The hypothesis is equivalent to $2x^2+x\le m+1$, or $2x^2\le n+2$. These inequalities give $n\ge x+2$ and $x\le\lceil n/2\rceil$. For $x=1$ use $m\ge5$. For $x\ge2$ use $n\ge2x^2-2$. In particular $m\le N\le2m-5$. In this range the odd-cycle extremal number is
$$
\binom{m-1}{2}+\binom{2n-m+1}{2}
=n(n-1)+x^2\le n(n-1)+\lfloor n/2\rfloor+1.
$$
If the blue graph avoids $C_m$, it must be extremal. A split extremizer $H_1(N,(m-1)/2)$ has an independent set of order $N-(m-1)/2\ge n$ and hence gives a red $T_n$. The other type consists of two cliques sharing one vertex, one clique $W$ of order $m-1$. There are $n-x\ge\lfloor n/2\rfloor$ vertices outside $W$ and each has at most one blue neighbor in $W$. Put the smaller tree bipartition class, of size $a$, outside $W$. Each of the remaining $n-a$ vertices has at least $m-1-a\ge n-a$ eligible red images in $W$, so distinct images can be chosen greedily. This again gives a red $T_n$. [Füredi and Gunderson, Theorem 1 and equations (1)–(2), PDF p. 3](https://arxiv.org/pdf/1310.6766#page=3).

The same placement works if a putative counterexample in the conjectured threshold range has a blue Hamilton-connected subgraph $W$ of order $m-1$ and $m\ge n+1$. Two blue neighbors in $W$ of any outside vertex would close a spanning path in $W$ into a $C_m$. There are $2n-m\ge\lfloor n/2\rfloor$ vertices outside $W$ when $n\ge\lceil(2m-1)/3\rceil$.

#### Lower bounds and exact small thresholds

The coloring with red $K_{n-1}\sqcup K_{n-1}$ on $2n-2$ vertices yields $R(T_n,C_m)\ge2n-1$, since its blue graph is bipartite. For the lower bound on $f(m)$ let $n=\lceil(2m-1)/3\rceil-1$. Join a red clique of order $\lfloor n/2\rfloor-1$ to a red-independent set of order $m-1$. Red paths have at most $2(\lfloor n/2\rfloor-1)+1<n$ vertices, and the blue nontrivial component is $K_{m-1}$. There are at least $2n-1$ vertices because $3n\le2m-2$. Restriction to $2n-1$ vertices shows $f(m)>n$. This is the obstruction underlying the lower threshold from the odd path–cycle formula. The upper and lower bounds coincide at $m=5,7,9$. [Faudree, Lawrence, Parsons and Schelp, odd-cycle case, pp. 269–277](https://www.sciencedirect.com/science/article/pii/0012365X74901228).

For $m=11$ the uniform bound gives $f(11)\le8$, so take $n=7$. The star case follows from Bondy's corollary. On 13 vertices, seven red degrees of at least six force every seven-vertex tree other than $P_7$ by Piguet and Stein's diameter-five theorem. The median-degree path theorem of Bazgan, Li and Woźniak forces $P_7$ under the same hypothesis. Thus in a coloring avoiding a fixed red $T_7$, there is a set $W$ of seven vertices of blue degree at least seven. [Piguet and Stein, Theorem 2, PDF p. 2](https://arxiv.org/pdf/0712.3382#page=2) · [Bazgan, Li and Woźniak, Theorem 4, author copy p. 3](https://www.lamsade.dauphine.fr/~bazgan/Papers/JGT00.pdf#page=3).

This supplies the finite-order input of Lin and You's Proposition 4.2, Step 1. Complete $W$ to a blue clique. Each added edge has endpoint blue degree sum at least 14 before the addition. Lemma 4.4 reverses these additions while preserving a cycle of length at least 11 through $W$, and Lemma 4.5 would give a blue $C_{11}$ in the original graph. Hence the completed graph has no such long cycle through $W$. The ear forest of Lemma 4.1 then uses at most $11-7-1=3$ internal vertices and leaves at least three free vertices. Its partition of the clique endpoints has at least four classes, enough for Lemma 4.6 to place the smaller tree part and the nonleaves on the larger side, as in Step 3. If $b_0$ nonleaves have been placed on the larger side, Claim 2 leaves at least $5-b_0$ candidates in every nonempty union of leaf lists after deleting those images. This suffices for the $7-a-b_0$ remaining leaves by Hall, since $2\le a\le3$ for a nonstar. The red embedding in the completed coloring also exists in the original coloring. The lower bound gives $f(11)\ge7$. [Lin and You, §4, Lemmas 4.1 and 4.4–4.6 and Proposition 4.2, Steps 1–3](https://arxiv.org/html/2609.00944v2#S4).

## Verification

Written proofs with independent machine review. Human expert and Lean verification of the Ramsey theorems are pending. [Replay](REPLAY.md).

## Credits and license

OpenAI Codex (GPT-6, session model variant unspecified) derived the proofs and wrote the software on 6 December 2026. Separate Codex sessions independently checked the proofs, literature and finite computations. Codex prepared the consolidated exposition and reproduced the arithmetic and embedding checks.

Third-party Lean provenance — [tadamcz/erdos548](https://github.com/tadamcz/erdos548), Apache-2.0.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
