# An explicit bound for tree–odd-cycle Ramsey thresholds and exact values at lengths 5, 7, 9 and 11

**Theorem.** For odd $m\ge5$, let $f(m)$ be the least integer such that $R(T_n,C_m)=2n-1$ for every tree $T_n$ on $n\ge f(m)$ vertices, with ordinary subgraph copies. Then for every odd $m\ge5$,
$$
f(m)\le m-1-\left\lfloor\frac{\sqrt{8m+9}-1}{4}\right\rfloor.
$$
Moreover, $f(5)=3$, $f(7)=5$, $f(9)=6$, and $f(11)=7$.

## Source and scope

Burr, Erdős, Faudree, Rousseau and Schelp asked for the threshold in 1982. Huang, Zhang and Chen conjecture $f(m)=\lceil(2m-1)/3\rceil$ for all odd $m\ge5$. Lin and You prove that value for all sufficiently large odd $m$, with an unspecified cutoff. The explicit baseline $f(m)\le m-1$ follows from Zhang, Broersma and Chen's Theorem 6 and Wood's Erdős–Sós theorem. The bound here lowers that explicit guarantee for every odd $m\ge5$. For example, at $m=13$ it gives $f(13)\le10$, leaving the case of nine-vertex trees. [Burr et al., p. 511, after Corollary 15](https://www.renyi.hu/~p_erdos/1982-28.pdf#page=11) · [Huang, Zhang and Chen, Conjecture 1](https://arxiv.org/html/2607.17831v1#S1) · [Lin and You, Theorem 1.3, Corollary 1.4 and concluding remarks](https://arxiv.org/html/2609.00944v2) · [Zhang, Broersma and Chen, Theorem 6](https://ris.utwente.nl/ws/portalfiles/portal/6470256/DM-paper.pdf#page=2) · [Wood, Theorem 1](https://arxiv.org/html/2609.17877v1#S1).

The $C_5$ threshold also follows from prior results. Lortz and Mengersen cover nonstars of order at least four using $K_{1,2,3}$, which contains $C_5$. Bondy's corollary covers stars of order at least three, and the path obstruction below gives the lower threshold. [Lortz and Mengersen, Theorem 2.1, p. 334 (2023)](https://bibliotekanauki.pl/articles/59604085.pdf#page=4) · [Bondy, Corollary, p. 83 (1971)](https://www.sciencedirect.com/science/article/pii/0095895671900165).

## Proof

### Uniform upper bound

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

### Lower bounds and exact small thresholds

The coloring with red $K_{n-1}\sqcup K_{n-1}$ on $2n-2$ vertices yields $R(T_n,C_m)\ge2n-1$, since its blue graph is bipartite. For the lower bound on $f(m)$ let $n=\lceil(2m-1)/3\rceil-1$. Join a red clique of order $\lfloor n/2\rfloor-1$ to a red-independent set of order $m-1$. Red paths have at most $2(\lfloor n/2\rfloor-1)+1<n$ vertices, and the blue nontrivial component is $K_{m-1}$. There are at least $2n-1$ vertices because $3n\le2m-2$. Restriction to $2n-1$ vertices shows $f(m)>n$. This is the obstruction underlying the lower threshold from the odd path–cycle formula. The upper and lower bounds coincide at $m=5,7,9$. [Faudree, Lawrence, Parsons and Schelp, odd-cycle case, pp. 269–277](https://www.sciencedirect.com/science/article/pii/0012365X74901228).

For $m=11$ the uniform bound gives $f(11)\le8$, so take $n=7$. The star case follows from Bondy's corollary. On 13 vertices, seven red degrees of at least six force every seven-vertex tree other than $P_7$ by Piguet and Stein's diameter-five theorem. The median-degree path theorem of Bazgan, Li and Woźniak forces $P_7$ under the same hypothesis. Thus in a coloring avoiding a fixed red $T_7$, there is a set $W$ of seven vertices of blue degree at least seven. [Piguet and Stein, Theorem 2, PDF p. 2](https://arxiv.org/pdf/0712.3382#page=2) · [Bazgan, Li and Woźniak, Theorem 4, author copy p. 3](https://www.lamsade.dauphine.fr/~bazgan/Papers/JGT00.pdf#page=3).

This supplies the finite-order input of Lin and You's Proposition 4.2, Step 1. Complete $W$ to a blue clique. Each added edge has endpoint blue degree sum at least 14 before the addition. Lemma 4.4 reverses these additions while preserving a cycle of length at least 11 through $W$, and Lemma 4.5 would give a blue $C_{11}$ in the original graph. Hence the completed graph has no such long cycle through $W$. The ear forest of Lemma 4.1 then uses at most $11-7-1=3$ internal vertices and leaves at least three free vertices. Its partition of the clique endpoints has at least four classes, enough for Lemma 4.6 to place the smaller tree part and the nonleaves on the larger side, as in Step 3. If $b_0$ nonleaves have been placed on the larger side, Claim 2 leaves at least $5-b_0$ candidates in every nonempty union of leaf lists after deleting those images. This suffices for the $7-a-b_0$ remaining leaves by Hall, since $2\le a\le3$ for a nonstar. The red embedding in the completed coloring also exists in the original coloring. The lower bound gives $f(11)\ge7$. [Lin and You, §4, Lemmas 4.1 and 4.4–4.6 and Proposition 4.2, Steps 1–3](https://arxiv.org/html/2609.00944v2#S4).

## Credits and license

OpenAI Codex (GPT-6, session model variant unspecified) derived the proof, wrote the software and exposition, and independently reviewed the result in a separate session on 6 December 2026. The author takes responsibility for the content as published.

Third-party Lean provenance — [tadamcz/erdos548](https://github.com/tadamcz/erdos548), Apache-2.0.

Text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
