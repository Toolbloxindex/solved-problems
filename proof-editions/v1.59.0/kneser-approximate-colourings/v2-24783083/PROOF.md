# A sharp $1/70$ monochromatic-edge bound for five colours on $KG(4k,k)$ at even $k$

## Source and exact scope

For $k\ge1$ let $G_k=KG(4k,k)$ have as vertices the $k$-subsets of a $4k$-element ground set, with an edge between disjoint subsets. The 2024 MathOverflow problem asks whether for every fixed $\varepsilon>0$, every sufficiently large $k$ admits a five-colouring with at most an $\varepsilon$ fraction of monochromatic edges. It also asks the corresponding problem for other fixed palette sizes. [Original MathOverflow problem](https://mathoverflow.net/questions/471291)

**Theorem.** Every five-colouring of $G_k$ for positive even $k$ has at least $1/70$ of its edges monochromatic, and equality is attained at $k=2$. For every fixed positive integer $q$, there is a positive lower bound on the monochromatic fraction that applies to every $q$-colouring for sufficiently large $k$.

## Proof

### The five-colour bound

An intersecting family of two-element sets either has a common point or has at most three members. In fact, take two distinct members $\{a,b\},\{a,c\}$. If there is no common point, some member misses $a$ and must equal $\{b,c\}$. A two-element set meeting all three pairs lies wholly in $\{a,b,c\}$.

Let a five-colouring of $KG(8,2)$ have $b$ monochromatic edges. Delete one endpoint of each such edge. At most $b$ of the 28 pair vertices are deleted, and the remaining classes are intersecting. Choose the $s$ surviving classes of size at least four and remove one common ground point for each. At least $8-s$ ground points remain. At least $\binom{8-s}{2}-b$ of their pairs survived the vertex deletions. They use only the other $5-s$ classes, with at most three pairs per class, so
$$
b\ \ge\ \binom{8-s}{2}-3(5-s).
$$
The six values for $s=0,1,\ldots,5$ are $13,9,6,4,3,3$. Hence $b\ge3$. To attain three, assign each pair meeting any of four distinguished ground points the colour of its first such point. Assign the six pairs on the other four points the fifth colour. The first four classes are stars, and the fifth contains exactly three disjoint pairs of pair vertices.

Write $k=2t$ with $t\ge1$. Partition the ground set into eight blocks of size $t$. Send a pair of block labels to the union of the corresponding blocks. This embeds $KG(8,2)$ in $G_k$: the unions have size $k$ and are disjoint exactly when the pairs of labels are disjoint. The small graph has $\binom{8}{2}\binom{6}{2}/2=210$ edges. For every permutation of the ground set, the permuted copy has at least three monochromatic edges.

A uniformly chosen permutation sends any given edge of the copy to a uniformly chosen edge of $G_k$. Indeed a bijection of two disjoint pairs of $k$-sets may be formed from bijections on their two parts and on the respective complements. Thus if $p$ is the fraction of monochromatic edges, the average number of monochromatic edges in the permuted copy is $210p$. This average is at least three, proving $p\ge1/70$. The same fraction results with ordered edges because each edge then contributes twice. This rules out arbitrarily small monochromatic fractions along the positive even ranks.

### Every fixed palette size

For $q=1$, every edge is monochromatic. For $q\ge2$ put $r=q-1$ and let $H=KG(3r,r)$. By Lovász's Kneser colouring theorem, $\chi(H)=3r-2r+2=q+1$. For $k\ge3r$, choose $3r$ disjoint blocks of size $u=\lceil k/r\rceil$ in the $4k$-element ground set. This is possible because $3ru\le3k+3(r-1)\le4k$. For each $r$-subset of the block labels, take an arbitrary $k$-set in the union of its blocks, which has size $ru\ge k$. Images of adjacent vertices are disjoint, so this is a graph homomorphism $H\to G_k$.

For any $q$-colouring of $G_k$, composing the permuted homomorphism with the colouring gives at least one monochromatic edge of $H$ for every permutation. Each individual edge of $H$ has a uniform image among the edges of $G_k$. The same expectation argument gives $p\ge 1/|E(H)|$. This refutes the approximate-colouring statement for each fixed number of colours. [Lovász's Kneser theorem](https://doi.org/10.1016/0097-3165(78)90022-5)

For five colours, one may take $H=KG(10,3)$, which has chromatic number six and $\binom{10}{3}\binom{7}{3}/2=2100$ edges. Since $10\lceil k/3\rceil\le10(k+2)/3\le4k$ for $k\ge10$, the same argument gives $p\ge1/2100$ throughout that range. The problem also describes a separate application involving orientations on four-cliques. Its existence problem remains open in this work.

## Verification

[Verification record](https://github.com/Toolbloxindex/solved-problems/blob/v1.59.0/results/kneser-approximate-colourings/WrittenVerification.json) · [Independently reviewed written proof](https://github.com/Toolbloxindex/solved-problems/blob/v1.59.0/results/kneser-approximate-colourings/PROOF.md)
