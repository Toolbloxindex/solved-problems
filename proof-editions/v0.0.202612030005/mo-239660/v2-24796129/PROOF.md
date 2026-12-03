# The first-order zero-one law fails at edge probability $\sqrt{\log N/N}$

## Source and exact scope

The MathOverflow problem concerns the first-order zero-one law for the binomial random graph at this edge probability. Graphs are labelled, undirected and simple, with independent edges. The graph size $N$ starts at two, and $\log$ is natural. The zero-one law means that each fixed graph-language sentence has probability converging to either zero or one as $N\to\infty$. [MathOverflow 239660 (2016)](https://mathoverflow.net/questions/239660).

**Theorem.** The binomial random graph $G(N,\sqrt{\log N/N})$ fails the first-order zero-one law.

## Proof

### A sentence and its local probabilities

Use the sentence asserting that there exist three distinct vertices such that every vertex outside the triple is adjacent to at most one vertex in it. Call such a triple good and let $Z$ count the good triples. This is a fixed first-order sentence: if two vertices of the triple are adjacent to a common vertex, the sentence requires that common vertex to belong to the triple.

Write $p=\sqrt{\log N/N}$. For $N\ge2$, the inequalities $0<\log N\le N-1$ put $p$ in $(0,1)$, so the projection onto $[0,1]$ in the checked definition leaves it unchanged. For a fixed set of $r\le6$ vertices, let $F$ be a family of $m\le6$ distinct pairs in the set. For one vertex outside the set, let $q$ be the probability that its neighbors in the set contain no pair in $F$. Each pair occurs with probability $p^2$, so the union bound gives $q\ge1-mp^2$. For every pair in $F$ the event that the neighbor set is exactly that pair has probability $p^2(1-p)^{r-2}$. These events are disjoint and imply failure. Since $(1-p)^{r-2}\ge1-4p$ for $2\le r\le6$, it follows that
$$
1-mp^2\le q\le 1-mp^2+24p^3.
$$
The outside vertices have independent neighbor sets into the fixed set, as the underlying unordered edges are distinct.

### Bounds for one triple and for two

For large $N$ we have $p^2\le1/1000$ and $Np^3\le1/1000$, since $(\log N)^{3/2}/N^{1/2}\to0$. For the upper estimate use $1+u\le e^u$ and $Np^2=\log N$:
$$
q^{N-r}\le\exp(-m\log N+36p^2+24Np^3)\le2N^{-m}.
$$
The last inequality uses $(36+24)/1000<1/2\le\log 2$. For one triple take $m=r=3$. For the lower estimate put $u=3p^2\le1/2$. We have
$$
-\log(1-u)\le (1-u)^{-1}-1\le u+2u^2,
$$
the first inequality from $\log v\le v-1$ and the second from $1/(1-u)\le2$. Thus
$$
q^{N-3}\ge(1-u)^N
\ge \exp(-3\log N-18Np^4)\ge \frac1{2N^3},
$$
where $Np^4\le Np^3$. For each fixed triple this bounds the probability of being good between $1/(2N^3)$ and $2/N^3$.

For two triples, let $k$ be their intersection size and $r=6-k$ the union size. The forbidden pairs within their union number $m=6-\binom{k}{2}$. Lean checks the cases $k=0,1,2,3$, giving $m=6,6,5,3$ and $m\ge r$ in each case. Both good events require all outside vertices to avoid these pairs. Ignoring constraints on the vertices of the union gives the upper bound $2/N^r$ for the joint event.

### The sentence stays away from both limits

For $N\ge4$, $N^3/24\le\binom N3\le N^3/6$, by bounding $(N-1)(N-2)$ between $N^2/4$ and $N^2$. The one-triple estimates therefore give $1/48\le\mathbb E Z\le1/3$. For each union of size $r\le6$, there are at most $(2^6)^2=4096$ ordered pairs of triples with that union, by counting pairs of subsets. Since there are at most $N^r$ unions for each $r$, the joint estimates give
$$
\mathbb E Z^2\le\sum_{r=0}^{6} N^r\,4096\,\frac2{N^r}=57344.
$$
Pointwise put $K=10^7$. If $Z>0$, then $Z\le K+Z^2/K$ by nonnegativity of $(Z-K/2)^2$. If $Z=0$, the same inequality holds with $K$ replaced in the first term by $K\mathbf 1_{\{Z>0\}}$. Taking expectations in this unified inequality gives
$$
\Pr(Z>0)\ge\frac{1/48-57344/K}{K}\ge10^{-9}.
$$
Lean checks the numerical constants in these moment bounds. Also $\Pr(Z>0)\le\mathbb E Z\le1/3$. The probabilities of the sentence can therefore converge to neither zero nor one.

## Lean statements

`OMA.S_mo_239660.main` states failure of the zero-one law. `OMA.Mo239660.tripleSentence` is the first-order witness, `OMA.Mo239660.sentence_bounds` gives the eventual bounds, and `OMA.solution` derives failure of both proposed limits. [Audited statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030013/results/mo-239660/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030013/results/mo-239660/proof.lean).
