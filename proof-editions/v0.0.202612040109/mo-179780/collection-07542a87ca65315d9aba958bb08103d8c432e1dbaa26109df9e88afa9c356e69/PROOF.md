# When complex functions on a sequence of discrete slices extend uniquely and continuously, with value zero at infinity, to the one-point compactification of the disjoint union of their Stone–Čech compactifications

## Source and exact scope

The problem asks whether a particular compactification of the discrete nonnegative rationals has a name in the literature and whether it has a concrete description. It starts with the ideal $A$ of bounded complex functions on that set which tend to zero as the rational argument tends to $+\infty$, and takes the one-point compactification of the Gelfand spectrum of $A$. The problem also allows the nonnegative dyadic rationals in place of the nonnegative rationals. The catalogue credits the problem to Yemon Choi en a marre. [MathOverflow problem](https://mathoverflow.net/questions/179780)

The Lean statement comes from the upstream repository at commit `3c3a7efbd4b8b0ec4d8d985cdea228a1323dae97` (statement credited to @marcusbuffett). For either set $S$ in the problem, take $S_n=S\cap[n,n+1)$ for $n=0,1,\ldots$. The source's limit condition gives uniform vanishing on the tail of these slices by taking an integer $N$ larger than the source's real threshold. Conversely, a bound valid on all slices with index at least $N$ applies to every $t\in S$ with $t>N$. Thus the functions in $A$ are exactly the bounded functions on these slices satisfying the tail condition below.

A complex function on a sequence of discrete slices extends uniquely and continuously across the Stone–Čech compactifications and to zero at the added point precisely when its magnitude is bounded globally and becomes uniformly small across all sufficiently late slices. This criterion is a supporting result for the concrete-description question. A full description along these lines would also require identifying the compactified disjoint union with the one-point compactification of the Gelfand spectrum of $A$.

Write $\beta S_n$ for the Stone–Čech compactification, $u_n:S_n\to\beta S_n$ for its canonical map, and $X=\coprod_{n\in\mathbb N}\beta S_n$ for the topological disjoint union. Write $X^+=X\cup\{\infty\}$ for the space obtained by adjoining one point, with $X$ carrying its original topology as an open subspace. Basic neighborhoods of $\infty$ are the complements in $X^+$ of closed compact subsets of $X$. This convention adjoins $\infty$ even when $X$ is compact.

**Theorem.** For every sequence $(S_n)_{n\in\mathbb N}$ of discrete topological spaces, allowing empty slices, and every function $f:\coprod_{n\in\mathbb N}S_n\to\mathbb C$, the following conditions are equivalent.

1. There is a real number $C\ge 0$ such that $|f(n,x)|\le C$ for every $n\in\mathbb N$ and $x\in S_n$, and for every real $\varepsilon>0$ there is $N\in\mathbb N$ such that $|f(n,x)|<\varepsilon$ for every $n\ge N$ and every $x\in S_n$.
2. There is exactly one continuous $F:X^+\to\mathbb C$ such that $F(\infty)=0$ and $F(n,u_n(x))=f(n,x)$ for every $n\in\mathbb N$ and $x\in S_n$.

## Proof

### Extension on each slice

Assume the boundedness and tail conditions in (1). For each $n$, view $x\mapsto f(n,x)$ as a map from $S_n$ into the closed disk $D=\{z\in\mathbb C:|z|\le C\}$. The bound makes this map well defined, and discreteness makes it continuous. The disk is compact and Hausdorff, since it is closed and bounded in the complex plane. The Stone–Čech extension property for continuous maps into compact Hausdorff spaces gives a continuous map $\beta S_n\to D$ whose composite with $u_n$ is the given map. Composing with the inclusion into $\mathbb C$ gives a continuous $g_n:\beta S_n\to\mathbb C$ with $g_n(u_n(x))=f(n,x)$. Choose such a map for each $n$.

We will also use the density of $u_n(S_n)$ in $\beta S_n$. If $|g_n(u_n(x))|\le r$ for every $x\in S_n$, the set $\{z\in\beta S_n:|g_n(z)|\le r\}$ is closed by continuity of the norm and contains this dense image. Hence $|g_n(z)|\le r$ everywhere on $\beta S_n$.

### Continuity and uniqueness on the space with the added point

Set $F(n,z)=g_n(z)$ on $X$ and set $F(\infty)=0$. Its restriction to $X$ is continuous by the disjoint-union topology, so $F$ is continuous at each point of the open subspace $X$.

Let $U$ be any neighborhood of $0$ in $\mathbb C$ and choose $\varepsilon>0$ with $\{w:|w|<\varepsilon\}\subseteq U$. The tail condition applied to $\varepsilon/2$ gives $N$ such that $|f(n,x)|<\varepsilon/2$ for all $n\ge N$ and $x\in S_n$. The density argument gives $|g_n(z)|\le\varepsilon/2<\varepsilon$ for every $n\ge N$ and $z\in\beta S_n$.

Let $K$ be the union in $X$ of the slices with $n<N$. Each slice is the continuous image of the compact space $\beta S_n$ under its inclusion, so this finite union is compact. It is closed as a compact subset of the Hausdorff disjoint union $X$. The basic neighborhood $X^+\setminus K$ of $\infty$ is mapped into $U$, since its points in $X$ have indices at least $N$ and $F(\infty)=0$. This gives continuity at $\infty$.

Suppose $G$ is another continuous extension with $G(\infty)=0$. For each $n$, the map $z\mapsto G(n,z)$ is continuous by composition with the slice inclusion into $X^+$, and it agrees with $g_n$ on $u_n(S_n)$. Their equality set is closed because the diagonal of $\mathbb C\times\mathbb C$ is closed. Density gives equality on all of $\beta S_n$. Thus $G=F$ on every slice and at $\infty$.

### Boundedness and uniform vanishing from an extension

Assume (2) and take its continuous extension $F$. The space $X^+$ is compact. Indeed, from any open cover choose an open set containing $\infty$. It contains the complement of a closed compact subset of $X$, and finitely many sets from the cover suffice to cover that subset. The continuous function $|F|$ therefore has compact, bounded image in $\mathbb R$. Given an upper bound $C_0$ on this image, $\max(C_0,0)$ is a nonnegative bound on $|f|$ by the restriction formula.

Fix $\varepsilon>0$. By continuity at $\infty$ and $F(\infty)=0$, there is a closed compact subset $K\subseteq X$ such that $|F|<\varepsilon$ on $X^+\setminus K$. The projection $p:X\to\mathbb N$ given by $p(n,z)=n$ is continuous, since it is constant on each slice. Its image $p(K)$ is compact in $\mathbb N$, hence bounded above. If $M\in\mathbb N$ is an upper bound, take $N=M+1$. For every $n\ge N$ and $x\in S_n$, the point $(n,u_n(x))$ is outside $K$, so $|f(n,x)|=|F(n,u_n(x))|<\varepsilon$. This proves (1).

## Lean statements

- `OMA.S_mo_179780.main` states the equivalence between boundedness together with uniform vanishing on the tail of the slices and unique continuous extension with value zero at infinity. [Lean statement](statement.lean)
- `OMA.Mo179780.compact_indices` gives a strict upper bound on the slice indices of any compact subset of the disjoint union of the Stone–Čech spaces.
- `OMA.Mo179780.extend_slice` extends a norm-bounded complex function from one discrete slice to its Stone–Čech compactification using a closed disk.
- `OMA.Mo179780.norm_le_on_slice` propagates a non-strict norm bound on the canonical image of a slice to the whole Stone–Čech space by density.
- `OMA.solution` proves the type of `OMA.S_mo_179780.main` using these three lemmas. [Lean proof](proof.lean)

## References

[Source problem](<https://mathoverflow.net/questions/179780>) — Yemon Choi en a marre  
Formal statement — credited to @marcusbuffett
