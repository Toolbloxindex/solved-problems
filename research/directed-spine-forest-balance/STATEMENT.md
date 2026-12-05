For a finite poset $P$ let $p(a,b)$ be the probability that $a$ precedes $b$ in a uniform random linear extension. Its balance constant is $\delta(P)=\max_{a\ne b}\min(p(a,b),1-p(a,b))$, with an empty maximum set to zero. Direct the cover edges upward. Write $C_k$ for a $k$-element chain, $\sqcup$ for disjoint union, and $\oplus$ for ordinal sum.

**Theorem.** (1) Suppose the cover graph of a finite poset contains a directed cover path $x_1<\cdots<x_n<t$, $n\ge1$, and a leaf $w$ outside the path with cover $w<t$. Every neighbor of $x_i$ off that path is a leaf of the whole undirected cover graph. At least one of those leaves is above its attachment vertex $x_i$. Then $\delta(P)>1/3$. For $n\ge6$,
$$
\delta(P)\ge \frac{565}{1642}>\frac13 .
$$
The rest of the cover graph may attach at $t$ with any orientation. Both claims hold for the order dual.

**Theorem.** (2) Suppose $P$ is a finite non-chain cover forest in which every component has a directed cover path such that every vertex off the path is a leaf adjacent to the path. A path consisting of one vertex is allowed. Then $\delta(P)\ge1/3$, with equality up to isomorphism precisely for
$$
T,\qquad T\oplus C_k,\qquad C_k\oplus T,\qquad T\oplus C_k\oplus T,
\qquad T=C_2\sqcup C_1,\quad k\ge1.
$$
This determines the indicated restriction of Anish Gupta's Question 17. The full cover-forest equality problem and Gupta's general question remain open here.
