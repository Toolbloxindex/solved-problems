For a finite poset $P$, let $p(x,y)$ be the fraction of its linear extensions in which $x$ precedes $y$, and let $\delta(P)=\max_{x\ne y}\min\{p(x,y),p(y,x)\}$, with value zero on chains. Direct covers upward. A **split** has at least two upper covers and a **join** has at least two lower covers. Define $R(P)$ to consist of all ordered pairs $(s,t)$ with $s$ a split, $t$ a join and $s<t$ strictly. The cover graph is the undirected graph of the covers.

**Theorem 1.** If the cover graph of $P$ is a tree and $|R(P)|=3$, then $\delta(P)>1/3$.

**Theorem 2.** Suppose $P$ is a finite non-chain with forest cover graph and $|R(Q)|\le3$ for each cover component $Q$. Then $\delta(P)\ge1/3$, and equality holds exactly at
$$T,\qquad T\oplus C_k,\qquad C_k\oplus T,\qquad T\oplus C_k\oplus T\quad(k\ge1),$$
where $T=C_2\sqcup C_1$, $C_k$ is the $k$-element chain, $\oplus$ is ordinal sum and $\sqcup$ is disjoint union.
