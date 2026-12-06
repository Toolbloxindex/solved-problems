For a binary word $x$ of length $n$, let $D_t(x)$ be the set of its distinct length-$n-t$ subsequences. Let $N(n,3,t)$ be the maximum size of $D_t(x)\cap D_t(y)$ over equal-length binary centers with longest common subsequence of length at most $n-3$. Write $D(m,d)=\sum_{j=0}^d\binom{m-d}{j}$ for $0\le d\le m$, with value zero outside that domain. Binomial coefficients with nonnegative upper index are zero outside the usual index range. Wang, Fang, Li and Fu define
$$
M(n,t)=6D(n-6,t-3)+4D(n-8,t-3)+6D(n-9,t-3)+4D(n-11,t-3)+2D(n-13,t-5)+D(n-13,t-6).
$$
Their Conjecture 1 asserts equality $N(n,3,t)=M(n,t)$ for every $t\ge5$ and $n\ge t+8$. The formula and the domain are from §II and §V, respectively. [Wang–Fang–Li–Fu, arXiv v2](https://arxiv.org/html/2601.06503v2#S5)

**Theorem.** Let $A_j$ be the length-$j$ alternating word starting with 0. For every $n\ge13$, take
$$
x_n=A_{n-4}\begin{cases}0110& n\text{ odd},\\1001& n\text{ even},\end{cases}
\qquad y_n=10011\,A_{n-5}.
$$
The longest common subsequence of $x_n,y_n$ has length $n-3$. For $t\ge5$, $k=n-t\ge9$, these same centers satisfy
$$
|D_t(x_n)\cap D_t(y_n)|-M(n,t)
=2\binom{k-9}{t-5}+3\binom{k-9}{t-6}+2\binom{k-9}{t-7}.
$$
The right side is positive exactly when $n\ge2t+2$ in this domain. At $(n,t)=(13,5)$ the centers have 155 common reads versus $M(13,5)=154$. At $(n,t)=(14,6)$ they have 221 versus $M(14,6)=219$.

Thus Conjecture 1 fails throughout $t\ge5$, $n-t\ge9$, $n\ge2t+2$, and at the two listed cutoff points. In particular it fails for every $n\ge13$ at $t=5$. For each fixed $t\ge5$, the displayed construction gives an excess with leading term $2n^{t-5}/(t-5)!$, with excess exactly 2 for $t=5, n\ge14$. A matching upper bound for the maximum at arbitrary lengths or radii remains open in this note.
