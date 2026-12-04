# A distance bound for inverse reflection across a Lipschitz graph

## Source and exact scope

The source problem asks whether the fractional analogues of Korn’s first and second inequalities hold without boundary conditions for vector fields on arbitrary Lipschitz domains. D. Harutyunyan, T. Mengesha, H. Mikayelyan, and J. M. Scott pose it in their 2023 preprint [*Fractional Korn’s inequalities without boundary conditions*](https://arxiv.org/abs/2302.14588).

The statement from LeftToSolve's open-math-agents repository (commit 08aa66f4de98f295d7f83f4f4cb2e288c4c444b9) formalizes a distance comparison associated with Lemma A.1 of the preprint. This pointwise estimate is a supporting result for the source problem. Establishing the conjectured inequalities for vector fields, even on a restricted class of domains, requires an argument beyond this estimate.

Write a point in horizontal and vertical coordinates as $(x,a)$, with $x\in\mathbb R^n$ and $a\in\mathbb R$. For horizontal points $x,y$, let $d(x,y)$ be their Euclidean distance. The separation of $(x,a)$ and $(y,b)$ is

$$
S(x,y;a,b)=\sqrt{d(x,y)^2+(a-b)^2}.
$$

For a graph of $f$, the region above it is given by the strict inequality $a>f(x)$. The inverse reflection with parameter $\lambda>0$ leaves $x$ fixed and sends $a$ to $f(x)+(f(x)-a)/\lambda$.

For each positive reflection parameter and each nonnegative Lipschitz bound, one positive constant works in every horizontal dimension and for every graph with that bound. For any two points strictly above the graph, their original distance is at most that constant times the distance obtained by applying the inverse reflection to the first point alone.

**Theorem.** For every real $\lambda>0$ and every real $M\ge 0$, there exists a real $C>0$ such that for every $n\in\mathbb N$ (including $0$), every $M$-Lipschitz function $f\colon\mathbb R^n\to\mathbb R$, every $x,y\in\mathbb R^n$, and every $a,b\in\mathbb R$ with $f(x)<a$ and $f(y)<b$,

$$
S(x,y;a,b)\le C\,S\left(x,y; f(x)+\frac{f(x)-a}{\lambda},b\right).
$$

## Proof

Fix $\lambda>0$ and $M\ge 0$. Take $C=2+(\lambda+1)(M+1)$, which is positive since both factors in the product are positive. Fix $n,f,x,y,a,b$ as in the theorem.

For any heights $p,q\in\mathbb R$, write $d=d(x,y)$ and $v=|p-q|$. Both are nonnegative, and $S(x,y;p,q)$ is the nonnegative square root of $d^2+v^2$. Comparing $d^2+v^2$ with $d^2$ and $v^2$ gives the lower bounds, and comparing it with $(d+v)^2=d^2+v^2+2dv$ gives the upper bound.

$$
d\le S(x,y;p,q),\qquad |p-q|\le S(x,y;p,q),\qquad S(x,y;p,q)\le d+|p-q|.
$$

Set $u=(a-f(x))/\lambda$, let $r=f(x)+(f(x)-a)/\lambda=f(x)-u$ be the reflected height, and write $D=S(x,y;r,b)$. The hypotheses $f(x)<a$ and $\lambda>0$ give $u\ge 0$. The Lipschitz hypothesis gives $f(x)-f(y)\le |f(x)-f(y)|\le Md$. Using $f(y)<b$ and $b-r\le |r-b|$, we obtain

$$
u=f(x)-r=(f(x)-f(y))+(f(y)-b)+(b-r)
\le Md+|r-b|.
$$

The two lower bounds for $D$ give $d\le D$ and $|r-b|\le D$. Because $M\ge 0$, it follows that $u\le (M+1)D$.

Since $a-f(x)=\lambda u$ and $f(x)-r=u$, we have $a-r=(\lambda+1)u\ge 0$. The triangle inequality on the real line now gives

$$
|a-b|\le |a-r|+|r-b|
=(\lambda+1)u+|r-b|
\le (\lambda+1)(M+1)D+D,
$$

where the last step uses $\lambda+1>0$. Applying the upper bound for $S(x,y;a,b)$ and using $d\le D$ gives

$$
S(x,y;a,b)\le d+|a-b|\le \bigl(2+(\lambda+1)(M+1)\bigr)D=CD.
$$

## Lean statements

- `OMA.S_arxiv_2302_14588.Horizontal` denotes the real Euclidean space indexed by the $n$ coordinate positions. `OMA.S_arxiv_2302_14588.separation` defines $S$ from the horizontal distance and the vertical difference.
- `OMA.S_arxiv_2302_14588.main` states the distance bound with a single positive constant for each pair $(\lambda,M)$. [Lean statement](statement.lean)
- `korn_separation_bounds` establishes the two lower bounds and the upper bound for $S$. `korn_reflection_gap` bounds $u$ by $Md+|r-b|$ using the Lipschitz bound and $f(y)<b$.
- `OMA.solution` proves the type of `OMA.S_arxiv_2302_14588.main` by choosing $C=2+(\lambda+1)(M+1)$ and combining the auxiliary bounds. [Lean proof](proof.lean)
