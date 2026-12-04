# A weighted-slope criterion for simultaneous positive second derivatives under reparametrization

## Source and exact scope

The problem asks what it means for a real function to admit a single bijection of the positive half-line that makes all the scaled derivative profiles through order $n$ have positive second derivatives. The catalogue credits the problem to lrnv. The supplied source text is from the LeftToSolve API. [MathOverflow problem 410413, “Strange convexity condition”](https://mathoverflow.net/questions/410413)

The statement comes from the upstream Lean repository at commit `5d7db8f2ac7ff53d065aa9299ec91a2018dfa8f0` (statement credited to @RGerhardt-Pressmind).

Write $R=(0,\infty)$ and, for $f:\mathbb R\to\mathbb R$, define the order-$k$ profile by
$$
P_k(x)=\left.\frac{d^k}{du^k}f(xu)\right|_{u=-1}.
$$
Order zero is evaluation, so $P_0(x)=f(-x)$. The inner derivative hypothesis requires that for every $x\in R$ and every integer $0\le j<n$, the $j$th derivative of $u\mapsto f(xu)$ be differentiable at $-1$. This requirement ensures classical existence through order $n$ and is empty when $n=0$. Lean uses total derivative functions, so the existence requirement is stated separately. At a point, positive second derivative means that the function has a first derivative there and that its first derivative function has a strictly positive derivative there.

Condition 1 expresses the problem’s nested-derivative condition. The bijection takes every positive value, so the inner derivative requirement ranges over all $x>0$. With those derivatives in place, the repeated chain rule for $u\mapsto xu$ gives the source’s scaled expression $P_k(x)=x^k f^{(k)}(-x)$.

For each finite order, the theorem characterizes when a single bijection makes every profile through that order have positive second derivative. In the criterion, the zeroth profile takes one of three forms on an interval. A single continuous positive weight must give an increasing coordinate onto the entire positive half-line by integration, and each profile’s slope divided by that weight must itself have positive derivative. The original bijection can be arbitrary.

**Theorem.** For every $f:\mathbb R\to\mathbb R$ and every $n\in \mathbb N$, the following two conditions are equivalent.

1. The inner derivative hypothesis holds, and there is a function $h:\mathbb R\to\mathbb R$ whose restriction is a bijection from $R$ onto $R$, such that $P_k\circ h$ has positive second derivative at every $s\in R$ for each $0\le k\le n$.
2. The inner derivative hypothesis holds, and there are a convex set $J\subseteq\mathbb R$, functions $\sigma,w:\mathbb R\to\mathbb R$, and an open partial homeomorphism $e$ with source $J$ and target $R$, with the following properties. Here an open partial homeomorphism restricts to a homeomorphism between its open source and target, and its forward and inverse functions are defined on the ambient real line.

   - The restriction of $\sigma$ is a bijection from $J$ onto $R$. The height has one of three forms. Either $P_0(\sigma(t))=t$ for every $t\in J$, or $P_0(\sigma(t))=-t$ for every $t\in J$, or $0\in J$ and there is an $m\in \mathbb R$ such that $P_0(\sigma(t))=m+t^2$ for all $t\in J$.
   - The function $w$ is continuous on $J$, and at every $t\in J$ it satisfies $w(t)>0$ and $e'(t)=w(t)$, with the derivative taken in the ambient real line. There exists $t_0\in J$ such that for every $t\in J$,
     $$
     e(t)=e(t_0)+\int_{t_0}^{t}w(y)\,dy.
     $$
   - For each $0\le k\le n$ there is a function $v:\mathbb R\to\mathbb R$ such that at every $t\in J$, $(P_k\circ \sigma)'(t)=w(t)v(t)$ and $v$ is differentiable at $t$ with $v'(t)>0$.

## Proof

### A coordinate for the zeroth profile

Assume condition 1 and fix its bijection $h$. Set $g=P_0\circ h$. The condition with $k=0$ gives differentiability of $g$ on $R$ and of $g'$ on $R$, with $(g')'(s)>0$ there. In particular $g'$ is continuous on $R$. The mean value theorem applied to $g'$ on any closed segment in $R$ gives strict increase of $g'$.

We construct a function $T$ on the real line with continuous, strictly positive derivative $D$ on $R$, and a function $p$ of one of the three allowed forms such that $g=p\circ T$ on $R$. If $g'$ has no zero on $R$, continuity and the intermediate value theorem give a constant sign. Indeed, any value of opposite sign to $g'(1)$ would force an intervening zero. If the sign is positive, take $T=g$, $D=g'$ and $p(t)=t$. If it is negative, take $T=-g$, $D=-g'$ and $p(t)=-t$.

Suppose $g'(z)=0$ for some $z\in R$, and write $b=(g')'(z)>0$. Define
$$
A(s)=
\begin{cases}
g'(s)/(s-z),&s\ne z,\\
b,&s=z,
\end{cases}
\qquad
B(s)=
\begin{cases}
(g(s)-g(z))/(s-z)^2,&s\ne z,\\
b/2,&s=z.
\end{cases}
$$
The strict increase of $g'$ makes $g'(s)$ and $s-z$ have the same sign for $s\in R$ with $s\ne z$. Thus $A$ is positive on $R$. It is continuous there by continuity of $g'$ away from $z$ and the difference quotient for $(g')'(z)$ at $z$.

For $s\in R$ with $s\ne z$, apply Cauchy's mean value theorem to $g$ and $u\mapsto(u-z)^2$ on the segment with endpoints $s,z$. Both functions are continuous on that segment and differentiable in its interior, since the entire segment lies in $R$. The denominator function has derivative $2(u-z)$, which is nonzero in the interior, and its endpoint difference is nonzero as well. The two endpoint differences change sign together if their order is reversed. Consequently, for some $c$ strictly between $s$ and $z$,
$$
B(s)=\frac{g'(c)}{2(c-z)}=\frac{A(c)}{2}.
$$
This gives $B(s)>0$, and $B(z)>0$ follows from $b>0$. Also $0<|c-z|<|s-z|$. For any given error bound at $z$, choose a radius on which $A(c)/2$ is within that bound of $b/2$, and reduce the radius to at most $z$ so that nearby points lie in $R$. The same bound then holds for $B(s)$ at every point of the punctured neighborhood. Since $B(z)=b/2$, the bound holds at $z$ as well. Away from $z$, $B$ is a quotient of continuous functions with nonzero denominator. It follows that $B$ is continuous on $R$.

Define
$$
T(s)=(s-z)\sqrt{B(s)},\qquad D(s)=\frac{A(s)}{2\sqrt{B(s)}}.
$$
The continuity of the square root and the positivity of $A$ and $B$ on $R$ make $D$ continuous and positive there. By the definition of $B$, $T(z)=0$ and $T(s)^2=g(s)-g(z)$ for all $s\in R$. At $z$, the difference quotient of $T$ is $\sqrt{B(s)}$ for $s\ne z$. It tends to $\sqrt{B(z)}=D(z)$, where the equality follows from $A(z)=b=2B(z)$.

At any other $s\in R$ the radicand $g(s)-g(z)$ is strictly positive. On a neighborhood of $s$ within $R$, the sign of $u-z$ for a point $u$ in that neighborhood is constant. There $T$ equals $\sqrt{g-g(z)}$ on the right of $z$ and $-\sqrt{g-g(z)}$ on the left. The square-root differentiation rule gives differentiability at $s$. Differentiating $T^2=g-g(z)$ on that neighborhood gives $2T(s)T'(s)=g'(s)$. Since $s-z\ne0$ and $B(s)>0$, division gives $T'(s)=D(s)$. Taking $p(t)=g(z)+t^2$ now gives the required representation, and $0$ lies in $T(R)$.

### The common weight and the profile slopes

In every case $T$ is continuous on $R$ by differentiability, and the mean value theorem on segments in $R$ makes $T$ strictly increasing. Its image $J=T(R)$ is an interval by the intermediate value theorem, so it is convex.

To see that the restriction of $T$ is open, let $U$ be an open subset of $R$ and let $s\in U$. Since $R$ is open in $\mathbb R$, choose $a<s<b$ with $[a,b]\subseteq U$. Strict increase gives $T(a)<T(s)<T(b)$, and continuity on $[a,b]$ puts the interval $(T(a),T(b))$ inside $T(U)$. Thus $T(U)$ is open in $\mathbb R$. In particular $J$ is open. Strict increase gives injectivity and the image definition gives surjectivity onto $J$. A continuous open bijection has a continuous inverse, so $T$ defines an open partial homeomorphism with source $R$ and target $J$. Let $e$ be its inverse, with source $J$ and target $R$.

For $t\in J$ set $w(t)=1/D(e(t))$, using this same formula with the ambient functions to define $w$ on $\mathbb R$. The derivative of the inverse at $t$ is $w(t)$ by the inverse derivative rule for an open partial homeomorphism, since $T$ is differentiable at $e(t)\in R$ with nonzero derivative $D(e(t))$. The positivity of $D$ gives $w(t)>0$. Continuity of $D$ on $R$ and of $e$ on $J$ gives continuity of $w$ on $J$ by continuity of the reciprocal away from zero. Take $t_0=T(1)\in J$. The closed segment between $t_0$ and any $t\in J$ lies in $J$ by convexity. On it $e'=w$ and $w$ is continuous and hence integrable. The fundamental theorem of calculus, with the integral oriented from $t_0$ to $t$, gives $e(t)-e(t_0)=\int_{t_0}^{t}w(y)\,dy$.

Set $\sigma=h\circ e$. It is bijective from $J$ onto $R$ by composition of the two restricted bijections. For $t\in J$,
$$
P_0(\sigma(t))=g(e(t))=p(T(e(t)))=p(t),
$$
so the required height condition holds, including $0\in J$ in the quadratic case.

Fix $0\le k\le n$ and put $G=P_k\circ h$ and $v=G'\circ e$. For $t\in J$, the hypothesis for $k$ supplies the first and second derivatives of $G$ at $e(t)$. The chain rule gives
$$
(P_k\circ \sigma)'(t)=G'(e(t))w(t)=w(t)v(t),\qquad
v'(t)=(G')'(e(t))w(t)>0.
$$
The last inequality uses the positive second derivative from condition 1 and the positivity of $w$. Together with the inherited inner derivative hypothesis, these constructions give condition 2.

### Recovering the original bijection

Assume condition 2. Let $q=e^{-1}$ be the inverse partial homeomorphism, taking $R$ onto $J$, and define $h=\sigma\circ q$. The two restricted bijections make $h$ bijective from $R$ onto $R$. For each $s\in R$, the inverse derivative rule applies at $q(s)\in J$ because $e'(q(s))=w(q(s))>0$. It gives $q'(s)=1/w(q(s))$.

Fix $0\le k\le n$ and use the function $v$ supplied for that $k$. For every $s\in R$, the chain rule gives
$$
(P_k\circ h)'(s)=w(q(s))v(q(s))\frac{1}{w(q(s))}=v(q(s)).
$$
Since $R$ is open, this equality holds on a neighborhood of each such $s$. The first derivative function therefore has the same derivative at $s$ as $v\circ q$. By the chain rule this is $v'(q(s))/w(q(s))>0$. The inner derivative hypothesis also carries over, proving condition 1.

## Lean statements

- `OMA.S_mo_410413.profile`, `OMA.S_mo_410413.innerExists` and `OMA.S_mo_410413.positiveSecond` define the scaled derivative profiles, the classical inner derivative requirement, and the pointwise positive second derivative condition.
- `OMA.S_mo_410413.original` states the common-bijection condition. `OMA.S_mo_410413.height` and `OMA.S_mo_410413.clock` specify the zeroth profile's allowed forms and the partial homeomorphism with its derivative and integral formula. `OMA.S_mo_410413.criterion` combines these with the common weight and the derivative conditions for every profile.
- `mo410413_first` and `mo410413_second` extract the first derivative and the positive derivative of the first derivative function. `mo410413_ratio` gives the Cauchy mean value identity. `mo410413_continuousAt_of_punctured` gives continuity when the limit along the punctured neighborhood agrees with the assigned value.
- `mo410413_turn` constructs the increasing coordinate at a zero of the first derivative. `mo410413_chart` gives the coordinate and one of the three height forms in all cases. `mo410413_homeomorph` turns the continuous strictly increasing coordinate into an open partial homeomorphism, and `mo410413_height_congr` transfers the height condition to a function agreeing on the coordinate interval.
- `mo410413_necessary` and `mo410413_sufficient` prove the two implications. `OMA.S_mo_410413.main` specifies the equivalence for every real function and natural-number order in the statement file. `OMA.solution` proves that type in the proof file by combining the two implications.

[Lean statement](statement.lean) · [Lean proof](proof.lean)
