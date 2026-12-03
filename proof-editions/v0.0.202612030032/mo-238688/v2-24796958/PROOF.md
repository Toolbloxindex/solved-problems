# The Hessian of squared distance near a regular $C^3$ Jordan curve

## Source and exact scope

The MathOverflow problem asks for a formula for the Hessian of the squared distance near a $C^2$ Jordan curve in $\mathbb R^3$. The catalogue credits KDist for the source problem. [MathOverflow problem 238688](https://mathoverflow.net/questions/238688)

The statement comes from the upstream Lean repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`, statement credited to @max-otc. The theorem gives a formula for the special case of curves that admit a $C^3$ periodic parametrization with nowhere-vanishing velocity that traverses the curve exactly once in a period.

For every such parametrization and every positive period satisfying these conditions, there is an open neighborhood of the whole curve in which each point has a unique closest point on the curve. The closest-point map and the squared distance are twice continuously differentiable there. For every pair of directions at each point of the neighborhood, the formula expresses the Hessian using first and second derivatives of the closest-point map.

Write $E=\mathbb R^3$ with its Euclidean norm and real inner product $\langle\cdot,\cdot\rangle$. For a nonempty set $\Gamma\subseteq E$, let $d(x,\Gamma)=\inf_{y\in\Gamma}\|x-y\|$. For a map $h$, $D^2h(x)[v,w]$ means the derivative of $x\mapsto Dh(x)$ at $x$ in direction $v$, evaluated on $w$.

**Theorem.** Let $\gamma:\mathbb R\to E$ be $C^3$ and let $T>0$. Suppose that $\gamma(t+T)=\gamma(t)$ for all $t\in\mathbb R$, that $\gamma$ is injective on $[0,T)$, and that $\gamma'(t)\ne 0$ for every $t\in\mathbb R$. Set $\Gamma=\gamma(\mathbb R)$ and $f(x)=d(x,\Gamma)^2$. There exist an open set $U\subseteq E$ containing $\Gamma$ and a map $\pi:E\to E$ such that, for every $x\in U$, $\pi(x)\in\Gamma$, $\|x-\pi(x)\|=d(x,\Gamma)$, and every $y\in\Gamma$ with $\|x-y\|=d(x,\Gamma)$ equals $\pi(x)$. Both $\pi$ and $f$ are $C^2$ on $U$, and for every $x\in U$ and every $v,w\in E$,
$$
D^2 f(x)[v,w]
=-2\langle D^2\pi(x)[v,w],x-\pi(x)\rangle
+2\langle w-D\pi(x)w,\,v-D\pi(x)v\rangle.
$$

## Proof

### Periods and existence of closest points

For any $b,t\in\mathbb R$, set $n=\lfloor (t-b)/T\rfloor$ and $r=t-nT$. The floor inequalities and $T>0$ give $nT\le t-b<(n+1)T$, so $r\in[b,b+T)$. Periodicity gives $\gamma(t)=\gamma(r)$, since it applies to every integer multiple of $T$ by iteration in either direction. In particular, $\Gamma=\gamma([b,b+T])$. This is a nonempty compact set by continuity of $\gamma$ and compactness of the closed interval. For each $x\in E$, the continuous function $y\mapsto\|x-y\|$ attains a minimum on $\Gamma$. Its minimum equals the infimum because it is both a lower bound and an attained value. Choose a minimizer $\pi(x)$ for every $x\in E$.

We also have local injectivity in the parameter. If $\gamma(u)=\gamma(v)$ and $|u-v|<T$, take representatives $r,s$ in $[0,T)$ with $u=r+mT$ and $v=s+nT$ for integers $m,n$. Injectivity on $[0,T)$ gives $r=s$. If $m<n$ then $m+1\le n$, so $u-v\le -T$. If $n<m$ then $n+1\le m$, so $u-v\ge T$. Thus $m=n$ and $u=v$.

### Location of closest points

Fix $a\in\mathbb R$ and $\delta>0$. Write $B(z,\rho)$ for the open ball of radius $\rho$ about $z$ in the relevant space. The interval $J=[a-T/2,a+T/2]$ covers $\Gamma$ under $\gamma$. The set
$$
K=\gamma\bigl(J\setminus B(a,\delta)\bigr)
$$
is compact, since $J\setminus B(a,\delta)$ is closed in $J$ and $\gamma$ is continuous. It is therefore closed in $E$. Each $t\in J$ satisfies $|t-a|\le T/2<T$, so if $\gamma(t)=\gamma(a)$, local injectivity gives $t=a$. Since $a\in B(a,\delta)$, we have $\gamma(a)\notin K$. Choose $\varepsilon>0$ so that $B(\gamma(a),\varepsilon)$ is disjoint from $K$.

If $\|x-\gamma(a)\|<\varepsilon/2$ and $y$ is any closest point to $x$ on $\Gamma$, then
$$
\|y-\gamma(a)\|\le \|y-x\|+\|x-\gamma(a)\|
=d(x,\Gamma)+\|x-\gamma(a)\|
\le 2\|x-\gamma(a)\|<\varepsilon.
$$
Here $\gamma(a)\in\Gamma$ gives the upper bound on the infimum. Take $t\in J$ with $\gamma(t)=y$. Since $y\notin K$, this representative satisfies $|t-a|<\delta$. Thus all closest points to $x$ admit parameters near $a$ once $x$ is sufficiently close to $\gamma(a)$.

### The closest-point map

A closest point of the form $\gamma(t)$ satisfies a normal equation. Indeed, $s\mapsto\|\gamma(s)-x\|^2$ has a global minimum at $t$, because the distance there realizes the infimum and squaring preserves order for nonnegative distances. Its derivative vanishes at $t$ by the differentiable local minimum criterion. The product rule for the inner product gives that derivative as $2\langle\gamma(t)-x,\gamma'(t)\rangle$. Consequently,
$$
N(x,t)=0,\qquad N(x,t)=\langle\gamma(t)-x,\gamma'(t)\rangle.
$$

At $(\gamma(a),a)$, the function $N$ vanishes. It is $C^2$ because $\gamma$ is $C^3$, hence $\gamma'$ is $C^2$, and the inner product is continuous bilinear. Holding $x=\gamma(a)$ fixed, differentiation in the parameter at $a$ gives
$$
\partial_t N(\gamma(a),a)=\langle\gamma'(a),\gamma'(a)\rangle.
$$
The term involving $\gamma''(a)$ vanishes because $\gamma(a)-x=0$ at the base point. The partial derivative as a linear map on $\mathbb R$ is multiplication by $c=\|\gamma'(a)\|^2>0$. It is a continuous linear isomorphism with inverse multiplication by $1/c$.

The $C^2$ implicit function theorem now supplies a function $g:E\to\mathbb R$ that is $C^2$ near $\gamma(a)$, and a neighborhood of $(\gamma(a),a)$ in which every solution of $N(x,t)=0$ has $t=g(x)$. Choose $\delta>0$ so that this neighborhood contains all pairs with $\|x-\gamma(a)\|<\delta$ and $|t-a|<\delta$. Such pairs form a ball in the maximum product metric. By the localization just proved with this $\delta$, for all $x$ sufficiently close to $\gamma(a)$ every closest point $y$ has a representative $t$ in that parameter ball. The normal equation yields $t=g(x)$, hence $y=\gamma(g(x))$.

In particular, $\pi(x)=\gamma(g(x))$ near $\gamma(a)$ and every closest point equals $\pi(x)$ there. Composition makes $\gamma\circ g$ of class $C^2$ near $\gamma(a)$, and agreement on a neighborhood transfers this regularity to $\pi$. Let $G$ be the set of points of $E$ at which the closest point is unique and $\pi$ is $C^2$ at the point. The preceding argument puts each $\gamma(a)$ in the interior $U$ of $G$. On this open set $\pi$ has the required uniqueness and regularity, and the identities from its original choice give
$$
f(x)=\langle x-\pi(x),x-\pi(x)\rangle
\qquad (x\in U).
$$
The right-hand side is $C^2$ on $U$ by subtraction and the inner product rule, so $f$ is $C^2$ there as well.

### Differentiation on the open neighborhood

Put $Q(y)=y-\pi(y)$ and $A(y)=I-D\pi(y)$, where $I$ is the identity linear map on $E$. At each $y\in U$ one has $DQ(y)=A(y)$. Since $U$ is open, $f$ agrees with $\langle Q,Q\rangle$ on a neighborhood of each such $y$, so their derivatives agree there. For each fixed $w\in E$, the inner product rule and symmetry give
$$
Df(y)w=2\langle A(y)w,Q(y)\rangle.
$$
Fix $x\in U$. Both sides agree on a neighborhood of $x$ and are differentiable there. Evaluating a linear map on the fixed vector $w$ is a continuous linear operation. Thus the derivative of $y\mapsto Df(y)w$ at $x$ in direction $v$ is $D^2f(x)[v,w]$, and that of $y\mapsto A(y)w$ is $-D^2\pi(x)[v,w]$. Applying the inner product rule again gives
$$
D^2f(x)[v,w]
=2\langle -D^2\pi(x)[v,w],Q(x)\rangle
+2\langle A(x)w,A(x)v\rangle.
$$
The positive term comes from differentiating $Q$ in the second slot, since $DQ(x)v=A(x)v$. Substituting the definitions of $Q$ and $A$ gives the stated formula.

## Lean statements

- `OMA.S_mo_238688.main` states the theorem, and `OMA.solution` proves it. [Lean statement](statement.lean) · [Lean proof](proof.lean)
- `OMA.JordanDistance.Space` denotes Euclidean $\mathbb R^3$. In the same namespace, `periodicRepresentative` puts a parameter in a chosen half-open period, `periodicLocalInjectivity` proves injectivity for two parameters less than one period apart, and `periodicRange` identifies the curve image with the image of a closed period.
- `OMA.JordanDistance.localizeMinimizers` shows that all closest points have parameters arbitrarily near a specified curve parameter when the ambient point is sufficiently close to the corresponding curve point.
- `OMA.JordanDistance.normal` defines $N$. The lemma `OMA.JordanDistance.normalBranch` gives the local implicit function for its zeros, and `OMA.JordanDistance.normal_of_minimizer` shows that an infimum-attaining parameter satisfies the normal equation.
- `OMA.JordanDistance.squaredDistanceHessian` proves the derivative identity for $C^2$ maps $f$ and $\pi$ on an open set where $f(x)=\|x-\pi(x)\|^2$.
