# Two covariant-derivative conditions rule out limit cycles for analytic fields on the sphere

## Source and exact scope

The [2018 MathOverflow problem](https://mathoverflow.net/questions/292986) asks for an analytic tangent field on the unit round sphere with a limit cycle and one of two vanishing covariant derivatives. The checked field is given by an ambient map $X:\mathbb R^3\to\mathbb R^3$ analytic in a neighborhood of each point of the sphere and tangent along the sphere. The round derivative in a tangent direction is the tangent projection of the ambient derivative. The rotation at $x$ is $J_xv=x\times v$. A limit cycle is the image of a nonconstant periodic integral curve in the sphere, isolated among periodic orbit images in an ambient open neighborhood.

**Theorem.** Such a field cannot have a limit cycle if either $\nabla_X X=0$ everywhere on the sphere or $\nabla_X(JX)=0$ everywhere on the sphere.

## Proof

Let $a=DX(x)[X(x)]$. The first condition says its tangential projection is zero. For the second, the ambient derivative of $x\mapsto x\times X(x)$ in direction $X(x)$ equals
$$
X(x)\times X(x)+x\times a=x\times a.
$$
This vector is already tangent, so the second condition gives $x\times a=0$. Crossing with $x$ again gives $x(x\cdot a)-a=0$, since $\|x\|=1$. Thus in either case $a$ is radial at each $x$.

Fix a unit point $p$ with $X(p)\ne0$, put $k=\|X(p)\|$ and set $u=X(p)/k$. First construct a local integral curve $\gamma$ from $p$. Near $p$ the map
$$
y\longmapsto X(y)-\frac{y\cdot X(y)}{\|y\|^2}\,y
$$
is continuously differentiable, so local ODE existence applies. This map is orthogonal to $y$, so the derivative of $\|\gamma\|^2$ along its integral curve vanishes. The curve remains on the sphere locally, where the projected field equals $X$. Now differentiate $\gamma\cdot X(\gamma)=0$. Since $\gamma'=X(\gamma)$ and $(X(\gamma))'$ is radial, this gives
$$
(X(\gamma))'=-\|X(\gamma)\|^2\gamma.
$$
Consequently the derivative of $\|X(\gamma)\|^2$ is zero by tangency. The local curve and its velocity solve $\gamma''=-k^2\gamma$ with initial position $p$ and velocity $ku$.

Let $C(\theta)=p\cos\theta+u\sin\theta$. The curve $C(kt)$ solves the same equation with the same initial conditions. For the difference $a(t)=\gamma(t)-C(kt)$ and its derivative $b(t)$, the quantity $k^2\|a(t)\|^2+\|b(t)\|^2$ has derivative zero because $a'=b$ and $b'=-k^2a$. It vanishes initially, so the two curves and velocities agree near zero. In particular $X(C(\theta))=kC'(\theta)$ there. Both sides are analytic for every real $\theta$ because the entire circle stays on the sphere, so the real analytic identity theorem gives this identity for every $\theta$. It implies $C(\theta)\times X(C(\theta))=k(p\times u)$ all along the circle, using $C(\theta)\times C'(\theta)=p\times u$.

Put $n=p\times u$, a unit normal. For sufficiently small $\epsilon>0$, the point $q=p\cos\epsilon+n\sin\epsilon$ has $X(q)\ne0$ by continuity, and $n\cdot q>0$. By the same argument its great circle $D(\theta)=q\cos\theta+v\sin\theta$, where $v=X(q)/\|X(q)\|$, has constant vector $D(\theta)\times X(D(\theta))=\|X(q)\|(q\times v)$. The function $\theta\mapsto n\cdot D(\theta)$ has opposite signs at $0$ and $\pi$, so the second circle meets the plane $n^\perp$ at a unit point. This point belongs to the first circle because $p,u$ are an orthonormal basis of $n^\perp$. At the point of intersection the two constant vectors must agree. Their scalar products with $q$ disagree: the second is orthogonal to $q$ and the first has scalar product $k(n\cdot q)>0$.

This contradiction rules out $X(p)\ne0$ at any point of the sphere. Every integral curve in the sphere therefore has derivative zero everywhere and is constant. In particular there is no nonconstant periodic integral curve to be a limit cycle.

## Lean statements

OMA.S_mo_292986.main asserts existence of an analytic tangent field with a limit cycle and one of the vanishing derivative conditions. OMA.disproof proves its negation. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030011/results/mo-292986/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030011/results/mo-292986/proof.lean)
