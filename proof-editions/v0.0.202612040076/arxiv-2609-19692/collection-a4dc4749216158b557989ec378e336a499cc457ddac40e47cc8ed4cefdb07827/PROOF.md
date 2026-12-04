# For natural numbers $0<m<n$, the normalized tangent coordinates of $y^m=x^n$ at $x\ne0$ over $\mathbb C$ have closure given by $b^{n-m}=a^n$

## Source and exact scope

Yuji Okitani’s paper conjectures Radon invariance for microlocal perverse schobers supported on the open conormal to a hypersurface germ. The abstract reports that the paper proves Radon invariance for the complex curves $y^m=x^n$. [Microlocal Perverse Schobers and Radon Transform](https://arxiv.org/abs/2609.19692)

This theorem uses the statement from LeftToSolve's open-math-agents repository (commit a6955ee74b54dd6a5a17c7ee915f3a61a996b845). The Lean statement identifies the dual-curve calculation with Section 9.2 of Okitani’s paper. The closure equality is a supporting result about the tangent geometry of the curves in the source problem.

For natural numbers $0<m<n$, a point $(x,y)$ of $y^m=x^n$ with $x\ne0$ also has $y\ne0$. At such a point $my^{m-1}$ is nonzero, so implicit differentiation gives slope $A=nx^{n-1}/(my^{m-1})=(n/m)(y/x)$, using $x^n=y^m$. Writing the tangent line as $Y=AX-B$ gives $B=Ax-y=((n-m)/m)y$. Dividing $A$ by $n/m$ and $B$ by $(n-m)/m$ gives the normalized coordinates $(a,b)=(y/x,y)$.

For every pair of positive integers $m<n$, a complex pair is a limit of normalized tangent coordinates from curve points with nonzero first coordinate exactly when its second coordinate raised to $n-m$ equals its first coordinate raised to $n$.

**Theorem.** For all $m,n\in\mathbb N$ with $0<m<n$, define

$$
T_{m,n}=\{(y/x,y)\in\mathbb C^2 : (x,y)\in\mathbb C^2,\ x\ne0,\ y^m=x^n\}.
$$

In the usual topology on $\mathbb C^2$,

$$
\overline{T_{m,n}}=\{(a,b)\in\mathbb C^2 : b^{n-m}=a^n\}.
$$

## Proof

Put $k=n-m$ and let $E$ be the set of pairs satisfying $b^k=a^n$. Since $m<n$, both $k$ and $n$ are positive and $k+m=n$.

If $(y/x,y)\in T_{m,n}$ comes from $(x,y)$ with $x\ne0$ and $y^m=x^n$, then

$$
y^k x^n=y^k y^m=y^{k+m}=y^n.
$$

Dividing by $x^n\ne0$ gives $y^k=(y/x)^n$. Thus $T_{m,n}\subseteq E$. The maps $(a,b)\mapsto b^k$ and $(a,b)\mapsto a^n$ are continuous because coordinate projections and powers are continuous. Their equality set $E$ is closed, so $\overline{T_{m,n}}\subseteq E$.

Now take $(a,b)\in E$ with $b\ne0$. Since $a^n=b^k\ne0$, we have $a\ne0$. Take $(x,y)=(b/a,b)$, so $x\ne0$. The defining equation of $E$ gives

$$
x^n=\frac{b^n}{a^n}=\frac{b^{m+k}}{b^k}=b^m=y^m.
$$

Also $y/x=b/(b/a)=a$. Hence every such $(a,b)$ belongs to $T_{m,n}$ itself.

If $(a,b)\in E$ has $b=0$, then $a^n=0$ and therefore $a=0$. Define the continuous map $f\colon\mathbb C\to\mathbb C^2$ by $f(t)=(t^k,t^n)$. For $t\ne0$, its second coordinate is nonzero and

$$
(t^n)^k=t^{nk}=t^{kn}=(t^k)^n.
$$

The preceding construction puts $f(t)$ in $T_{m,n}$. Consequently the closed set $f^{-1}(\overline{T_{m,n}})$ contains every nonzero complex number. It contains $0$ as well, since $0$ lies in the closure of the nonzero complex numbers, as witnessed by the sequence $1/j$ for positive integers $j$. Since $k,n>0$, we have $f(0)=(0,0)$, so the origin belongs to $\overline{T_{m,n}}$. This proves $E\subseteq\overline{T_{m,n}}$ and completes the equality.

## Lean statements

- `OMA.S_arxiv_2609_19692.normalizedTangents` defines $T_{m,n}$ as the image of the specified points under $(x,y)\mapsto(y/x,y)$. [Lean statement](statement.lean)
- `OMA.S_arxiv_2609_19692.main` states the closure equality for all natural numbers $0<m<n$. [Lean statement](statement.lean)
- `OMA.normalizedTangents_of_equation` shows that if $m<n$, $b\ne0$ and $b^{n-m}=a^n$, then $(a,b)$ belongs to the normalized tangent image. [Lean proof](proof.lean)
- `OMA.solution` proves the type of `OMA.S_arxiv_2609_19692.main` by showing both inclusions. [Lean proof](proof.lean)
