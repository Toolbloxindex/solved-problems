# A seven-dimensional counterexample to the osculating ellipsoid problem

## Source and exact scope

The problem asks whether a smooth, origin-symmetric, strictly convex body contains a determinant-one linear image of one of its osculating ellipsoids, with an origin-centered osculating ellipsoid available at every boundary point. The catalogue credits K. P. for the problem. [MathOverflow problem 219837](https://mathoverflow.net/questions/219837)

The Lean statement comes from the upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`, with statement credited to @max-otc. It describes the body by its gauge, with $K=\{f\le1\}$ and boundary $\{f=1\}$. A real symmetric positive definite matrix $A$ defines the ellipsoid $E_A=\{y:y^{\mathsf T}Ay\le1\}$. The contact condition at $x$ is $f(y)^2-y^{\mathsf T}Ay=o(\|y-x\|^2)$ as $y\to x$. Lean uses the maximum coordinate norm, which gives the same little-$o$ condition as the Euclidean norm by equivalence of norms in finite dimensions.

The Lean proof refutes the claim that containment holds in every positive dimension. In the example, the body is seven-dimensional, smooth, origin-symmetric, and strictly convex. It has an osculating ellipsoid at each boundary point, yet none of its osculating ellipsoids can be moved inside the body by a determinant-one linear map. Thus the answer to the problem is negative.

**Counterexample.** On $\mathbb R^7$, set $f(0)=0$ and, for $y\ne0$, set

$$
f(y)=\sqrt{\frac{1}{4}\left(3\sum_{i=1}^7 y_i^2+
\frac{\sum_{i=1}^7 y_i^4}{\sum_{i=1}^7 y_i^2}\right)}.
$$

The gauge is $C^\infty$ and positive on $\mathbb R^7\setminus\{0\}$. For all $c\in\mathbb R$ and $y\in\mathbb R^7$, $f(cy)=|c|f(y)$, and for all $u,v\in\mathbb R^7$, $f(u+v)\le f(u)+f(v)$. If $u\ne v$ and $f(u),f(v)\le1$, then $f((u+v)/2)<1$. For every $x$ with $f(x)=1$, there exists a symmetric positive definite $A$ with $f(y)^2-y^{\mathsf T}Ay=o(\|y-x\|^2)$ as $y\to x$. For every such $x$, every symmetric positive definite $A$ satisfying that contact condition at $x$, and every $T\in SL(7,\mathbb R)$, there is a $y\in\mathbb R^7$ with $y^{\mathsf T}Ay\le1$ and $f(Ty)>1$.

## Proof

### The gauge and its unit ball

Write $s(y)=\sum_i y_i^2$ and $q(y)=f(y)^2$, with all coordinate sums over $1,\ldots,7$. For $y\ne0$ define $a_i(y)=y_i^2/s(y)$. These numbers lie in $[0,1]$ and sum to one, so $s(a(y))\le1$. For any $b\in\mathbb R^7$, define

$$
w_i(b)=\frac{3+2b_i-s(b)}4,\qquad
B_b(y)=\sum_i w_i(b)y_i^2,\qquad
e_b(y)_i=y_i^2-b_i s(y).
$$

For $y\ne0$, completing the square gives

$$
q(y)=B_b(y)+\frac{s(e_b(y))}{4s(y)}.
$$

Indeed, the numerator of the correction expands to $\sum_i y_i^4-2s(y)\sum_i b_i y_i^2+s(y)^2s(b)$. Substituting it cancels the terms involving $b$ in $B_b$. Thus $B_b\le q$ everywhere, including at the origin, where both are zero. Equality holds at $y\ne0$ for $b=a(y)$. For this choice of $b$, every $w_i(b)$ is at least $1/2$ by the bounds on $a(y)$ and $s(a(y))$.

The formula gives $q(y)\ge 3s(y)/4>0$ for $y\ne0$. There $q$ is a quotient and sum of polynomials with nonzero denominator, so its positive square root is smooth. Scaling the formula gives $q(cy)=c^2q(y)$ when $c$ and $y$ are nonzero, and the same identity holds if either is zero. Taking the square root gives absolute homogeneity.

To prove convexity of $K=\{f\le1\}$, take $u,v\in K$ and $t\in[0,1]$. If $z=tu+(1-t)v$ is zero, it belongs to $K$. Otherwise set $b=a(z)$. Expanding the squares yields

$$
tB_b(u)+(1-t)B_b(v)-B_b(z)
=t(1-t)B_b(u-v)\ge0.
$$

Since $B_b(z)=q(z)$ and $B_b(u)\le q(u)\le1$, $B_b(v)\le q(v)\le1$, this gives $q(z)\le1$. For $0<t<1$ and $u\ne v$, the right side is strictly positive because every weight is positive and some coordinate of $u-v$ is nonzero. Thus every interior point of the segment has $f<1$, including the midpoint required by the Lean statement. This also holds if $z=0$.

For nonzero $u,v$, put $d=f(u)+f(v)>0$. The vectors $u/f(u)$ and $v/f(v)$ have gauge one. Their convex combination with weights $f(u)/d$ and $f(v)/d$ equals $(u+v)/d$, so absolute homogeneity gives $f(u+v)\le d$. When either vector is zero the triangle inequality is an equality.

For each coordinate $i$, let $e_i$ be the corresponding unit vector and choose $b=e_i$. The weights are $w_i(e_i)=1$ and $w_j(e_i)=1/2$ for $j\ne i$. Hence $y_i^2\le B_{e_i}(y)\le q(y)$, giving $|y_i|\le f(y)$. In particular $K\subseteq[-1,1]^7$. The triangle inequality and absolute homogeneity give $|f(u)-f(v)|\le f(u-v)\le\sum_i |u_i-v_i|f(e_i)$, so $K$ is closed and contains a neighborhood of zero. It is therefore a convex body, and absolute homogeneity makes it origin-symmetric. Continuity and radial scaling identify its boundary with $\{f=1\}$. At any point $x$ on this level set the radial derivative of $f$ in direction $x$ is $f(x)=1$, so the implicit function theorem gives a smooth boundary.

### Second-order contact at every boundary point

Fix $x\ne0$ and put $a=a(x)$. Define a linear map $R_x$ and a matrix $A_x$ by

$$
(R_xy)_i=x_i y_i-a_i(x\cdot y),\qquad
A_x=\operatorname{diag}(w_i(a))+\frac{R_x^{\mathsf T}R_x}{s(x)}.
$$

Its quadratic form is $B_a(y)+s(R_xy)/s(x)$. It is symmetric positive definite because $B_a(y)>0$ for $y\ne0$ and the correction is nonnegative.

Expanding $s(x+h)=s(x)+2x\cdot h+s(h)$ and using $a_i s(x)=x_i^2$ gives $e_a(x+h)=2R_xh+e_a(h)$ and $R_xx=0$. As $h\to0$, each coordinate of $R_xh$ is $O(\|h\|)$ and each coordinate of $e_a(h)$ is $O(\|h\|^2)$. The difference of the squares of $e_a(x+h)_i$ and $2(R_xh)_i$ is $e_a(h)_i$ times their sum, so it is $o(\|h\|^2)$. Summing gives

$$
s(e_a(x+h))=4s(R_xh)+o(\|h\|^2),\qquad
s(e_a(x+h))=O(\|h\|^2).
$$

For $h$ near zero, $x+h\ne0$. The coefficient $1/(4s(x+h))$ tends to $1/(4s(x))$, so replacing it by its limit in the square-completion identity changes the correction by $o(\|h\|^2)$. Consequently

$$
q(x+h)=B_a(x+h)+\frac{s(R_xh)}{s(x)}+o(\|h\|^2)
      =(x+h)^{\mathsf T}A_x(x+h)+o(\|h\|^2).
$$

Every boundary point is nonzero since $f(0)=0$, so $A_x$ supplies the required ellipsoid there. To see the geometric contact, take a boundary point $x$ and let $u_0=x/\|x\|_2$. In unit directions $u$ near $u_0$ the two boundaries have radial functions $1/f(u)$ and $1/\sqrt{u^{\mathsf T}A_xu}$. Evaluating the contact estimate at $y=\|x\|_2u$ and using homogeneity shows that $f(u)^2-u^{\mathsf T}A_xu=o(\|u-u_0\|_2^2)$. Both squared gauges are smooth and positive near $u_0$, so taking reciprocal square roots preserves the little-$o$ estimate. The radial functions therefore agree through second order at $u_0$.

### Every osculating matrix has determinant below one

For fixed $x\ne0$, write $S=s(a(x))$. Since $R_x e_i=x_i(e_i-a)$, its squared length is $x_i^2(1-2a_i+S)$. The identity $\sum_i x_i^2a_i=s(x)S$ now gives $\sum_i s(R_xe_i)=s(x)(1-S)$. Also $\sum_i a_i=1$, so summing the diagonal entries gives

$$
\operatorname{tr} A_x=\frac{7(3-S)+2}{4}+1-S
=\frac{27-11S}{4}\le\frac{27}{4}<7.
$$

Let $A$ be any matrix osculating at the same $x$. Subtracting the contact estimates gives $D(y)=o(\|y-x\|^2)$ for $D(y)=y^{\mathsf T}(A-A_x)y$. In particular $D(x)=0$ by continuity. Along $x\pm t e_i$, each error is $o(t^2)$. Expanding and adding cancels the linear terms, so

$$
D(x+t e_i)+D(x-t e_i)=2t^2\bigl(A_{ii}-(A_x)_{ii}\bigr)=o(t^2).
$$

Dividing by $t^2$ for $t\ne0$ and taking the limit shows that the diagonal entries agree. Hence $\operatorname{tr} A=\operatorname{tr} A_x<7$.

For any symmetric positive definite $7\times7$ matrix $H$, the spectral theorem gives positive eigenvalues $\lambda_1,\ldots,\lambda_7$ whose sum is $\operatorname{tr} H$ and whose product is $\det H$. The real exponential inequality $1+u\le \exp(u)$ applied to $u=\lambda_i-1$ gives $\lambda_i\le\exp(\lambda_i-1)$. Multiplying these bounds yields

$$
\det H\le\exp(\operatorname{tr} H-7).
$$

Applying this to the positive definite osculating matrix $A$ gives $\det A<1$.

### Containment forces determinant at least one

Suppose a symmetric positive definite $A$ and $T\in SL(7,\mathbb R)$ satisfy $f(Ty)\le1$ whenever $y^{\mathsf T}Ay\le1$. For $y\ne0$, positive definiteness permits normalization by $\sqrt{y^{\mathsf T}Ay}$. Applying containment and the coordinate bound to the normalized vector gives $|(Ty)_i|\le\sqrt{y^{\mathsf T}Ay}$ for every $i$. Squaring gives $(Ty)_i^2\le y^{\mathsf T}Ay$, which also holds at $y=0$.

Set $U=T^{-1}$ and $C=U^{\mathsf T}AU$. The inverse exists since $\det T=1$. The matrix $C$ is symmetric positive definite by invertibility of $U$, and $\det C=\det A$ since $\det U=1$. Substituting $y=Uz$ gives $z_i^2\le z^{\mathsf T}Cz$ for all $z$. Take $z=C^{-1}e_i$. Then $z_i=(C^{-1})_{ii}$ and $z^{\mathsf T}Cz=z^{\mathsf T}e_i=(C^{-1})_{ii}$. The resulting inequality $((C^{-1})_{ii})^2\le (C^{-1})_{ii}$ forces $(C^{-1})_{ii}\le1$. Summing over the seven coordinates gives $\operatorname{tr}(C^{-1})\le7$. The inverse of a symmetric positive definite matrix is symmetric positive definite, with reciprocal eigenvalues. The determinant bound therefore gives

$$
\frac{1}{\det A}=\det(C^{-1})\le\exp(\operatorname{tr}(C^{-1})-7)\le1.
$$

Since $\det A>0$, containment forces $\det A\ge1$. This contradicts $\det A<1$ for every osculating matrix at every boundary point of $K$.

Lean checks the natural-number inequality $1\le7$ when applying the universal assertion in dimension seven. The finite sums are over $\mathrm{Fin}\,7=\{0,\ldots,6\}$ in Lean. For arbitrary $i,j$ in this set, the coordinate bound uses numerical simplification in the two cases $j=i$ and $j\ne i$, where the weights $w_j(e_i)$ are $1$ and $1/2$, respectively. The contact and determinant estimates hold for arbitrary real inputs satisfying their stated hypotheses.

## Lean statements

- `OMA.S_mo_219837.quad` is the quadratic form $y\mapsto y^{\mathsf T}Ay$. `OMA.S_mo_219837.IsOsculating` requires positive definiteness and the second-order little-$o$ condition.
- `OMA.S_mo_219837.main` states the upstream universal existence claim. [Lean statement](statement.lean)
- `MO219837.gauge` and `MO219837.osc` define the gauge and the osculating matrix. `MO219837.gauge_smooth`, `MO219837.gauge_pos`, `MO219837.gauge_zero`, `MO219837.gauge_smul`, `MO219837.gauge_triangle`, and `MO219837.gauge_strict` establish the gauge hypotheses. `MO219837.osc_osculating` proves contact and positive definiteness at every nonzero point.
- `MO219837.trace_osc` gives the strict trace bound for the constructed matrix. `MO219837.osculating_diag` shows that two osculating matrices at the same point have the same diagonal. `MO219837.det_le_exp_trace` bounds the determinant of a positive definite matrix in terms of its trace, and `MO219837.det_one_le_of_fits` gives the opposite determinant bound under containment.
- `OMA.disproof` negates the proposition stated by `OMA.S_mo_219837.main`. Its proof assumes the universal claim, specializes it to the seven-dimensional gauge, and derives contradictory bounds on $\det A$. [Lean proof](proof.lean)
