# An ellipse admits arc-length quadrature exactly when it is a circle

## Source and exact scope

In 2015, BigM asked whether finitely many weighted evaluations inside an ellipse can reproduce the integral of every polynomial against boundary arc length. The formal statement, credited to @TannerHurst, answers the full problem. For a circle, evaluating at the centre and multiplying by the circumference works for every complex polynomial. For an ellipse with unequal semi-axes, no fixed finite choice of interior points and nonzero complex weights works for all such polynomials. [MathOverflow problem 200408](https://mathoverflow.net/questions/200408)

The ellipse has centre $z_0\in\mathbb C$, axis direction $u\in\mathbb C$ with $|u|=1$, and positive semi-axes $a,b$. Its boundary is traced once by
$$
\gamma(t)=z_0+u(a\cos t+i b\sin t),\qquad 0\le t\le 2\pi.
$$
Its interior consists of the points $z_0+u(x+iy)$ with $x,y\in\mathbb R$ and $(x/a)^2+(y/b)^2<1$. The integral against arc length is taken over the boundary, with density $|\gamma'(t)|$ in this parametrization. The polynomials have complex coefficients, and the weights are nonzero complex numbers. The nodes may repeat. The formal property allows an empty list, which cannot satisfy the identity because the constant polynomial $1$ integrates to the positive perimeter.

**Theorem.** For every $z_0,u\in\mathbb C$ and $a,b\in\mathbb R$ with $|u|=1$, $a>0$, and $b>0$, the following property holds if and only if $a=b$. There exist $N\in\mathbb N$, interior points $z_1,\ldots,z_N$, and weights $c_1,\ldots,c_N\in\mathbb C\setminus\{0\}$ such that for every $P\in\mathbb C[X]$,
$$
\int_0^{2\pi} P(\gamma(t))\,|\gamma'(t)|\,dt
=\sum_{j=1}^N c_jP(z_j).
$$

## Proof

### The circle formula

If $a=b$, take the single node $z_0$ with weight $2\pi a$. The interior condition holds with $x=y=0$, and the weight is positive. Write $u=e^{i\theta}$ with $\theta=\arg u$, using $|u|=1$. Then $\gamma(t)=z_0+a e^{i(t+\theta)}$ and $|\gamma'(t)|=a$.

The mean value property for holomorphic functions gives $P(z_0)$ as the angular average of $P$ on the circle, since $P$ is holomorphic on the whole plane and continuous on the closed disk. The angular average is unchanged by the shift $\theta$ because the integrand is $2\pi$-periodic. Thus the integral against arc length is $2\pi aP(z_0)$.

### The normalized path and its moments

Suppose now that $a\ne b$ and put
$$
A=\frac{a+b}{2},\qquad q=\frac{a-b}{a+b},\qquad r=q^2.
$$
Since $a,b>0$, we have $A>0$ and $-(a+b)<a-b<a+b$. Hence $0<|q|<1$ and $0<r<1$. Also $a=A(1+q)$ and $b=A(1-q)$. Euler's formula gives
$$
\gamma(t)=z_0+uA(e^{it}+q e^{-it}).
$$
Differentiating the original sine and cosine parametrization and using $|u|=1$ gives
$$
|\gamma'(t)|=\sqrt{a^2\sin^2 t+b^2\cos^2 t}=A S(t),
\qquad S(t)=\sqrt{1+q^2-2q\cos(2t)}.
$$
The second equality follows from $\sin^2 t+\cos^2 t=1$ and $\cos^2 t-\sin^2 t=\cos(2t)$. The radicand is at least $(1-|q|)^2>0$. Thus $S$ is continuous, positive and differentiable.

For each integer $k$ write $W_k(t)=e^{2ikt}$ and set
$$
m_k=\int_0^{2\pi} W_k(t)S(t)\,dt.
$$
Since $W_0=1$ and $S$ is continuous and positive on an interval of positive length, $m_0$ is a positive real number. The change of variable $t\mapsto 2\pi-t$ preserves $S$ and sends $W_k$ to $W_{-k}$, giving $m_{-k}=m_k$.

To derive a recurrence, differentiate $W_k S^3$. The derivatives are $W_k'=2ikW_k$ and $(S^3)'=6q\sin(2t)S$, the latter by the chain rule on the positive radicand. The product rule, together with $S^2=1+r-2q\cos(2t)$, gives
$$
(W_k S^3)'=
iS\bigl(2k(1+r)W_k-q(2k+3)W_{k+1}-q(2k-3)W_{k-1}\bigr).
$$
Here $2\cos(2t)=W_1+W_{-1}$, $2i\sin(2t)=W_1-W_{-1}$, and $W_jW_k=W_{j+k}$. The derivative is continuous, so the fundamental theorem of calculus applies. The two endpoint values of $W_kS^3$ agree because $W_k(0)=W_k(2\pi)=1$ and $S(0)=S(2\pi)$. Integrating, cancelling $i$, and setting $k=n+1$ yields, for every $n\ge 0$,
$$
q(2n+5)m_{n+2}-(2n+2)(1+r)m_{n+1}+q(2n-1)m_n=0. \tag{1}
$$

### What quadrature would imply for the moments

Let $L(z)=(z-z_0)/(uA)$, which is defined since $u\ne 0$ and $A>0$, and let $p(z)=L(z)^2-2q$. On the boundary,
$$
p(\gamma(t))=W_1(t)+rW_{-1}(t).
$$
Indeed, the cross term in $(e^{it}+q e^{-it})^2$ is $2q$. The two terms in the resulting expression have product $r$.

Define the polynomials $P_n$ by $P_0=2$, $P_1=p$, and $P_{n+2}=pP_{n+1}-rP_n$. Whenever two complex numbers $\alpha,\beta$ have sum $p(z)$ and product $r$, one has
$$
P_n(z)=\alpha^n+\beta^n
$$
for all $n\ge 0$. The cases $n=0,1$ follow from the definitions, and the induction follows by expanding $(\alpha+\beta)(\alpha^{n+1}+\beta^{n+1})-\alpha\beta(\alpha^n+\beta^n)$. On the boundary this gives $P_n(\gamma(t))=W_n(t)+r^nW_{-n}(t)$. Since the integrands are continuous, linearity of the integral and $m_{-n}=m_n$ give
$$
\int_0^{2\pi} P_n(\gamma(t))\,|\gamma'(t)|\,dt=A(1+r^n)m_n.
$$

At each proposed node $z_j$, take $\alpha_j,\beta_j$ with sum $p(z_j)$ and product $r$. Such a pair exists because every complex number has a square root. If $d_j^2=p(z_j)^2-4r$, the pair is $(p(z_j)+d_j)/2$ and $(p(z_j)-d_j)/2$. Both entries are nonzero since their product is $r\ne 0$. Applying the quadrature identity to every $P_n$ and dividing by $A$ now gives
$$
(1+r^n)m_n=\sum_{j=1}^N \frac{c_j}{A}(\alpha_j^n+\beta_j^n).
$$
Group terms with the same base by summing their weights, then discard any base with total weight zero. This yields a finite set $B$ of distinct nonzero complex bases and nonzero weights $w_y$ such that
$$
(1+r^n)m_n=\sum_{y\in B} w_y y^n\qquad(n\ge 0). \tag{2}
$$
At $n=0$ the left-hand side is $2m_0\ne 0$, so $B$ is nonempty. This deduction uses only the finite evaluation formula and applies in particular to the required interior nodes.

### The recurrence excludes the finite sum

We use the following uniqueness fact. If $x\ne 0$ and $(Un+V)x^n$ equals a finite sum of sequences $(an+c)y^n$ for every $n\ge 0$, with every base $y$ different from $x$, then $U=V=0$. To see this, let $E$ be the forward shift on sequences, $(Ef)_n=f_{n+1}$. On the sequence $(an+c)y^n$, the operator $(E-d)^2$ gives
$$
\bigl(a(y-d)^2n+c(y-d)^2+2y(y-d)a\bigr)y^n.
$$
This follows by expanding $E^2-2dE+d^2$ and collecting the coefficients of $n$ and $1$. It kills a term with base $d$. For a term with base $x\ne d$, the resulting affine coefficients determine the original ones, since the slope is multiplied by $(x-d)^2$ and, once the slope is known, the same nonzero factor multiplies the constant term. If the sum on the right is empty, the cases $n=0,1$ give $V=0$ and then $U=0$. Otherwise, apply the operator with $d$ equal to one of the bases on the right. The induction hypothesis forces both transformed coefficients on the left to vanish. Since $x\ne d$, the original coefficients vanish as well.

Multiply (1) by $(1+r^n)(1+r^{n+1})(1+r^{n+2})$ and use (2) at $n,n+1,n+2$. For each $y\in B$, the resulting relation contributes
$$
\begin{aligned}
w_y y^n\bigl[&
q(2n+5)y^2(1+r^n)(1+r^{n+1})\\
&-(2n+2)(1+r)y(1+r^n)(1+r^{n+2})\\
&+q(2n-1)(1+r^{n+1})(1+r^{n+2})\bigr].
\end{aligned}
$$
The sum of these contributions is zero. Each product of factors in the bracket is a polynomial of degree two in $R=r^n$. In the order displayed, these polynomials are $1+(1+r)R+rR^2$, $1+(1+r^2)R+r^2R^2$, and $1+(r+r^2)R+r^3R^2$. Thus the relation consists of affine coefficients in $n$ multiplying powers with bases $y$, $ry$, and $r^2y$.

Choose $x\in B$ of maximal modulus. Since $0<r<1$ and each $y\in B$ is nonzero, both $ry$ and $r^2y$ have modulus strictly less than $|y|\le |x|$. Among the unscaled bases, only $y=x$ gives $x$. Move the other terms to the other side and apply the uniqueness fact to the term at base $x$. Its coefficient of $n$ and its constant coefficient must both vanish. Using $w_x\ne 0$ gives
$$
\begin{aligned}
2qx^2-2(1+r)x+2q&=0,\\
5qx^2-2(1+r)x-q&=0.
\end{aligned}
$$
Subtracting gives $3q(x^2-1)=0$, so $x=1$ or $x=-1$ because $q\ne 0$. For $x=1$ the first equation reduces to $-2(q-1)^2=0$. For $x=-1$ it reduces to $2(q+1)^2=0$. Either value of $q$ contradicts $|q|<1$. The quadrature identity is therefore impossible when $a\ne b$.

## Lean statements

- `OMA.S_mo_200408.ellipsePath`, `IsInside`, `arcLengthIntegral`, and `IsArcLengthQuadratureDomain` in the same namespace define the boundary path, interior, integral, and polynomial quadrature property, respectively.
- `OMA.S_mo_200408.main` states the equivalence between the quadrature property and equality of the positive semi-axes for every centre and unit axis direction. `OMA.solution` proves that exact statement.
- The private lemmas `ellipse_circle_path` and `circle_quad` identify the equal-axis path with a shifted circle parametrization and prove the one-node formula via the circle average theorem.
- The private lemmas `normalized_path` and `normalized_speed` give the rescaled formulas for the path and speed. `moment_neg` and `moment_zero_ne` give moment symmetry and nonvanishing at zero. `integrand_deriv` and `moment_recurrence` give the derivative identity and its integrated recurrence.
- The private lemmas `pairPoly_eval` and `product_sum_exists` express the polynomial evaluations as paired powers and supply a pair at every node. `integral_wave_pair` evaluates their arc-length integrals in terms of the moments, and `exp_group` combines equal bases and retains the nonzero total weights.
- The private lemma `exp_affine_unique` isolates the coefficient at a nonzero base distinct from the others. `exp_recurrence_impossible` proves that the weighted moments cannot have a finite exponential representation. For each $y\in B$ and every $n\in\mathbb N$, Lean expands the sum over the three scaling exponents $j=0,1,2$ and checks symbolically that the terms with bases $r^j y$ sum to the displayed contribution from $y$ after multiplying the recurrence by the three factors. The lemma `normalized_not_quadrature` applies the obstruction to the normalized unequal-axis ellipse.

[Lean statement](statement.lean) · [Lean proof](proof.lean)
