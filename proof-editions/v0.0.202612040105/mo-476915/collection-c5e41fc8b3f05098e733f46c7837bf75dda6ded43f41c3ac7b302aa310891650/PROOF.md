# Joint convergence to zero at the initial time for real-valued heat solutions smooth on $(0,T)\times\mathbb R^n$ with zero distributional initial trace, for all $n\in\mathbb N$ and $T>0$

## Source and exact scope

The MathOverflow problem, credited in the catalogue to Desura, asks whether every distributional solution of the heat equation with zero distributional initial data extends continuously by zero to the initial time. The displayed weak identity omits the adjoint operator on the test function. For the stated heat equation, the pairing is with $-\partial_t\phi-\Delta_x\phi$. The author confirms that the initial data are zero. [MathOverflow problem](https://mathoverflow.net/questions/476915) · [Author's clarification](https://mathoverflow.net/questions/476915#comment1277344_476915)

The comment of 20 March 2025 already gives the continuity answer. It argues for smoothness up to the initial time by extending the solution by zero to negative times, and cites Aronson with a caveat about the definitions of weak solution and initial value and an extra assumption in the cited treatment. [MathOverflow comment](https://mathoverflow.net/questions/476915#comment1277380_476915)

Statement credited to @deepqntm in the upstream repository at commit `dd3cf696f673c65efade2c38da5d4525817537ea`. The Lean theorem applies in every Euclidean dimension and for every positive final time. For a real-valued heat solution smooth in space and time throughout the open strip, suppose its pairing with every compactly supported smooth spatial test tends to zero as time decreases to zero. Then the solution approaches zero as space and positive time approach any point of the initial slice together. The problem already invokes interior hypoellipticity to obtain a smooth representative. At every interior time this representative gives the original distributional slice, since their pairings with each fixed test are continuous in time and agree almost everywhere. The checked boundary limit therefore answers the continuity question on $[0,T)\times\mathbb R^n$.

**Theorem.** Let $n\in\mathbb N$ (including $0$), let $T>0$, and let $u\colon\mathbb R\times\mathbb R^n\to\mathbb R$ be smooth on $(0,T)\times\mathbb R^n$. Suppose that for every $0<t<T$ and every $x\in\mathbb R^n$,
$$
\partial_t u(t,x)=\Delta_x u(t,x),\qquad
\Delta_x=\sum_{i=1}^n\partial_{x_i}^2,
$$
and that for every $\varphi\in C_c^\infty(\mathbb R^n)$,
$$
\lim_{t\downarrow 0}\int_{\mathbb R^n}u(t,y)\varphi(y)\,dy=0.
$$
Then for every $x_0\in\mathbb R^n$, the joint limit of $u(t,x)$ as $(t,x)\to(0,x_0)$ through $t>0$ is zero. Consequently, the function equal to $u$ on $(0,T)\times\mathbb R^n$ and zero on $\{0\}\times\mathbb R^n$ is continuous on $[0,T)\times\mathbb R^n$. The Laplacian is the empty sum when $n=0$, and integrals use Euclidean volume.

## Proof

Write $u_s=u(s,\cdot)$ and $\langle u_s,\varphi\rangle=\int u_s(y)\varphi(y)\,dy$. The interior smoothness hypothesis gives smooth spatial slices for $0<s<T$ by restriction to the affine map $y\mapsto(s,y)$.

### Uniform bounds on pairings

Suppose a family of smooth test functions $\varphi_a$ is supported in a common compact set $K$, and that for each $k\ge 0$ the norms of the spatial derivatives $D^k\varphi_a(y)$ are bounded by a constant $C_k$ independent of $a$ and $y$. Then there are $\delta>0$ and $M\ge 0$ such that
$$
|\langle u_s,\varphi_a\rangle|\le M
\qquad (0<s<\delta,\ \text{all }a).
$$
If the bound fails, choose $0<s_j<\min(T,1/(j+1))$ and a test $\psi_j$ from the family with $|\langle u_{s_j},\psi_j\rangle|>j$. For any real sequence $c\in\ell^1$, the function
$$
f_c(y)=\sum_{i\ge 0}c_i\psi_i(y)
$$
is smooth. Indeed, the series of derivatives in each order converges uniformly and absolutely by the bounds $|c_i|C_k$, so the theorem on differentiating a uniformly convergent series of derivatives applies at every order, including uniform convergence of the original series. The function vanishes off $K$ and satisfies $|f_c(y)|\le C_0\|c\|_1$. Thus
$$
L_j(c)=\langle u_{s_j},f_c\rangle
$$
defines a continuous linear functional on $\ell^1$ with $|L_j(c)|\le C_0\|c\|_1\int_K |u_{s_j}(y)|\,dy$. This integral is finite by continuity of the slice and compactness of $K$. For each $c$, the weak initial condition gives $L_j(c)\to 0$, so the sequence of functionals is pointwise bounded. The uniform boundedness principle (Banach–Steinhaus) applies on the Banach space $\ell^1$ and bounds their operator norms by a common constant. Applying $L_j$ to the unit vector in coordinate $j$ contradicts the choice of $\psi_j$.

In particular, these derivative bounds hold for tests $F(a,\cdot)$ from a jointly smooth function when $a$ ranges over a compact parameter set and all the tests vanish off $K$. Each full derivative of $F$ has bounded norm on the product of those compact sets. The spatial derivative is its restriction to vectors of the form $(0,v)$, which does not increase the norm in the product norm. Outside $K$ the slices vanish in a neighborhood, so all their spatial derivatives vanish there.

### Pairings with a moving test

Suppose $F(b,y)$ is jointly smooth for all real $b$ and vanishes for $y$ outside a fixed compact $K$, for every $b$. Then
$$
\lim_{s\downarrow0}\langle u_s,F(s,\cdot)\rangle=0.
$$
To see this, apply the uniform bound to the tests $\partial_bF(b,\cdot)$ with $0\le b\le 1$. They have the common support and derivative bounds just described. For fixed $0<s<\min(T,\delta,1)$, the function $Z(b)=\langle u_s,F(b,\cdot)\rangle$ has derivative $Z'(b)=\langle u_s,\partial_bF(b,\cdot)\rangle$. Here and below, differentiation under the integral for a smooth integrand with fixed compact spatial support follows from local domination. On a closed parameter interval around the point of differentiation, the derivative is continuous and bounded on the product with the compact support. Outside the support it vanishes, and a constant times the support's indicator is integrable. The integrand at the point of differentiation is continuous and compactly supported, and the derivative is measurable. These are the hypotheses of differentiation under the integral with a locally dominated derivative.

The mean value bound on $[0,s]$ now yields $|Z(s)-Z(0)|\le Ms$. The fixed test $F(0,\cdot)$ is smooth and compactly supported, so $Z(0)\to0$ as $s\downarrow0$ by the weak initial condition. This proves the claimed limit.

### A localized backward heat kernel

For a scale $r>0$ define
$$
K_r(z)=r^{-n}\exp\bigl(-\|z\|^2/(4r^2)\bigr).
$$
For $g_s(y)=K_{\sqrt{A-s}}(y-x)$ with $s<A$, one has $\partial_sg_s=-\Delta g_s$. Indeed, $\partial_{z_i}K_r=-z_iK_r/(2r^2)$, so summing the pure second derivatives gives
$$
\Delta K_r=\left(\frac{\|z\|^2}{4r^4}-\frac{n}{2r^2}\right)K_r.
$$
Differentiation in $r$ gives $\partial_r K_r=(\|z\|^2/(2r^3)-n/r)K_r$. Since $d\sqrt{A-s}/ds=-1/(2\sqrt{A-s})$, the backward equation follows. These functions are smooth wherever the scale is positive.

Fix a boundary point $x_0$. Choose a smooth bump $\chi$ equal to one on the closed ball of radius $2$ about $x_0$ and zero at distance at least $3$. Its support lies in the closed ball $K=\overline B(x_0,3)$. For $A>0$ and $0<s<\min(T,A)$, set
$$
P(s)=\langle u_s,\chi g_s\rangle.
$$
The time derivative can be taken under the integral by the compact support argument above. Using the forward heat equation for $u$ and the backward equation for $g_s$, it is
$$
P'(s)=\int (\Delta u_s)\chi g_s-\int u_s\chi\Delta g_s
     =\left\langle u_s,(\Delta\chi)g_s+
                           2\sum_i(\partial_i\chi)(\partial_i g_s)\right\rangle.
$$
The second equality integrates by parts twice in each spatial coordinate against the smooth compactly supported function $\chi g_s$, then expands $\Delta(\chi g_s)$ by the product rule. Each product in the integration by parts is integrable because the test and its derivatives have compact support and all the factors are continuous. The two terms containing $\chi\Delta g_s$ cancel.

For each fixed $A>0$ and $x$, $P(s)\to0$ as $s\downarrow0$. To use the moving-test argument, take a smooth time bump $\beta$ with values in $[0,1]$, equal to one on $[-A/4,A/4]$ and zero for $|s|\ge A/2$. Then $q(s)=A-s\beta(s)$ is smooth and everywhere positive. On $|s|\le A/2$ it is at least $A/2$, and elsewhere it equals $A$. The smooth function $\chi(y)K_{\sqrt{q(s)}}(y-x)$ vanishes off $K$ and agrees with $\chi g_s$ near $s=0$, so the moving-test limit applies.

### A derivative bound uniform down to scale zero

The test appearing in $P'(s)$ has uniform derivative bounds even as its scale shrinks to zero, for centers $x\in\overline B(x_0,1)$. To prove this, choose a nonnegative smooth bump $b$ centered at zero in space, equal to one on the closed ball of radius $1/2$ and zero when $\|z\|\ge1$. With $D(z)=\|z\|^2/4+b(z)>0$, define for each integer $m\ge0$
$$
H_m(r,z)=\left(\frac{r}{D(z)}\right)^m E_m\left(\frac{r^2}{D(z)}\right),
\qquad
E_m(q)=
\begin{cases}
q^{-m}e^{-1/q} & q>0,\\
0 & q\le0.
\end{cases}
$$
Positivity of $D$ follows from the norm term off the origin and from $b(0)=1$. The smoothness theorem for the flat exponential used in Lean gives smoothness of $E_m$. On the positive half-line the formula and all its derivatives are polynomials in $1/q$ times $e^{-1/q}$. Each tends to zero as $q$ decreases to zero, agreeing with the zero formula and its derivatives on the negative half-line. Consequently $H_m$ is jointly smooth and, when $r>0$ and $\|z\|\ge1$, simplifies to $r^{-m}\exp(-\|z\|^2/(4r^2))$.

The jointly smooth test
$$
J(r,x,y)=(\Delta\chi)(y)H_n(r,y-x)
 +2\sum_i (\partial_i\chi)(y)\left(-\frac{(y-x)_i}{2}\right)H_{n+2}(r,y-x)
$$
vanishes off $K$ since the derivatives of $\chi$ do. If $y\in B(x_0,2)$, those derivatives vanish because $\chi$ is locally constant. Otherwise, for $x\in\overline B(x_0,1)$, the triangle inequality gives $\|y-x\|\ge1$. Thus in both regions, for $r>0$,
$$
J(r,x,y)=(\Delta\chi)(y)K_r(y-x)+2\sum_i(\partial_i\chi)(y)\partial_{y_i}K_r(y-x).
$$
The parameter set $[0,1]\times\overline B(x_0,1)$ is compact, as is $K$. Applying the uniform pairing bound to the slices of $J$ on that parameter set gives $\delta>0$ and $M\ge0$ with $|\langle u_s,J(r,x,\cdot)\rangle|\le M$ for $0<s<\delta$ and all the indicated parameters.

### Recovering the point value

Take $0<t<\min(\delta,T,1/2)$ and $x\in B(x_0,1)$. For $0<r<1/2$ choose $A=t+r^2$. Then $t<A<1$ and $0<\sqrt{A-s}\le1$ for $0<s\le t$. At these times the derivative of $P$ is the pairing with $J(\sqrt{A-s},x,\cdot)$, so $|P'(s)|\le M$. The mean value bound on $[s,t]$ gives $|P(t)-P(s)|\le M(t-s)$. Letting $s\downarrow0$ and using the moving-test limit gives
$$
\left|\int u(t,y)\chi(y)K_r(y-x)\,dy\right|\le Mt.
$$
The same $M$ works for every such $r$, $t$ and $x$.

For any continuous compactly supported $f$ the substitution $y=x+rz$ yields
$$
\int f(y)K_r(y-x)\,dy=\int f(x+rz)e^{-\|z\|^2/4}\,dz.
$$
Translation preserves Euclidean volume and dilation by $r$ contributes $r^n$, which cancels the scale factor. The Gaussian is integrable by the Gaussian integrability theorem with positive quadratic coefficient $1/4$ and zero linear term. Its mass $m_n$ is positive since the integrand is strictly positive and the space has positive volume, including in dimension zero. The right integral converges to $m_nf(x)$ by dominated convergence. The rescaled integrands are continuous and dominated by $\|f\|_\infty e^{-\|z\|^2/4}$, and $f(x+rz)\to f(x)$ at every $z$.

Use this with $f=u_t\chi$, continuous with compact support by the slice smoothness and the cutoff. Sending $r\downarrow0$ in the bound and using $\chi(x)=1$ gives $|u(t,x)|\le (M/m_n)t$ throughout the specified neighborhood. The estimate is uniform for $x\in B(x_0,1)$, so it gives the joint limit at $(0,x_0)$ for every $x_0$. With value zero on the initial slice, the function is continuous there and is smooth at positive times in the strip.

## Lean statements

- `OMA.S_mo_476915.laplacian` sums the second derivatives in the standard basis directions. `OMA.S_mo_476915.main` states the joint boundary limit under the smoothness, equation and weak trace hypotheses above. [Lean statement](statement.lean)
- `Heat476915.series_uniform` bounds pairings along sequences using $\ell^1$. `Heat476915.weak_uniform` gives the uniform bound near zero, and `Heat476915.bounded_derivatives` verifies the derivative bounds for a compact parameter family. `Heat476915.weak_moving` gives the zero limit for a smoothly moving test of fixed compact support. [Lean proof](proof.lean)
- `Heat476915.deriv_kernel_time` proves the backward heat equation for the kernel, and `Heat476915.heat_pairing_deriv` computes the derivative of its localized pairing. `Heat476915.smooth_off`, `Heat476915.smooth_comm` and `Heat476915.comm_eq` give the smooth extension and identify it with the differentiated test at positive scale. `Heat476915.kernel_moving_trace` gives the zero limit for the localized pairing at the initial time. [Lean proof](proof.lean)
- `Heat476915.kernel_rescale` and `Heat476915.kernel_limit` recover a continuous function's point value times the Gaussian mass, which `Heat476915.gauss_mass_pos` proves positive. `Heat476915.boundary_of_linear_bound` deduces the joint limit from the local time bound. `OMA.solution` proves the exact type of `OMA.S_mo_476915.main`. [Lean proof](proof.lean)
