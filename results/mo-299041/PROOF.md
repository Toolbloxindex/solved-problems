# Counterexamples to $W^{1,1}_0$ solvability for $L^1$ divergence data on every bounded smooth domain in dimension at least two

## Source and exact scope

Piotr Hajlasz’s MathOverflow problem asks about the regularity of solutions to $-\Delta u=\operatorname{div}F$ on bounded smooth domains. It asks in particular whether every integrable vector field $F$ admits a solution in $W^{1,1}_0(\Omega)$, and poses the corresponding regularity and solvability questions for $L^p$ data with $1<p<\infty$. [MathOverflow problem](https://mathoverflow.net/questions/299041)

Statement credited to @max-otc in the upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`.

A domain is a nonempty connected open set. Smooth boundary means that near each boundary point the domain is the strict sublevel set $g<0$ of a smooth real function whose derivative at that point is nonzero. All integrals use Lebesgue measure. Test functions are smooth real functions on $\mathbb R^n$ whose topological supports are compact subsets of $\Omega$. The formal convention for $W^{1,1}_0(\Omega)$ represents a member by an integrable scalar function $u$ and an integrable vector field $Du$ on $\Omega$, with test functions converging to $u$ in $L^1(\Omega)$ and their gradients converging to $Du$ in $L^1(\Omega)$.

On every such domain in dimension two or higher, some integrable vector field has a divergence that cannot be the distributional negative Laplacian of a function in $W^{1,1}_0(\Omega)$. This settles the endpoint existence question in those dimensions.

**Theorem.** For every natural number $n\ge 2$ and every nonempty connected bounded open set $\Omega\subset\mathbb R^n$ with smooth boundary, there exists $F\in L^1(\Omega;\mathbb R^n)$ for which no pair $(u,Du)$ with the integrability and approximation properties above satisfies
$$
\int_\Omega Du\cdot\nabla\psi\,dx
   =-\int_\Omega F\cdot\nabla\psi\,dx
\qquad\text{for every }\psi\in C_c^\infty(\Omega).
$$

## Proof

Fix $n$ and $\Omega$ as in the theorem. Choose $c\in\Omega$ by nonemptiness and $r>0$ with $B(c,r)\subset\Omega$ by openness. These are the only properties of the domain used in the argument. Write $a$ and $b$ for the first two coordinate unit vectors, available since $n\ge 2$, and write $\partial_v h(x)=dh(x)[v]$ for directional derivatives.

### A pairing that vanishes on zero-boundary gradients

For a smooth compactly supported function $\theta$, define the linear functional $S_\theta(x)$ on vectors $v$ by
$$
S_\theta(x)[v]
 =\partial_b\theta(x)(a\cdot v)-\partial_a\theta(x)(b\cdot v).
$$
A smooth function and its derivatives vanish outside its support, since each point outside that support has a neighborhood on which the function is zero. Thus $S_\theta$ is continuous and compactly supported, and its operator norm has a global bound.

If $\phi\in C_c^\infty(\Omega)$, the integral of $S_\theta[\nabla\phi]$ over $\Omega$ equals the integral over $\mathbb R^n$ because $\nabla\phi$ vanishes off $\Omega$. Integration by parts in directions $b$ and $a$, respectively, gives
$$
\begin{aligned}
\int_{\mathbb R^n}\partial_b\theta\,\partial_a\phi\,dx
 &= -\int_{\mathbb R^n}\theta\,\partial_b\partial_a\phi\,dx,\\
\int_{\mathbb R^n}\partial_a\theta\,\partial_b\phi\,dx
 &= -\int_{\mathbb R^n}\theta\,\partial_a\partial_b\phi\,dx.
\end{aligned}
$$
The products in the integration-by-parts formula are continuous and compactly supported, hence integrable. The two right sides agree by symmetry of the second derivative of the smooth function $\phi$. It follows that $\int_\Omega S_\theta[\nabla\phi]\,dx=0$.

For any continuous field $H$ of linear functionals with $\|H(x)\|\le C$ and any $v\in L^1(\Omega;\mathbb R^n)$, the pairing $H(x)[v(x)]$ is measurable up to a null set because $v$ has a measurable representative and evaluation is continuous. The pointwise estimate $|H(x)[v(x)]|\le C\|v(x)\|$ proves integrability and gives
$$
\left|\int_\Omega H(x)[v(x)]\,dx\right|\le C\|v\|_{L^1(\Omega)}.
$$
Apply this estimate with $H=S_\theta$ to the difference between $Du$ and each approximating gradient from the definition of $W^{1,1}_0(\Omega)$. The $L^1$ error tends to zero, so
$$
\int_\Omega S_\theta(x)[Du(x)]\,dx=0.
$$

### Test functions with a uniform derivative estimate after subtraction

Set $r_{\mathrm{in}}=r/4$ and $r_{\mathrm{out}}=r/2$. Use a smooth Euclidean bump function $\kappa$ with values in $[0,1]$, equal to $1$ on the closed ball of radius $r_{\mathrm{in}}$ about $c$ and supported in the closed ball of radius $r_{\mathrm{out}}$ about $c$. The radii satisfy $0<r_{\mathrm{in}}<r_{\mathrm{out}}<r$, so the smooth bump function theorem applies and the support is compact in $\Omega$.

For each $k\in\mathbb N$, put
$$
\ell_k(x)=-\log(e^{-k}+\|x-c\|^2),\qquad f_k(x)=\kappa(x)\ell_k(x).
$$
The logarithm has positive argument everywhere, so these functions are smooth. The function $f_k$ is supported in the support of $\kappa$ and $f_k(c)=k$. With $s=\|x-c\|$, differentiation gives
$$
d\ell_k(x)[v]=\frac{-2(x-c)\cdot v}{e^{-k}+s^2},
\qquad s\|d\ell_k(x)\|=\frac{2s^2}{e^{-k}+s^2}\le 2.
$$
The continuous, compactly supported derivative $d\kappa$ has a global norm bound $D\ge 0$. Wherever $d\kappa(x)\ne 0$, the distance $s$ lies between $r_{\mathrm{in}}$ and $r_{\mathrm{out}}$. There the logarithm’s argument is between $r_{\mathrm{in}}^2$ and $1+r_{\mathrm{out}}^2$, since $0<e^{-k}\le 1$. Consequently $|\ell_k(x)|\le L$ there, where
$$
L=|\log(r_{\mathrm{in}}^2)|+|\log(1+r_{\mathrm{out}}^2)|.
$$
The product rule, together with $0\le\kappa\le 1$, now gives
$$
\|x-c\|\,\|df_k(x)\|\le M,qquad M=2+r_{\mathrm{out}}LD,
$$
uniformly in $x$ and $k$. The term containing $d\kappa$ is zero wherever that derivative vanishes.

Write $A(v)=a\cdot v$ and $B(v)=b\cdot v$. Define
$$
\psi_k(x)=A(x-c)f_k(x),\qquad \theta_k(x)=B(x-c)f_k(x).
$$
Multiplication by the linear coordinate factors preserves smoothness and keeps the supports inside that of $\kappa$, so both are test functions. Let $H_k=d\psi_k$. For $y=x-c$ and $P=df_k(x)$ the product rule gives $H_k(x)=f_k(x)A+A(y)P$ and $d\theta_k(x)=f_k(x)B+B(y)P$. Since $B(b)=1$ and $B(a)=0$, substitution gives
$$
G_k(x):=H_k(x)-S_{\theta_k}(x)
 = A(y)P-B(y)P[b]A+B(y)P[a]B.
$$
The coordinate functionals have norm one and $a,b$ are unit vectors. Each of the three terms therefore has norm at most $\|y\|\|P\|\le M$. In particular, $\|G_k(x)\|\le 3M$. At the center the product rule gives
$$
H_k(c)[a]=f_k(c)A(a)=k.
$$

### Uniform boundedness forces a contradiction

For each $k$ define the functional on $L^1(\Omega;\mathbb R^n)$ by
$$
T_k(v)=\int_\Omega H_k(x)[v(x)]\,dx.
$$
This is well-defined on almost-everywhere equivalence classes and is linear by linearity of the integral and of each $H_k(x)$. The continuous field $H_k$ has compact support and hence has a finite global norm bound, so the pairing estimate makes each $T_k$ continuous.

Suppose that every integrable $F$ admits a solution pair. Given $v\in L^1(\Omega;\mathbb R^n)$, choose such a pair $(u,Du)$ for a representative of $v$. Since $H_k(x)[w]=\nabla\psi_k(x)\cdot w$, the equation tested against $\psi_k$ gives $T_k(v)=-\int_\Omega H_k(x)[Du(x)]\,dx$. The vanishing pairing with $S_{\theta_k}$ and the bound on $G_k$ give
$$
|T_k(v)|
 =\left|\int_\Omega G_k(x)[Du(x)]\,dx\right|
 \le 3M\|Du\|_{L^1(\Omega)}.
$$
This bound is finite for each fixed $v$ and holds for all $k$. The uniform boundedness principle (Banach–Steinhaus) applies because $L^1$ of the restricted Lebesgue measure with values in the complete Euclidean space $\mathbb R^n$ is a Banach space, the $T_k$ are continuous linear functionals, and their values are bounded for each input. It gives a finite $K$ with $\|T_k\|\le K$ for all $k$.

Choose $k\in\mathbb N$ with $k>K$. At $c$, the continuous scalar function $H_k(x)[a]$ has value $k$. With $m=(k+K)/2$, continuity and openness give a ball $U$ about $c$ inside $\Omega$ on which $H_k(x)[a]>m$. The ball has positive finite volume. The field $v=a\mathbf 1_U$ is integrable and has $\|v\|_{L^1(\Omega)}=|U|$ because $\|a\|=1$. Integrating the lower bound on $U$ and applying the operator norm bound gives
$$
m|U|\le T_k(v)\le |T_k(v)|\le K|U|.
$$
This contradicts $m>K$ and $|U|>0$. Hence some integrable forcing has no solution pair.

## Lean statements

- `OMA.S_mo_299041.HasSmoothBoundary` expresses the local smooth defining-function condition. `OMA.S_mo_299041.IsTestFunction` requires global smoothness and compact support contained in the domain.
- `OMA.S_mo_299041.MemW110` requires integrability of the function and gradient field and their joint approximation by test functions and their gradients. `OMA.S_mo_299041.SolvesEquation` gives the distributional identity for every test function.
- `mo_pair_integrable` and `mo_pair_bound` establish the integrability and norm estimate for a bounded continuous pairing. `mo_skew` defines $S_\theta$. `mo_ibp` and `mo_second` supply integration by parts and symmetry of mixed derivatives for `mo_skew_integrals`. The latter proves the integral identity used by `mo_skew_grad`, and `mo_limit_pair_zero` transfers the vanishing to the $L^1$ limit in `mo_skew_w110`.
- `mo_log_arg` and `mo_log_profile` define the logarithmic argument and profile. `mo_log_deriv_bound` bounds the radius times the derivative of the logarithm, and `mo_profile` constructs the cutoff family with prescribed center values and a uniform bound. `mo_coord_test` defines the coordinate tests, `mo_coord_deriv` computes their derivative, and `mo_test_difference` gives the bound after subtracting the skew field.
- `mo_l1_pair` makes integration against the field a continuous linear functional on $L^1$. `mo_pointwise_from_opNorm` uses the indicator of a ball to bound evaluation at an interior point in a unit direction by any upper bound on the operator norm.
- `OMA.S_mo_299041.main` states the existence of an integrable forcing with no solution pair on each domain in the theorem. `OMA.solution` proves that statement, using `banach_steinhaus` to obtain the uniform operator norm bound under the assumption of solvability for every forcing.

[Lean statement](statement.lean) · [Lean proof](proof.lean)
