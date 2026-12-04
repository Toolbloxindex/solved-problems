# Path-space Wasserstein distance on $[0,T]$, $T>0$, with a two-sided error bound on nonempty uniform left-endpoint grids for Borel probability laws on $C(\mathbb R,\mathbb R)$ with finite initial second moments and square-integrable increments bounded in mean square by nonnegative constants times the time lag, and an exact formula for deterministic starts, constant drifts and nonnegative scales of a shared Borel probability law on that space with square-integrable centered evaluations of second moment $t$

## Source and exact scope

The 2012 MathOverflow problem asks for a formula for the time-integrated $L^2$ Wasserstein distance between two scalar diffusion laws using only their drift and diffusion coefficient functions. The catalogue credits user16215 for the problem. The Lean statement comes from the upstream repository at commit `8a5995342b329b7b31eefe4bb7efc9bc9d5a011f`, statement credited to @romechenko. [MathOverflow problem](https://mathoverflow.net/questions/98887)

The asker already describes computing the zero-drift example with diffusion coefficients $1$ and $2$ by minimizing over the correlation of two Brownian motions. A 2013 comment suggests getting an upper bound for Lipschitz coefficients by driving both strong solutions with the same Brownian motion and applying stability estimates. [Source example](https://mathoverflow.net/questions/98887) · [2013 comment](https://mathoverflow.net/questions/98887#comment317736_98887)

Let $P=C(\mathbb R,\mathbb R)$ with the Borel structure of the compact-open topology. For probability laws $\mu,\nu$ on the same space and a nonnegative cost $q$, write $\mathcal T_q(\mu,\nu)$ for the square root of the infimum of $\int q\,d\gamma$ over probability couplings $\gamma$ of $\mu$ and $\nu$ for which $q$ is integrable. The path cost is $q_T(f,g)=\int_0^T(f(t)-g(t))^2\,dt$. For $n\ge 1$, the grid uses the $n$ left endpoints $t_i=iT/n$, for $0\le i<n$. Write $G(f)=(f(t_i))_{i=0}^{n-1}$, use $G_\#\mu$ for the pushforward law of the whole vector, and let $r_{T,n}(a,d)=(T/n)\sum_{i=0}^{n-1}(a_i-d_i)^2$. Couplings have prescribed marginals and carry no filtration constraints.

On a positive time horizon, replacing each continuous path by its samples at the left endpoints of a uniform grid changes the distance by at most a constant times the inverse square root of the number of grid points. This requires a finite initial second moment for each path law and square-integrable increments whose second moments are bounded by the time lag times a nonnegative constant. The grid estimate is a supporting result that takes the joint sample laws as inputs.

The exact formula applies to two laws built from one continuous-path probability law by adding deterministic starts and constant drifts and using nonnegative scales. At each time $t$ in the horizon, the base law must have square-integrable evaluations with mean zero and second moment $t$. The squared distance then integrates the squared difference of the mean paths plus time times the squared difference of the scales. Brownian motion extended by zero to negative times gives a law on $P$ with these moments. This specialization yields a formula in terms of the start values and coefficients for the source problem's constant-coefficient case with deterministic starts and nonnegative diffusion coefficients.

**Theorem.** Both of the following hold.

1. Let $T>0$, let $C,D\ge 0$, and let $\mu,\nu$ be Borel probability laws on $P$. Suppose $f(0)^2$ is integrable under both laws. For every $s,t\in[0,T]$, suppose $(f(s)-f(t))^2$ is integrable under both laws and
   $$
   \int_P (f(s)-f(t))^2\,d\mu(f)\le C|s-t|,
   \qquad
   \int_P (f(s)-f(t))^2\,d\nu(f)\le D|s-t|.
   $$
   Then for every positive integer $n$,
   $$
   \left|\mathcal T_{q_T}(\mu,\nu)-
   \mathcal T_{r_{T,n}}(G_\#\mu,G_\#\nu)\right|
   \le (\sqrt C+\sqrt D)\frac{T}{\sqrt{2n}}.
   $$

2. Let $T>0$ and let $W$ be a Borel probability law on $P$. Suppose that for each $t\in[0,T]$, $f(t)^2$ is integrable under $W$ and
   $$
   \int_P f(t)\,dW(f)=0,\qquad \int_P f(t)^2\,dW(f)=t.
   $$
   For real $x,b,\sigma$, let $A_{x,b,\sigma}:P\to P$ send $f$ to the path $t\mapsto x+bt+\sigma f(t)$. Then for all $x,y,b,c,\sigma,\tau\in\mathbb R$ with $\sigma,\tau\ge 0$,
   $$
   \mathcal T_{q_T}\big((A_{x,b,\sigma})_\# W,(A_{y,c,\tau})_\# W\big)
   =
   \sqrt{\int_0^T\big(((x-y)+(b-c)t)^2+(\sigma-\tau)^2t\big)\,dt}.
   $$

## Proof

### Step approximation on the uniform grid

Write $\lambda_T$ for Lebesgue measure restricted to $(0,T]$. For any probability measure $\rho$ and real function $F$ of time and a sample, write $\|F\|_{2,\lambda_T\otimes\rho}$ for the square root of its squared integral on that product. We also use the ordinary $L^2(\rho)$ norm for functions of the sample alone. Joint evaluation $(t,f)\mapsto f(t)$ is continuous in the compact-open topology, so evaluation and every finite evaluation vector are measurable. A jointly measurable function with uniformly bounded second moments on the time slices belongs to $L^2(\lambda_T\otimes\rho)$ by the product integration theorem, since $\lambda_T$ is finite. For any such square-integrable function, Fubini gives an integrable time integral of its square and permits integration in either order.

Under the hypotheses on $\mu$, $f(t)=f(0)+(f(t)-f(0))$ is square-integrable at every $t\in[0,T]$. Moreover, the inequality $(u+v)^2\le 2(u^2+v^2)$ gives
$$
\int_P f(t)^2\,d\mu(f)
\le 2\left(\int_P f(0)^2\,d\mu(f)+CT\right).
$$
Thus the evaluation function belongs to $L^2(\lambda_T\otimes\mu)$, and the same argument applies to $\nu$ with $D$.

Set $h=T/n$ and $t_n=T$. The cells $I_i=(t_i,t_{i+1}]$, $0\le i<n$, are disjoint and cover $(0,T]$, since the nodes increase from $0$ to $T$. For a vector $a$ let $S(t,a)=a_i$ on $I_i$, with value $0$ outside the cells. This is a finite sum of measurable cell indicators times coordinate functions. The second moment on each time slice of $S(t,G(f))$ is bounded by the sum of the $n$ node second moments, which is finite under each law. So the step approximations and their differences from the original evaluations are square-integrable on the corresponding time products. For $t\in I_i$, both $t$ and $t_i$ lie in $[0,T]$, so under $\mu$ the mean-square difference from the step approximation is at most $C(t-t_i)$. Fubini, integration over the cells and the antiderivative $C(t-t_i)^2/2$ give
$$
\|f(t)-S(t,G(f))\|_{2,\lambda_T\otimes\mu}^2
\le \sum_{i=0}^{n-1}\int_{t_i}^{t_{i+1}} C(t-t_i)\,dt
=\frac{Cnh^2}{2}.
$$
Under $\nu$ the bound is $Dnh^2/2$. Also, for each pair of vectors $a,d$, the time integral of $(S(t,a)-S(t,d))^2$ is $h\sum_{i=0}^{n-1}(a_i-d_i)^2$ because the integrand is constant on each cell of length $h$.

### Coupling comparison and passage to the infima

Let $\gamma$ be a path coupling of $\mu,\nu$ and let $\eta=(G,G)_\#\gamma$, where the map acts on the two paths separately. The marginal identities make $\eta$ a coupling of $G_\#\mu,G_\#\nu$. They also put all four evaluations $f(t),g(t),S(t,G(f)),S(t,G(g))$ in $L^2(\lambda_T\otimes\gamma)$. Fubini makes $q_T$ integrable under $\gamma$ and identifies the square root of its integral with the norm of $f(t)-g(t)$. The grid coordinates are square-integrable under the grid marginals by change of variables under $G$. Thus the step difference $(t,a,d)\mapsto S(t,a)-S(t,d)$ is square-integrable under $\lambda_T\otimes\eta$. Its squared norm is the integral of $r_{T,n}$, by the step cost identity and Fubini. Pulling that step difference back along $(G,G)$ in the sample variables gives $S(t,G(f))-S(t,G(g))$ with the same norm under $\lambda_T\otimes\gamma$. Applying the $L^2$ triangle inequality in both directions and then bounding the norm of the difference gives
$$
\left|\sqrt{\int q_T\,d\gamma}-\sqrt{\int r_{T,n}\,d\eta}\right|
\le
\|f(t)-S(t,G(f))\|_{2,\lambda_T\otimes\mu}
+
\|g(t)-S(t,G(g))\|_{2,\lambda_T\otimes\nu}
\le (\sqrt C+\sqrt D)\sqrt{nh^2/2}.
$$

For the reverse comparison of the infima, every grid coupling $\eta$ admits a path coupling lifting it. The conditional distribution theorem used here gives probability kernels $K_\mu(a,df)$ and $K_\nu(d,dg)$ for a path conditioned on its grid vector under $\mu$ and $\nu$, respectively. The path space is nonempty and Polish in the compact-open topology. Completeness follows from local uniform convergence on compact intervals, and separability from approximation on those intervals by piecewise linear functions with rational data. Thus its Borel space meets the standard Borel hypothesis of the theorem. The grid space is finite-dimensional Euclidean space with a measurable diagonal, and $G$ is measurable. Disintegration says that sampling $a$ from $G_\#\mu$ and then $f$ from $K_\mu(a,\cdot)$ gives the joint law of $(G(f),f)$ under $\mu$, with the analogous identity for $\nu$.

Sample $(a,d)$ from $\eta$ and then $(f,g)$ from $K_\mu(a,\cdot)\otimes K_\nu(d,\cdot)$. Integrating out the second kernel and using the first marginal of $\eta$ gives the joint law of $(a,f)$ just described. Integrating out the first kernel and using the second marginal gives the corresponding joint law of $(d,g)$. These identities give the path marginals $\mu,\nu$ and imply $G(f)=a$ and $G(g)=d$ almost surely, since the original joint laws are concentrated on these measurable graphs. The resulting law of $(f,g)$ is therefore the desired lift.

The path product coupling gives an admissible path cost, and its pushforward gives an admissible grid cost. Both sets of costs are bounded below by zero. Write $E=(\sqrt C+\sqrt D)\sqrt{nh^2/2}$. For each path coupling with cost $a$, its pushforward shows that the grid transport value is at most $\sqrt a+E$. To pass to the infimum, let $L$ be the grid transport value minus $E$. If $L\le 0$, it is already bounded above by the path transport value. If $L>0$, then $L^2\le a$ for every admissible path cost $a$, so $L^2$ is at most their infimum. Taking the square root bounds $L$ by the path transport value in this case as well. For each grid coupling, its lift gives the reverse inequality by the same argument with the roles of the two cost sets exchanged. Since $h=T/n$, the error is $(\sqrt C+\sqrt D)T/\sqrt{2n}$.

### The affine laws

Write $A=A_{x,b,\sigma}$, $B=A_{y,c,\tau}$ and $m(t)=(x-y)+(b-c)t$. The maps $A,B$ are continuous in the compact-open topology, so their pushforwards are probability laws. Under $\lambda_T\otimes W$, the evaluation of the base path is square-integrable because its second moment at time $t$ equals $t\le T$. The deterministic affine terms are bounded on the time interval. Thus the evaluations of the transformed paths are square-integrable on their respective time products by change of variables. For any coupling $\gamma$ of $A_\#W,B_\#W$, the marginal identities give the same integrability on $\lambda_T\otimes\gamma$. The difference of the evaluations belongs to $L^2$ there, so Fubini identifies the expected path cost with the integral of the expected squared differences at each time.

At a fixed $t\in[0,T]$, center the two evaluations in a coupling by writing $U=f(t)-(x+bt)$ and $V=g(t)-(y+ct)$. The marginals and the moments of $W$ give
$$
\mathbb E_\gamma U=\mathbb E_\gamma V=0,\qquad
\mathbb E_\gamma U^2=\sigma^2t,\qquad
\mathbb E_\gamma V^2=\tau^2t.
$$
Since $U,V$ are square-integrable under a probability measure, they are integrable. Expanding the square therefore gives $\mathbb E_\gamma(f(t)-g(t))^2=m(t)^2+\|U-V\|_{2,\gamma}^2$. The reverse $L^2$ triangle inequality bounds the norm below by $|\|U\|_{2,\gamma}-\|V\|_{2,\gamma}|$. The nonnegative scales give $\|U\|_{2,\gamma}=\sigma\sqrt t$ and $\|V\|_{2,\gamma}=\tau\sqrt t$. Consequently every coupling has expected squared difference at least $m(t)^2+(\sigma-\tau)^2t$ at this time. The lower bound is continuous in $t$, so it is integrable, and Fubini gives the corresponding lower bound on the expected path cost.

For attainment, take the law of $(A(F),B(F))$ with one base path $F$ of law $W$. The two projections give the required marginals. Their difference at each time is $m(t)+(\sigma-\tau)F(t)$. The same square expansion and the specified moments give exactly $m(t)^2+(\sigma-\tau)^2t$ in expectation. By Fubini the coupling attains the integrated lower bound, which therefore equals the infimum of the admissible costs. Taking its square root proves the formula.

## Lean statements

- In the namespace `OMA.S_mo_98887`, `Path`, `transport` and `pathCost` define the continuous-path space, the transport value and the integrated squared difference. `gridLaw` and `gridCost` give the joint grid law and its cost, `IncrementBound` gives the moment hypotheses, and `constantLaw` is the affine pushforward. `OMA.S_mo_98887.main` states the two claims as a conjunction. [Lean statement](statement.lean)
- In the namespace `OMA.Mo98887`, the private lemmas `grid_error`, `lift_coupling` and `compare_costs` prove the step approximation bound, the lift by conditional distributions and the cost comparison. The private lemmas `grid_result` and `affine_result` prove the two parts, which `OMA.solution` assembles into the type of `OMA.S_mo_98887.main`. [Lean proof](proof.lean)
