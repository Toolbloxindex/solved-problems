# Stable limits as $t\to1^-$ at Gramian exponent $2$ for entrywise $C^1$ stabilizing gain curves on $(0,1)$ with speed at most one and entrywise $C^1$ normalized Gramians in real stabilizable continuous-time plants with $n,m>0$ and $F=A-BK$

## Source and exact scope

Liu Hui's MathOverflow problem asks whether a suitable positive power of a Lyapunov Gramian makes the manifold of stabilizing static feedback gains for $\dot{x}=Ax+Bu$ complete. It also asks whether the curvature is negative almost everywhere. The problem defines the stabilizing set using $A+BK$ and the Gramian using $A-BK$. These matrices can have different stability, so a gain in the stated set need not have the required positive definite Gramian. [MathOverflow problem](https://mathoverflow.net/questions/512372)

Statement from LeftToSolve's open-math-agents repository (commit 58c2f8300d91620caef2883f55992b6e53c947aa). The theorem answers the completeness part with $F=A-BK$ in both the stability condition and the Gramian equation, corresponding to $u=-Kx$. The change of variable $K\mapsto -K$ gives the result for consistent positive feedback as well, since it identifies the closed-loop matrices and the two tangent signs cancel in the metric. The curvature question lies outside the theorem's scope.

For a real continuous-time system with at least one state and one input that admits a stabilizing negative-feedback gain, use the square of the normalized Gramian to measure speed. If a curve of stabilizing gains and its associated Gramian both have continuously differentiable entries on $(0,1)$ and the gain curve moves at speed at most one, the gain entries approach a limit from the left at time one. The limiting gain still stabilizes the system.

In the formal statement, $F$ is Hurwitz when a symmetric positive definite $P$ satisfies $F^\top P+PF=-I_n$. This is the continuous-time Lyapunov characterization of spectral Hurwitz stability. The normalized Gramian is the symmetric positive definite solution of $FY+YF^\top=-I_n$. The metric at a gain is $g_K(U,V)=\operatorname{tr}(UY^\alpha V^\top)$, with $Y^\alpha$ defined by spectral calculus.

**Theorem.** Let $n,m$ be positive integers, $A\in\mathbb R^{n\times n}$ and $B\in\mathbb R^{n\times m}$. Suppose $A-BK_0$ is Hurwitz for some $K_0\in\mathbb R^{m\times n}$. There exists a real $\alpha>0$ for which the following holds, and one such exponent is $\alpha=2$.

Let $K:\mathbb R\to\mathbb R^{m\times n}$ and $Y:\mathbb R\to\mathbb R^{n\times n}$ be entrywise $C^1$ on $(0,1)$. Suppose that for each $t\in(0,1)$, $F(t)=A-BK(t)$ is Hurwitz, $Y(t)$ is symmetric positive definite, and

$$
F(t)Y(t)+Y(t)F(t)^\top=-I_n,
\qquad
\operatorname{tr}\bigl(K'(t)Y(t)^\alpha K'(t)^\top\bigr)\le 1.
$$

Then there is a gain $K_1\in\mathbb R^{m\times n}$ such that $A-BK_1$ is Hurwitz and $\lim_{t\to1^-}K_{ij}(t)=(K_1)_{ij}$ for every $i,j$.

The connection with Riemannian completeness uses the smooth dependence of the Gramian on the gain. For Hurwitz $F$, the linear map $D\mapsto FD+DF^\top$ is invertible. An element $D$ in its kernel would make $e^{sF}De^{sF^\top}$ constant in $s$, and this expression tends to zero as $s\to\infty$, so $D=0$. The inverse depends smoothly on $F$ and gives the unique Gramian, which is positive definite by its integral representation $\int_0^\infty e^{sF}e^{sF^\top}\,ds$. Thus a $C^1$ curve in the open set of stabilizing gains has a $C^1$ Gramian curve. By Hopf–Rinow, an incomplete component would admit a unit-speed geodesic with a finite terminal time and no limit in the manifold. A sufficiently short terminal segment can be affinely reparametrized to $(0,1)$ with speed at most one. Conversely, the speed bound makes such curves Cauchy in Riemannian distance as $t\to1^-$. The Lean theorem states the endpoint property in gain coordinates.

## Proof

Fix $\alpha=2$ and curves satisfying the hypotheses. Write $U=K'$ and use $\|\cdot\|$ for the Frobenius norm. For matrices of the same size, $\operatorname{tr}(XZ^\top)=\sum_{i,j}X_{ij}Z_{ij}$, so $\operatorname{tr}(XX^\top)=\|X\|^2$ and $|\operatorname{tr}(XZ^\top)|\le\|X\|\|Z\|$ by Cauchy–Schwarz. The Frobenius norm is invariant under transpose and satisfies $\|XZ\|\le\|X\|\|Z\|$ for compatible matrices. The latter follows by applying Cauchy–Schwarz to each row-column product and summing the resulting squared bounds. Since $Y$ is symmetric positive definite, the spectral power at exponent two is $Y^2=YY$, so the squared speed is $\operatorname{tr}((UY)(UY)^\top)=\|UY\|^2$. Thus $\|UY\|\le 1$ throughout the interval.

### Convergence of the gain

At a fixed time, multiply $FY+YF^\top=-I_n$ on the left by $U$ and on the right by $U^\top$. By symmetry of $Y$ this gives
$$
UU^\top=-\bigl((UF)(UY)^\top+(UY)(UF)^\top\bigr).
$$
The two summands have equal traces because they are transposes. Taking traces and using the norm inequalities gives
$$
\|U\|^2\le 2\|UF\|\|UY\|\le 2\|U\|\|F\|.
$$
Consequently $\|U\|\le 2\|F\|$, by division when $\|U\|>0$ and directly when $\|U\|=0$.

Set $E=1+\|K\|^2$. The product rule on the entries gives $E'=2\operatorname{tr}(UK^\top)$. Since $\|F\|\le\|A\|+\|B\|\|K\|$, we have
$$
|E'|\le 4\bigl(\|A\|\|K\|+\|B\|\|K\|^2\bigr)
\le 4(\|A\|+\|B\|)E.
$$
Here both $\|K\|$ and $\|K\|^2$ are at most $E$, using $x\le 1+x^2$ for $x\ge0$.

For a positive differentiable function $f$ on $(0,1)$ with $|f'|\le cf$ and $c\ge 0$, the chain rule gives $|(\log f)'|\le c$. The mean-value bound between $1/2$ and any $t\in(0,1)$ then gives $\log f(t)\le\log f(1/2)+c$, since $|t-1/2|\le 1$. Applying this bound to $E$ shows that
$$
\|K(t)\|\le E(t)\le M,\qquad
M=\exp\bigl(\log E(1/2)+4(\|A\|+\|B\|)\bigr).
$$
Thus $\|F(t)\|\le R=\|A\|+\|B\|M$ and $\|U(t)\|\le 2R$. Each entry of $U(t)$ has absolute value at most $2R$, since its square occurs in the sum defining $\|U(t)\|^2$. The mean-value bound on each gain entry now gives $|K_{ij}(t)-K_{ij}(s)|\le 2R|t-s|$ for $s,t\in(0,1)$. For any $\varepsilon>0$, times in $(1-\delta,1)$ with $\delta=\min(1,\varepsilon/(2R+1))$ therefore give entry differences less than $\varepsilon$. Completeness of $\mathbb R$ gives a left limit for each entry. These limits form $K_1$, and continuity of matrix multiplication gives $F(t)\to F_1=A-BK_1$.

### A uniform bound on the dual Lyapunov solutions

At each $t$, choose a positive definite $P=P(t)$ from the Hurwitz hypothesis. For every $n\times n$ matrix $D$, cyclicity of trace gives
$$
\operatorname{tr}\bigl(P(FD+DF^\top)\bigr)
=\operatorname{tr}\bigl((F^\top P+PF)D\bigr)=-\operatorname{tr}D.
$$
Taking $D=Y$ and using the primal equation yields $\operatorname{tr}P=\operatorname{tr}Y$. Also, for any real symmetric positive semidefinite matrix $P$, one has $P=Q^\top Q$ for some $Q$, by the positive square root factorization. Therefore $\|P\|\le\|Q\|^2=\operatorname{tr}P$. In particular, a bound on $\operatorname{tr}Y$ bounds the chosen $P(t)$.

Take $D=Y'(t)$. The primal equation holds on an open interval and both curves are entrywise differentiable there. Differentiating its finite sums and products, using $F'=-BU$, gives
$$
FD+DF^\top=W+W^\top,\qquad W=B(UY),
$$
where $Y^\top=Y$ gives the transposed term. Because $\|UY\|\le 1$, we have $\|W\|\le\|B\|$ and $\|W+W^\top\|\le 2\|B\|$. Pairing the differentiated equation with $P$ in the trace identity and using Cauchy–Schwarz gives
$$
\begin{aligned}
| (\operatorname{tr}Y)' |
&=|\operatorname{tr}(P(W+W^\top))|\\
&\le\|P\|\|W+W^\top\|\\
&\le 2\|B\|\operatorname{tr}Y.
\end{aligned}
$$
The trace of $Y$ is positive because $n>0$ and each diagonal entry is positive by positive definiteness. The logarithm bound applied to $f=\operatorname{tr}Y$ now gives
$$
\|P(t)\|\le\operatorname{tr}Y(t)
\le \exp\bigl(\log\operatorname{tr}Y(1/2)+2\|B\|\bigr)
$$
for all $t\in(0,1)$.

### Stability at the endpoint

Take $t_k=1-1/(k+1)$ for $k\ge 1$. The uniform bound puts $P(t_k)$ in a compact closed ball in finite-dimensional matrix space, so there is a subsequence along which $P(t_k)\to P_1$. Since $F(t)\to F_1$ as $t\to1^-$, we also have $F(t_k)\to F_1$ along this subsequence. Symmetry and nonnegativity of every quadratic form $x^\top P(t_k)x$ pass to the limit by continuity, so $P_1$ is positive semidefinite. Continuity of transpose, matrix multiplication and addition also gives
$$
F_1^\top P_1+P_1F_1=-I_n.
$$
If $x^\top P_1x=0$, the positive square root factorization implies $P_1x=0$, and symmetry gives $x^\top P_1=0$. Evaluating the last equation on $x$ then gives $0=-x^\top x$, so $x=0$. Thus $P_1$ is positive definite and witnesses that $F_1$ is Hurwitz. This proves the required endpoint property at exponent two.

## Lean statements

- `OMA.S_mo_512372.Hurwitz` and `OMA.S_mo_512372.IsGramian` specify the dual and primal Lyapunov conditions. `OMA.S_mo_512372.smoothCurve` and `OMA.S_mo_512372.curveVelocity` specify entrywise $C^1$ regularity and the matrix of entrywise derivatives.
- `OMA.S_mo_512372.squaredSpeed` is the trace expression with the spectral power. `OMA.S_mo_512372.completeGainMetric` is the endpoint property for an entrywise $C^1$ pair of stable gain and normalized Gramian curves on $(0,1)$ with squared speed at most one.
- `MO512372.speed_two` identifies the squared speed at exponent two with $\|UY\|^2$. `MO512372.vel_bound` gives the Frobenius velocity estimate. `MO512372.energy_deriv_bound`, `MO512372.log_deriv_bound` and `MO512372.endpoint_coord` supply the growth and convergence estimates.
- `MO512372.duality` and `MO512372.trace_gramian_eq` give the trace identities. `MO512372.deriv_lyapunov` differentiates the primal equation, and `MO512372.trace_deriv_bound` uses the dual equation to bound the trace derivative. `MO512372.stable_limit` passes the dual equation to a cluster point, using a filter along which the dual solutions and the closed-loop matrices both converge. `MO512372.posDef_of_dual_eq` proves strict positive definiteness at the limit.
- `MO512372.complete_two` proves the endpoint property at exponent two for $n>0$ and arbitrary $m,A,B$. `OMA.S_mo_512372.main` states the existential result for positive state and input dimensions and a stabilizable plant. `OMA.solution` proves that exact statement by supplying exponent two.

[Lean statement](statement.lean) · [Lean proof](proof.lean)
