# Predictable quadratic variation of a discretised continuous martingale converges in probability

## Source and exact scope

The MathOverflow problem asks whether the predictable quadratic variation of a continuous square-integrable martingale sampled on the uniform grid converges to the martingale's predictable quadratic variation. In the statement formalized by @max-otc, the comparison is at time $1$. As the grid gets finer, the probability that the two terminal values differ by more than any fixed positive amount tends to zero. This holds for every continuous nondecreasing process that satisfies the hypotheses below for representing the original martingale’s predictable quadratic variation. [MathOverflow problem 203107](https://mathoverflow.net/questions/203107)

Time ranges over $[0,1]$. For $N,k\in\mathbb N$, the grid point $t_{N,k}$ is the projection of $k/N$ onto $[0,1]$. For $N\ge 1$ and $0\le k\le N$, this is exactly $k/N$. Lean sets division by zero to zero, and the sum for $N=0$ is empty. With $\mathbb E_\mu$ denoting expectation under the probability measure $\mu$, the terminal predictable quadratic variation of the sampled martingale is
$$
V_N=\sum_{k=0}^{N-1}
\mathbb E_\mu\!\left[
  (M_{t_{N,k+1}}-M_{t_{N,k}})^2\mid\mathcal F_{t_{N,k}}
\right].
$$
Conditional-expectation identities are understood up to $\mu$-almost sure equality. The continuity, monotonicity and initial-value assumptions in the theorem are pathwise for every sample point.

**Theorem.** For every probability space $(\Omega,\mathcal M,\mu)$, every filtration $(\mathcal F_t)_{t\in[0,1]}$ on it, and every real-valued martingale $M$ with respect to that filtration and measure, suppose that $t\mapsto M_t(\omega)$ is continuous for every $\omega\in\Omega$ and $M_1\in L^2(\mu)$. For every real-valued adapted process $A$ such that $t\mapsto A_t(\omega)$ is continuous and nondecreasing and $A_0(\omega)=0$ for every $\omega\in\Omega$, if $(M_t^2-A_t)_{t\in[0,1]}$ is a martingale for the same filtration and measure, then $V_N\to A_1$ in probability as $N\to\infty$.

## Proof

### Identifying the conditional squared increments

Write $H_t=M_t^2-A_t$. For each $t\le 1$, the martingale identity gives $M_t=\mathbb E_\mu[M_1\mid\mathcal F_t]$ almost surely. Conditional expectation preserves $L^2$, so every $M_t$ is square-integrable. Since $H$ is a martingale, $H_t$ is integrable, and hence so is $A_t=M_t^2-H_t$. Also $A_t\ge 0$ pointwise by monotonicity and $A_0=0$.

For $s\le t$, let $d=M_t-M_s$. Expanding the square gives
$$
d^2-(A_t-A_s)=(H_t-H_s)-2M_s d.
$$
The square $d^2$ is integrable, and $2M_s d$ is integrable as a product of two $L^2$ variables. The martingale identities for $M$ and $H$ give $\mathbb E_\mu[d\mid\mathcal F_s]=0$ and $\mathbb E_\mu[H_t-H_s\mid\mathcal F_s]=0$. Since $2M_s$ is $\mathcal F_s$-measurable, the conditional-expectation pull-out rule gives $\mathbb E_\mu[2M_s d\mid\mathcal F_s]=2M_s\mathbb E_\mu[d\mid\mathcal F_s]=0$. Thus
$$
\mathbb E_\mu[(M_t-M_s)^2\mid\mathcal F_s]
=\mathbb E_\mu[A_t-A_s\mid\mathcal F_s]
\quad\text{almost surely}.
$$

### Controlling the error for a bounded increasing process

Fix $N$ and abbreviate $t_k=t_{N,k}$. For a process $X$ with integrable time sections, put
$$
d_k=X_{t_{k+1}}-X_{t_k},\qquad
c_k=\mathbb E_\mu[d_k\mid\mathcal F_{t_k}],\qquad
e_{N,n}(X)=\sum_{k=0}^{n-1}(c_k-d_k).
$$
Each error is integrable by integrability of the increments and their conditional expectations. If $X$ is adapted and its time sections are in $L^2$, then so are $d_k$, $c_k$ and $e_{N,n}(X)$, by stability of $L^2$ under conditional expectation and finite sums. Moreover, $e_{N,n}(X)$ is $\mathcal F_{t_n}$-measurable. Indeed, each summand with $k<n$ is measurable at time $t_{k+1}$, and the projection defining the grid is nondecreasing in $k$.

At step $n$, abbreviate $e=e_{N,n}(X)$, $d=d_n$, $c=c_n$, and put $q=2(e+c)$. Then $q$ is $\mathcal F_{t_n}$-measurable and in $L^2$. Both $qd$ and $qc$ are integrable. The pull-out rule and preservation of the integral under conditional expectation give $\mathbb E_\mu[qd]=\mathbb E_\mu[qc]$. Since
$$
(e+c-d)^2=e^2+d^2-c^2+qc-qd,
$$
taking expectations gives
$$
\mathbb E_\mu[e_{N,n+1}(X)^2]
=\mathbb E_\mu[e^2]+\mathbb E_\mu[d^2]-\mathbb E_\mu[c^2]
\le \mathbb E_\mu[e^2]+\mathbb E_\mu[d^2].
$$
Starting at the empty sum, induction yields
$$
\mathbb E_\mu[e_{N,n}(X)^2]\le
\sum_{k=0}^{n-1}\mathbb E_\mu[d_k^2].
$$

Now assume also that $X$ has continuous nondecreasing paths and $0\le X_t(\omega)\le K$ for a fixed $K\ge 0$ and all $t,\omega$. Boundedness on a probability space gives square-integrable time sections. The increments are nonnegative, and their sum telescopes to $X_{t_N}-X_{t_0}\le K$. If the increments on a path are at most $b\ge 0$, their squares sum to at most $bK$. In particular the sum of squares is bounded by $K^2$. For a fixed path and any $\varepsilon>0$, uniform continuity on the compact interval $[0,1]$ gives a $\delta>0$ such that time points at distance less than $\delta$ have values differing by less than $\varepsilon/(K+1)$. For $N\ge 1$ every adjacent grid distance is $1/N$, so for all sufficiently large $N$ the sum of squares on that path is at most $\varepsilon K/(K+1)<\varepsilon$.

The measurable sums of squares therefore converge pointwise to zero and are dominated by the integrable constant $K^2$. Dominated convergence and linearity of the integral give $\sum_{k<N}\mathbb E_\mu[d_k^2]\to 0$. The variance bound gives $\mathbb E_\mu[e_{N,N}(X)^2]\to 0$. To obtain the absolute-error bound, take $\eta=\varepsilon/2$ for $\varepsilon>0$. The inequality $\eta|x|\le\eta^2+x^2$ follows from $(|x|-\eta)^2\ge 0$. Integrating it, and using that $\mu$ has total mass one, gives
$$
\eta\,\mathbb E_\mu[|e_{N,N}(X)|]
\le \eta^2+\mathbb E_\mu[e_{N,N}(X)^2]
<2\eta^2
$$
for all sufficiently large $N$. Thus $\mathbb E_\mu[|e_{N,N}(X)|]\to 0$.

### Removing the bound and applying the estimate to $A$

For any nonnegative process $X$ with nondecreasing paths and integrable time sections, $d_k\ge 0$ and $c_k\ge 0$ almost surely by positivity of conditional expectation. The triangle inequality and preservation of the integral give
$$
\mathbb E_\mu[|e_{N,N}(X)|]
\le \sum_{k<N}\mathbb E_\mu[c_k+d_k]
=2\,\mathbb E_\mu[X_{t_N}-X_{t_0}]
\le 2\,\mathbb E_\mu[X_1].
$$
The last inequality uses $t_N\le 1$ and $X_{t_0}\ge 0$.

Suppose further that $X$ is adapted and pathwise continuous. For each integer $K\ge 0$ set $B_t=\min(X_t,K)$ and $C_t=X_t-B_t=\max(X_t-K,0)$. The process $B$ is adapted with continuous nondecreasing paths and values in $[0,K]$. Its time sections are integrable, so those of $C$ are integrable as well, and $C$ is nonnegative and nondecreasing on each path. The variables $C_1$ converge pointwise to zero as $K\to\infty$ and are bounded by $X_1$, so $\mathbb E_\mu[C_1]\to 0$ by dominated convergence. Linearity of conditional expectation on the integrable increments gives $e_{N,N}(X)=e_{N,N}(B)+e_{N,N}(C)$ almost surely. For $\varepsilon>0$ choose $K$ so that $\mathbb E_\mu[C_1]<\varepsilon/4$. For this fixed $K$, the bounded estimate gives $\mathbb E_\mu[|e_{N,N}(B)|]<\varepsilon/2$ for all sufficiently large $N$. The uniform bound for $C$ gives $\mathbb E_\mu[|e_{N,N}(C)|]\le 2\mathbb E_\mu[C_1]<\varepsilon/2$ for every $N$. Consequently $\mathbb E_\mu[|e_{N,N}(X)|]\to 0$.

Apply this conclusion with $X=A$, using its adaptation and path assumptions and the integrability established above. For $N\ge 1$, the conditional squared-increment identity on each grid interval identifies $V_N$ with the sum of the $c_k$ for $A$, almost surely. The corresponding increments telescope to $A_1-A_0=A_1$, since $t_0=0$ and $t_N=1$. Thus $V_N-A_1=e_{N,N}(A)$ almost surely, and its $L^1$ norm tends to zero. Each $V_N$ is integrable as a finite sum of conditional expectations of integrable squared increments, and $A_1$ is integrable as shown above. The $L^1$ convergence gives convergence in probability by the bound
$$
\mu\{|V_N-A_1|>\varepsilon\}\le
\frac{\mathbb E_\mu[|V_N-A_1|]}{\varepsilon}
\qquad(\varepsilon>0).
$$

## Lean statements

- `OMA.S_mo_203107.pt` defines the projected grid, and `OMA.S_mo_203107.predVarDisc` defines its terminal predictable quadratic variation. `OMA.S_mo_203107.main` states the convergence in measure under the hypotheses above, which on the given probability space is convergence in probability. [Lean statement](statement.lean)
- `mo203107_martingale_diff_zero` gives the zero conditional mean of a martingale increment, and `mo203107_cond_sq` identifies the conditional squared martingale increment with the conditional increment of $A$.
- `mo203107_inc` and `mo203107_error` define the grid increments and partial errors. `mo203107_variance` bounds the second moment of the partial error by the sum of the second moments of the increments. `mo203107_squares_tendsto` proves that, on a finite measure space, this sum over the full grid tends to zero for adapted processes with continuous nondecreasing paths and values in $[0,K]$ for a fixed $K\ge 0$. With the same process hypotheses on a probability space, `mo203107_bounded_tendsto` shows that the expected absolute error tends to zero.
- `mo203107_tail_bound` bounds the absolute error in expectation by twice the expected terminal value of a nonnegative nondecreasing process with integrable time sections. `mo203107_error_add` establishes additivity of the error, and `mo203107_error_tendsto` uses truncation to give convergence of the absolute error in expectation for the general integrable adapted case with continuous nondecreasing nonnegative paths.
- `OMA.solution` proves the type of `OMA.S_mo_203107.main` by identifying the terminal difference with the error for $A$ and applying the implication from $L^1$ convergence to convergence in measure. [Lean proof](proof.lean)
