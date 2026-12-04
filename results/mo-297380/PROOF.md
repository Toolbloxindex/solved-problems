# Positive probability of positivity agreement at every time for two AR(1) paths with positive starts, a common coefficient in $(0,1)$, and shared adapted stationary ergodic innovations with almost surely positive conditional chances of nonnegativity and a uniform conditional interval bound

## Source and exact scope

Marc’s 2018 MathOverflow problem asks for assumptions on shared stationary ergodic innovations that guarantee a positive probability that two AR(1) paths agree at every time on whether they are positive. Marc sketches an argument for i.i.d. innovations and asks how to handle the conditional laws in the stationary ergodic setting. [MathOverflow problem 297380](https://mathoverflow.net/questions/297380)

The theorem answers the problem by giving two sufficient conditions on the conditional laws. On every positive-probability event known from the past, there is a positive chance that the next innovation is nonnegative. For intervals whose endpoints are determined by the past, a single constant times a uniform width bound controls the probability of hitting the interval relative to any past event. With these conditions and adapted stationary ergodic innovations, any two positive starts and any common coefficient strictly between zero and one give a positive chance that, at each time starting at zero, the paths are either both positive or both nonpositive.

The Lean statement comes from the upstream repository at commit `dd3cf696f673c65efade2c38da5d4525817537ea` (statement credited to @marcusbuffett).

**Theorem.** Let $(\Omega,\mathcal M,\mu)$ be a probability space, let $(\mathcal F_n)_{n\ge 0}$ be a filtration of sub-$\sigma$-algebras of $\mathcal M$, and let $\varepsilon_n\colon\Omega\to\mathbb R$ be $\mathcal F_n$-measurable for each $n\ge 0$. Assume the law of $(\varepsilon_n)_{n\ge 0}$ on $\mathbb R^{\mathbb N}$ is invariant and ergodic under the left shift $(z_n)_{n\ge 0}\mapsto(z_{n+1})_{n\ge 0}$. Suppose also that the following hold.

1. For every $n\ge 0$ and $S\in\mathcal F_n$ with $\mu(S)>0$,
   $$
   \mu\bigl(S\cap\{\varepsilon_{n+1}\ge 0\}\bigr)>0.
   $$
2. There is a real constant $C\ge 0$ such that for every $n\ge 0$, every $S\in\mathcal F_n$, all $\mathcal F_n$-measurable functions $a,b\colon\Omega\to\mathbb R$, and every real $d$ with $b(\omega)-a(\omega)\le d$ for all $\omega\in\Omega$,
   $$
   \mu\bigl(S\cap\{a<\varepsilon_{n+1}\le b\}\bigr)
   \le \max\{Cd,0\}\,\mu(S).
   $$

For every $\beta,x,y\in\mathbb R$ with $0<\beta<1$, $x>0$, and $y>0$, define $X_0=x$, $Y_0=y$ and, for $n\ge 0$,
$$
X_{n+1}=\beta X_n+\varepsilon_{n+1},\qquad
Y_{n+1}=\beta Y_n+\varepsilon_{n+1}.
$$
Then
$$
\mu\{\omega\in\Omega:\ \forall n\ge 0,\ (X_n(\omega)>0\ \Longleftrightarrow\ Y_n(\omega)>0)\}>0.
$$

## Proof

### A prefix of positive paths

Interchanging $x$ and $y$ leaves the agreement event unchanged, so assume $x\le y$. Both paths are adapted. Indeed, their initial values are constant, and at each step the earlier value is measurable in the next $\sigma$-algebra by the filtration property. Multiplication by $\beta$ and addition of the next innovation preserve measurability. The agreement event $G$ is therefore measurable, since it is a countable intersection of events each expressed using the two positivity sets at one time.

Let $S_0=\Omega$ and $S_{n+1}=S_n\cap\{\varepsilon_{n+1}\ge 0\}$. By induction $S_n\in\mathcal F_n$. The induction uses $\mathcal F_n\subseteq\mathcal F_{n+1}$ and measurability of $\varepsilon_{n+1}$. The first innovation hypothesis gives $\mu(S_n)>0$ for every $n$, starting from $\mu(S_0)=1$. On $S_N$ both paths are positive up to and including time $N$. They start positive, and each step through time $N$ multiplies a positive value by $\beta>0$ and adds a nonnegative innovation.

Subtracting the two recurrences cancels the shared innovation. Induction from $Y_0-X_0=y-x$ gives
$$
Y_n-X_n=\beta^n(y-x)\ge 0.
$$

### Disagreement after the prefix

Put $D=C(y-x)\ge 0$. Choose $N\ge 0$ so that
$$
\sum_{k=0}^{\infty} D\beta^{N+k+1}
=\beta^N\frac{D\beta}{1-\beta}<1.
$$
Since $|\beta|<1$, the geometric series with terms $\beta^k$ sums to $1/(1-\beta)$. Multiplying it by the nonnegative constant $D\beta^{N+1}$ gives the displayed sum, and $\beta^N\to 0$ gives the strict inequality for some $N$. Lean takes this bound in the extended nonnegative reals. Since the terms are nonnegative and summable, mapping their real sum by $r\mapsto\max\{r,0\}$ gives the sum of the mapped terms.

For $k\ge 0$, set $m=N+k$ and let $B_k$ be the event that $S_N$ occurs and exactly one path is positive at time $m+1$. Since $X_{m+1}\le Y_{m+1}$, every such disagreement has $X_{m+1}\le 0<Y_{m+1}$. By the recurrences this requires
$$
-\beta Y_m<\varepsilon_{m+1}\le -\beta X_m.
$$
The endpoints $a=-\beta Y_m$ and $b=-\beta X_m$ are $\mathcal F_m$-measurable by adaptation. Their difference at every outcome is $\beta(Y_m-X_m)=\beta^{m+1}(y-x)$, so take $d=\beta^{m+1}(y-x)\ge 0$. Also $S_N\in\mathcal F_m$ since $N\le m$. The interval hypothesis applied with these endpoints, this width, and $S=S_N$, followed by measure monotonicity for $B_k$ inside the interval event on $S_N$, gives
$$
\mu(B_k)\le D\beta^{N+k+1}\mu(S_N).
$$

Countable subadditivity now yields
$$
\mu\left(\bigcup_{k\ge 0}B_k\right)
\le \sum_{k=0}^{\infty}\mu(B_k)
\le \mu(S_N)\sum_{k=0}^{\infty}D\beta^{N+k+1}
<\mu(S_N).
$$
The last inequality uses $0<\mu(S_N)\le 1$. Every outcome of $S_N$ outside $G$ has a disagreement at some time. The prefix argument places that time at $N+k+1$ for some $k\ge 0$, so $S_N\subseteq G\cup\bigcup_{k\ge 0}B_k$. If $\mu(G)=0$, monotonicity and subadditivity would give $\mu(S_N)\le\mu(\bigcup_{k\ge 0}B_k)$, a contradiction. Thus $\mu(G)>0$. The proof uses adaptation and the two conditional hypotheses. The theorem includes shift ergodicity as assumed in the source problem.

## Lean statements

- `OMA.S_mo_297380.path` defines the autoregressive path recursively from the initial value and innovations. `OMA.S_mo_297380.main` states the positive-probability conclusion under the filtration, shift ergodicity, innovation, coefficient, and starting-value hypotheses. [Lean statement](statement.lean)
- `MO297380.nonnegativePrefix` defines $S_n$. `MO297380.path_measurable` and `MO297380.prefix_measurable` establish measurability at time $n$ for the path value and $S_n$, respectively. `MO297380.path_pos_of_prefix` gives positivity at every time through the end of the prefix for a positive start and coefficient. [Lean proof](proof.lean)
- `MO297380.path_gap` gives the exact difference between the two paths. `MO297380.geometric_tail_lt_one` gives the cutoff $N$ at which the sum of the later interval-bound factors is less than one. `OMA.solution` proves the type of `OMA.S_mo_297380.main`. [Lean proof](proof.lean)
