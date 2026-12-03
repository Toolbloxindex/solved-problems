# Counterexample to continuity of the effective volatility with sine drift

## Source and exact scope

The source problem asks for conditions under which a parametrized stochastic differential equation (SDE) has a unique weak solution. It also asks whether there is a subset of parameter values on which the solution law is continuous in the topology of weak convergence. The process starts at $z\in\mathbb R$. At parameter $a\in\mathbb R$, time $t\ge 0$, and state $x\in\mathbb R$, its drift is $b(a,t,x)$ and its effective volatility is

$$
\frac{\sigma(a,t,x)}{1+\mathbf{1}_{\{b(a,t,x)>0\}}}.
$$

The indicator is one when the drift is strictly positive and zero otherwise. The problem assumes that $b$ and $\sigma$ are bounded and Lipschitz and that $\inf_{a,t,x}\sigma(a,t,x)>0$. The catalogue credits GJC20 for the source problem. [MathOverflow problem 401631](https://mathoverflow.net/questions/401631)

The Lean declaration records the statement submitted by @Genbox in the upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`.

This supporting result shows that the source problem's coefficient assumptions permit a jump in the effective volatility. The sine drift stays between minus one and one and changes by at most the change in state. With the volatility numerator fixed at one, the effective volatility takes the value one at zero and approaches one half from positive states. The result concerns this coefficient as a function of state, with the same example at every time and parameter.

**Counterexample.** Define $v\colon\mathbb R\to\mathbb R$ by

$$
v(x)=\frac{1}{1+\mathbf{1}_{\{\sin x>0\}}}.
$$

The sine function satisfies $|\sin x-\sin y|\le |x-y|$ for every $x,y\in\mathbb R$ and $|\sin x|\le 1$ for every $x\in\mathbb R$. At zero, $v(0)=1$ and $\lim_{x\to 0^+}v(x)=\tfrac12$. Consequently, $v$ is discontinuous at zero.

## Proof

Mathlib's `Real.lipschitzWith_sin` gives the Lipschitz bound with constant $1$, since distance on the real line is absolute difference. Its `Real.abs_sin_le_one` gives the pointwise bound. To obtain the coefficients in the source problem, set $b(a,t,x)=\sin x$ and $\sigma(a,t,x)=1$. The drift is bounded by the sine bound and is Lipschitz on the full product domain because the state projection is $1$-Lipschitz. The numerator is bounded and Lipschitz because it is constant, and its infimum is $1>0$. These coefficients give the effective volatility $v$.

At $x=0$, $\sin 0=0$, so the strict positivity test is false. Lean evaluates this branch to $1/(1+0)=1$. For every $x\in(0,\pi)$, `Real.sin_pos_of_pos_of_lt_pi` gives $\sin x>0$. With that inequality, Lean simplifies the true branch to $1/(1+1)=\tfrac12$ throughout the interval.

Since $\pi>0$, `Ioo_mem_nhdsGT` puts $(0,\pi)$ in the right-hand neighborhood filter at zero. Thus $v$ eventually agrees with the constant $\tfrac12$ in that filter. The constant function converges to $\tfrac12$, and `Tendsto.congr'` transfers the limit to $v$ by eventual equality.

If $v$ were continuous at zero, it would converge to $v(0)=1$ along the full neighborhood filter. The right-hand filter is finer, so $v$ would also tend to $1$ from the right. Every neighborhood of zero contains positive real numbers, so the right-hand filter is nontrivial. Uniqueness of limits in the real line, via `tendsto_nhds_unique`, would give $\tfrac12=1$, which Lean rules out by arithmetic. Hence $v$ is discontinuous at zero.

## Lean statements

- `OMA.S_mo_401631.main` states the two sine bounds, the value and right-hand limit of $v$ at zero, and discontinuity there. [Lean statement](statement.lean)
- `OMA.solution` proves that conjunction. [Lean proof](proof.lean)
