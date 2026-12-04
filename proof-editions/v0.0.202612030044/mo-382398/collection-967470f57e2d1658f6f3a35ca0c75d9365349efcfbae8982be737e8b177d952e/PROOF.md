# A lower bound at a fixed time for a scalar Volterra equation

## Source and exact scope

The source problem asks about critical points, extrema, monotonicity, and nonnegativity for a system of nonlinear Volterra integral equations. It emphasizes nonnegativity when the forcing can change sign with the solution and also asks about asymptotic equilibrium for a kernel that tends to zero and has a divergent integral over nonnegative times. The catalogue credits Quiet_waters for the problem. [MathOverflow problem 382398](https://mathoverflow.net/questions/382398)

The Lean statement in the upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6` carries the credit “statement submitted by @Genbox”.

This supporting result gives a lower bound for one scalar trajectory at a chosen nonnegative time. If the Volterra identity holds at that time, and both its kernel and the forcing along the trajectory are nonnegative from time zero through the chosen time, including both endpoints, the trajectory value is at least the initial term. In particular, a nonnegative initial term gives a nonnegative value at that time. The system, sign-changing forcing along the trajectory, critical points, extrema, monotonicity, and asymptotic equilibrium are outside its scope.

The integral is Mathlib’s real interval integral. For $t\ge 0$, it integrates over $(0,t]$ with respect to Lebesgue measure and takes the value zero if the integrand is nonintegrable there.

**Theorem.** For every kernel $K\colon\mathbb R\times\mathbb R\to\mathbb R$, every $F,x\colon\mathbb R\to\mathbb R$, and every $x_0,t\in\mathbb R$, assume $t\ge 0$ and

$$
K(t,s)\ge 0\quad\text{and}\quad F(x(s))\ge 0\qquad\text{for every }s\in[0,t].
$$

If the identity

$$
x(t)=x_0+\int_0^t K(t,s)F(x(s))\,ds
$$

holds, then $x_0\le x(t)$.

## Proof

Fix the data and hypotheses and put $g(s)=K(t,s)F(x(s))$. For each $s\in[0,t]$, the two sign hypotheses imply $g(s)\ge 0$ by nonnegativity of the product of nonnegative real numbers.

Since $0\le t$, the interval integral nonnegativity lemma applies to $g$ on $[0,t]$. The sign condition holds on $(0,t]$, where comparison with the zero function gives a nonnegative integral when $g$ is integrable. The integral is zero by convention when $g$ is nonintegrable there. Hence

$$
0\le \int_0^t K(t,s)F(x(s))\,ds.
$$

Rewrite $x(t)$ using the assumed identity. The resulting right-hand side is $x_0$ plus a nonnegative integral, so $x_0\le x(t)$.

## Lean statements

- `OMA.S_mo_382398.main` states the scalar lower bound at a fixed nonnegative time under the two sign hypotheses and the Volterra identity at that time. [Lean statement](statement.lean)
- `OMA.solution` proves the same statement. It uses `mul_nonneg` for the pointwise product, `intervalIntegral.integral_nonneg` for the integral, and `le_add_of_nonneg_right` for the final inequality after rewriting using the identity. [Lean proof](proof.lean)
