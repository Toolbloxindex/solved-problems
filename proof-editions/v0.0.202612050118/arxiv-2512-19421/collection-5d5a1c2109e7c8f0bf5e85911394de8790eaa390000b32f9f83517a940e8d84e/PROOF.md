# Two-sided bounds for real power differences with $0<c_1\le\beta\le\alpha\le c_2$ and $q>0$

## Source and exact scope

Karthik Adimurthi and Mitesh Modasiya prove local Hölder regularity for bounded weak solutions of a doubly nonlinear nonlocal parabolic equation in a mixed singular–degenerate range. They identify the analogous regularity for the local equation as an open problem. [Source paper](https://arxiv.org/abs/2512.19421)

The Lean statement credited to @yhay81 comes from the upstream repository at commit `ae27933512517071023c18255fd9dbc80e5a1c98`. It formalizes the paper’s algebraic lemma `alg_lem`, a supporting result for the regularity problem.

For two ordered positive real inputs between fixed positive endpoints, the gap between their real powers lies between explicit multiples of the gap between the inputs. The multiples depend on the endpoints and the exponent, with separate formulas for exponents at least one and for exponents strictly between zero and one.

**Theorem.** For all real $c_1,c_2,\alpha,\beta,q$ with $0<c_1\le\beta\le\alpha\le c_2$, if $1\le q$, then

$$
q\frac{c_1^q}{c_2}(\alpha-\beta)
\le \alpha^q-\beta^q
\le q\frac{c_2^q}{c_1}(\alpha-\beta).
$$

If $0<q<1$, then

$$
q\frac{c_1}{c_2^{2-q}}(\alpha-\beta)
\le \alpha^q-\beta^q
\le q\frac{c_2}{c_1^{2-q}}(\alpha-\beta).
$$

## Proof

If $\beta=\alpha$, both inequalities in each exponent range reduce to $0\le 0$. Assume $\beta<\alpha$ and set $f(t)=t^q$. Every $t$ in $[\beta,\alpha]$ satisfies $t\ge\beta\ge c_1>0$. The derivative formula for real powers at positive arguments gives $f'(t)=q t^{q-1}$ there. Differentiability gives continuity on the closed interval, and the same formula gives the derivative throughout its interior. The mean value theorem therefore supplies $x\in(\beta,\alpha)$ for which

$$
q x^{q-1}=\frac{\alpha^q-\beta^q}{\alpha-\beta}.
$$

Here $0<c_1\le x\le c_2$. Multiplying by the positive interval length gives $\alpha^q-\beta^q=q x^{q-1}(\alpha-\beta)$. In both exponent ranges, $q$ is positive, so lower and upper bounds on $x^{q-1}$ give bounds on the power difference after multiplication by $q(\alpha-\beta)$.

When $1\le q$, the real power with exponent $q$ is nondecreasing on positive bases, so $c_1^q\le x^q\le c_2^q$. The exponent subtraction law gives $x^{q-1}=x^q/x$. Using the numerator bounds and $c_1\le x\le c_2$ in the denominators gives

$$
\frac{c_1^q}{c_2}
\le \frac{x^q}{c_2}
\le \frac{x^q}{x}
\le \frac{c_2^q}{x}
\le \frac{c_2^q}{c_1}.
$$

All numerators here are positive, so enlarging a positive denominator decreases the quotient. Multiplying the resulting bounds on $x^{q-1}$ by $q(\alpha-\beta)$ proves the first pair of inequalities.

When $0<q<1$, we have $2-q>0$ and $q-1=1-(2-q)$. The exponent subtraction law now gives $x^{q-1}=x/x^{2-q}$. Monotonicity for the positive exponent $2-q$ gives $0<c_1^{2-q}\le x^{2-q}\le c_2^{2-q}$. Together with the bounds on $x$, this yields

$$
\frac{c_1}{c_2^{2-q}}
\le \frac{x}{c_2^{2-q}}
\le \frac{x}{x^{2-q}}
\le \frac{c_2}{x^{2-q}}
\le \frac{c_2}{c_1^{2-q}}.
$$

Multiplication by $q(\alpha-\beta)$ proves the second pair of inequalities.

## Lean statements

- `OMA.S_arxiv_2512_19421.main` states both pairs of bounds under the same ordered positive endpoints, with separate hypotheses for the two exponent ranges. [Lean statement](statement.lean)
- `OMA.solution` proves exactly the type of `OMA.S_arxiv_2512_19421.main`. It uses `Real.hasDerivAt_rpow_const` for the derivative and `exists_hasDerivAt_eq_slope` for the mean value theorem. The local argument `bounds` then transfers the bounds on $x^{q-1}$ to the difference of powers. [Lean proof](proof.lean)

## References

[Source problem](<https://arxiv.org/abs/2512.19421>) — Karthik Adimurthi, Mitesh Modasiya  
Formal statement — credited to @yhay81
