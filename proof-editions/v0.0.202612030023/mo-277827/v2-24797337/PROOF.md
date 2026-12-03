# Exact Gaussian integral for the potential $x^2+c$

## Source and exact scope

The MathOverflow problem *Asymptotic expansion of a Gaussian integral and heat kernel* asks about asymptotic expansions. The checked result settles one case, the one-dimensional potential $V(x)=x^2+c$ with an arbitrary real shift $c$. The exact formula holds for every $t>0$ and has no logarithmic factor in its large-$t$ behavior. The formalization was AI-generated with Codex and submitted by @Genbox. [Source problem](https://mathoverflow.net/questions/277827)

The integral is over the real line with respect to Lebesgue measure, and the square root is the nonnegative real square root.

**Theorem.** For every $t,c\in\mathbb R$ with $t>0$,

$$
\int_{\mathbb R} \exp\bigl(-t(x^2+c)\bigr)\,dx
= \exp(-tc)\sqrt{\frac{\pi}{t}}.
$$

## Proof

Fix $t,c\in\mathbb R$ with $t>0$. For every real $x$, distributivity and commutativity of addition give $-t(x^2+c)=-tc-tx^2$. The exponential addition law therefore gives

$$
\exp\bigl(-t(x^2+c)\bigr)=\exp(-tc)\exp(-tx^2).
$$

The factor $\exp(-tc)$ is independent of $x$, so the constant-multiple rule for the integral yields

$$
\int_{\mathbb R}\exp\bigl(-t(x^2+c)\bigr)\,dx
=\exp(-tc)\int_{\mathbb R}\exp(-tx^2)\,dx.
$$

Mathlib's Gaussian integral formula gives $\int_{\mathbb R}\exp(-ax^2)\,dx=\sqrt{\pi/a}$ for a positive real parameter $a$. We can apply it with $a=t$ by the hypothesis $t>0$. Substituting this value gives the stated identity.

## Lean statements

- `OMA.S_mo_277827.main` states the integral identity for all real $t,c$ with $t>0$. [Lean statement](statement.lean)
- `OMA.solution` proves that same statement. It verifies the exponent identity by polynomial normalization, then applies `Real.exp_add`, `integral_const_mul`, and `integral_gaussian`. [Lean proof](proof.lean)
