# Affine graphs have zero curvature and a bijective signed arc-length coordinate

## Source and exact scope

The MathOverflow problem asks about the limiting behavior of iterating curvature as a function of arc length. The formalization, generated with Codex and submitted by @Genbox, treats affine initial graphs. [Limit Behavior of Iterated Curvature-Function](https://mathoverflow.net/questions/209768)

For a graph $y=f(x)$ oriented in the direction of increasing $x$, the signed curvature at horizontal coordinate $x$ is $f''(x)/(1+f'(x)^2)^{3/2}$. The signed arc-length coordinate is measured from the point with horizontal coordinate $0$. The integral from $0$ to $x$ is oriented, so it is negative for $x<0$.

A line of any slope and intercept has zero curvature at every point. Each signed distance measured along the line from its intersection with the vertical axis picks out a unique point. The first iterate is therefore the zero function. Since the zero function is itself affine, every later iterate is zero as well.

**Theorem.** For every $a,b\in\mathbb R$, let $f(t)=at+b$ for $t\in\mathbb R$. Then for every $x\in\mathbb R$,

$$
\frac{f''(x)}{\bigl(1+f'(x)^2\bigr)^{3/2}}=0.
$$

Moreover, for every $s\in\mathbb R$ there is exactly one $x\in\mathbb R$ such that

$$
\int_0^x \sqrt{1+f'(t)^2}\,dt=s.
$$

## Proof

Fix $a,b\in\mathbb R$. The derivative of the identity is $1$. Multiplying the identity by the constant $a$ and adding the constant $b$ therefore gives $f'(t)=a$ at every $t$. Differentiating this constant function gives $f''(x)=0$ at every $x$. Substitution gives zero curvature, since the denominator $(1+a^2)^{3/2}$ is positive.

Write $c=\sqrt{1+a^2}$. The arc-length integrand is the constant $c$, so the interval integral is

$$
\int_0^x \sqrt{1+f'(t)^2}\,dt=(x-0)c=xc.
$$

The constant-integral formula holds for all real endpoints. If $x<0$, reversing the endpoints gives the negative of $(0-x)c$, which is again $xc$.

Since $a^2\ge 0$, we have $1+a^2\ge 1>0$. The square root of a positive real number is positive, so $c\ne 0$. For any $s\in\mathbb R$, the choice $x=s/c$ satisfies $xc=s$ by cancellation. Conversely, if $xc=s$, division by $c$ gives $x=s/c$. This proves existence and uniqueness.

## Lean statements

- `OMA.S_mo_209768.main` states the conjunction of zero signed curvature everywhere and the existence of exactly one horizontal coordinate for each real signed arc-length value, for every real slope and intercept. [Lean statement](statement.lean)
- `OMA.solution` proves that same conjunction. It rewrites the derivative as a constant function, evaluates the integral of a constant, and uses the nonzero square root to exhibit the unique coordinate. [Lean proof](proof.lean)
