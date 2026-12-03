# Cubic polynomials with second derivative $2$ at zero and a second critical point arbitrarily close to zero

## Source and exact scope

Johnny T.’s MathOverflow problem asks what information about a smooth function $g\colon\mathbb R^n\to\mathbb R$ with a nondegenerate critical point at the origin guarantees that its Morse coordinate domain contains a prescribed $\varepsilon$-box around the origin. [MathOverflow problem](https://mathoverflow.net/questions/289993)

The Lean result uses the statement submitted by @Genbox at upstream repository commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`. However small a positive radius is chosen, a real cubic can have a critical point at zero with second derivative $2$ there and another critical point on the positive side within that radius. Lean checks the witness bounds and derivative values. By the chain rule, these examples show that a fixed Hessian alone cannot guarantee a uniform Morse coordinate box, even in one dimension. This is a supporting result for the source problem, which asks what information suffices to guarantee a prescribed box.

**Theorem.** For every real $\varepsilon>0$, there exist real numbers $a$ and $x$ with $0<x<\varepsilon$ such that $f(z)=z^2-az^3$ has derivative zero at $0$ and at $x$, and $p(z)=2z-3az^2$ has derivative $2$ at $0$.

## Proof

For all real $a$ and $y$, apply the power rule to the identity function at $y$, whose derivative is $1$. Its square and cube have derivatives $2y^{2-1}\cdot 1$ and $3y^{3-1}\cdot 1$, respectively. The constant-multiple and difference rules give

$$
f'(y)=2y^{2-1}\cdot 1-a\bigl(3y^{3-1}\cdot 1\bigr)=2y-3ay^2=p(y).
$$

In particular, $f'(0)=0$.

Fix $\varepsilon>0$ and set $x=\varepsilon/2$, so $0<x<\varepsilon$. Set $a=2/(3x)$. Since $3x>0$, the coefficient $a$ is positive and $f$ is cubic. Cancellation gives $3ax=a(3x)=2$. Hence

$$
f'(x)=2x-3ax^2=x(2-3ax)=0.
$$

For the derivative of $p$ at zero, apply the constant-multiple rule to $2z$ and the power and constant-multiple rules to $3az^2$. Subtracting the two derivatives gives

$$
p'(0)=2\cdot 1-3a\bigl(2\cdot 0^{2-1}\cdot 1\bigr)=2.
$$

Lean's final `norm_num` step simplifies this value at zero for arbitrary real $a$. Since $p=f'$ everywhere, $f''(0)=2$. The polynomial is smooth and zero is a nondegenerate critical point.

If a Morse coordinate diffeomorphism $\varphi$ were defined on a neighborhood containing $(-\varepsilon,\varepsilon)$, it would satisfy $\varphi(0)=0$ and $f(t)=f(0)\pm\varphi(t)^2$ there. Injectivity gives $\varphi(x)\ne 0$, and applying the chain rule to $\varphi^{-1}\circ\varphi$ at $x$ gives $(\varphi^{-1})'(\varphi(x))\varphi'(x)=1$, so $\varphi'(x)\ne 0$. The normal form would then give $f'(x)=\pm 2\varphi(x)\varphi'(x)\ne 0$, contradicting the computed derivative.

## Lean statements

- `OMA.S_mo_289993.main` states the existence of $a,x\in\mathbb R$ for every $\varepsilon>0$, with $0<x<\varepsilon$ and the three derivative assertions above. [Lean statement](statement.lean)
- The private helper `mo289993_cubic_deriv` proves the derivative formula for every real $a$ and $y$. `OMA.solution` proves the type of `OMA.S_mo_289993.main` with the explicit witnesses above. [Lean proof](proof.lean)
