# Tangency parameters for a catenoid and a unit sphere

## Source and exact scope

Joseph O'Rourke's MathOverflow problem asks whether, for sufficiently small center separation $d\ge 2$, a least-area surface enclosing two unit balls consists of spherical caps joined by a catenoid of revolution. It also asks how to locate the contact rings if that description holds. [MathOverflow problem 410494](https://mathoverflow.net/questions/410494)

This supporting result uses the statement submitted by @Genbox in the upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`.

For each real parameter, the formulas give positive neck and contact radii and a signed axial offset from the contact point to the sphere center. The contact point lies on the resulting unit-circle profile, where the circle and the catenoid have the same slope, given by the hyperbolic sine of the parameter. The formulas describe a single junction. Fitting both contact rings at a prescribed separation $d$ and proving area minimality are separate steps.

**Theorem.** For every $u\in\mathbb R$, define

$$
a=\frac{1}{\cosh^2 u},\qquad r=a\cosh u,\qquad h=a\cosh u\,\sinh u.
$$

Then $a>0$, $r>0$, $r^2+h^2=1$, and $h/r=\sinh u$. The function $x\mapsto a\cosh(x/a)$ has derivative $\sinh u$ at $x=au$.

## Proof

Fix $u\in\mathbb R$. The hyperbolic cosine is positive on the real line, so its square is positive and $a=1/\cosh^2 u>0$. Hence $r=a\cosh u>0$ as well. In particular, $\cosh u$, $a$, and $r$ are all nonzero, which justifies the cancellations below.

Expanding the definitions and factoring gives

$$
r^2+h^2=a^2\cosh^2 u\,(1+\sinh^2 u).
$$

The standard identity $\cosh^2 u-\sinh^2 u=1$ gives $1+\sinh^2 u=\cosh^2 u$. Substituting it and the value of $a$ yields

$$
r^2+h^2=\left(\frac{1}{\cosh^2 u}\right)^2\cosh^2 u\,\cosh^2 u=1.
$$

Also $h=r\sinh u$, so division by $r$ gives $h/r=\sinh u$.

The identity function has derivative $1$, so dividing it by the nonzero constant $a$ gives the derivative $1/a$ for $x\mapsto x/a$. The derivative of $\cosh$ at a real argument $t$ is $\sinh t$. The chain rule and multiplication by the constant $a$ therefore give the derivative at $x=au$ as

$$
a\left(\sinh\left(\frac{au}{a}\right)\frac{1}{a}\right)=\sinh u,
$$

where $au/a=u$ and the remaining factors of $a$ cancel.

For the geometric interpretation, measure the axial coordinate $x$ from the catenoid's neck and put the sphere center on the axis at $x=au+h$. Its positive radial profile in the axial plane is the graph of $\rho(x)=\sqrt{1-(x-au-h)^2}$ wherever the radicand is positive. At $x=au$ the radicand is $1-h^2=r^2>0$, so $\rho(au)=r$ and the graph is differentiable near that point. Differentiating $\rho(x)^2+(x-au-h)^2=1$ at $au$ gives $2r\rho'(au)-2h=0$. Thus $\rho'(au)=h/r$. The catenoid profile also has value $a\cosh u=r$ there and derivative $\sinh u=h/r$, so the two profiles have the same tangent line at the contact point.

## Lean statements

- `OMA.S_mo_410494.main` states the positivity, unit-circle identity, slope quotient, and derivative for the three parameters defined from an arbitrary real $u$. [Lean statement](statement.lean)
- `OMA.solution` proves that same proposition using positivity of the hyperbolic cosine, the hyperbolic identity, algebraic simplification, and the derivative rules for composition and constant scaling. [Lean proof](proof.lean)
