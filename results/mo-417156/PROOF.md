# Unit length and derivatives of the normalized position vector in the Euclidean plane

## Source and exact scope

The MathOverflow problem considers a smooth curve $\gamma\colon[0,1]\to M$ in a Riemannian manifold $(M,g)$ and a fixed point $p$ outside its image. It assumes that for each $t$ there is a unique unit-speed geodesic from $p$ to $\gamma(t)$. It asks whether the initial velocity $v(t)\in T_pM$ is differentiable as a function of $t$ and how to express its derivative in terms of $\gamma$, $g$, and $p$. The catalogue credits Mathav for the problem. [MathOverflow problem](https://mathoverflow.net/questions/417156)

The Lean declaration is the statement submitted by @Genbox at upstream commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`. It gives a supporting result for the source problem. In the Euclidean plane with $p$ at the origin, the unit-speed geodesic to a nonzero point $q$ is the straight segment $u\mapsto u q/\|q\|$ for $0\le u\le\|q\|$. Its initial velocity is the normalized vector $q/\|q\|$, whose coordinates are the ones differentiated in the theorem.

The theorem applies at any real parameter where both coordinate functions are differentiable and the position is nonzero. At that parameter, it gives the rate of change of each component of the unit direction from the origin in terms of the position and the two coordinate derivatives. It also verifies that the direction vector has length one there.

**Theorem.** For all functions $x,y\colon\mathbb R\to\mathbb R$ and all $t,d_x,d_y\in\mathbb R$, suppose that $x$ and $y$ have derivatives $d_x$ and $d_y$ at $t$, respectively, and that $x(t)^2+y(t)^2>0$. Define
$$
r=\sqrt{x(t)^2+y(t)^2},
\qquad
d_r=\frac{2x(t)d_x+2y(t)d_y}{2r}.
$$
Then the functions
$$
s\mapsto\frac{x(s)}{\sqrt{x(s)^2+y(s)^2}},
\qquad
s\mapsto\frac{y(s)}{\sqrt{x(s)^2+y(s)^2}}
$$
have derivatives at $t$ equal, respectively, to
$$
\frac{d_xr-x(t)d_r}{r^2},
\qquad
\frac{d_yr-y(t)d_r}{r^2}.
$$
Moreover, $(x(t)/r)^2+(y(t)/r)^2=1$. Here $\sqrt{\phantom{x}}$ is the nonnegative square root on nonnegative inputs, and the quotients use Lean's real division convention, with division by zero defined to be zero.

## Proof

Write $Q(s)=x(s)^2+y(s)^2$ and $R(s)=\sqrt{Q(s)}$. By the power rule at $t$, the two squared coordinate functions have derivatives $2x(t)d_x$ and $2y(t)d_y$. The sum rule gives $Q'(t)=2x(t)d_x+2y(t)d_y$.

The hypothesis $Q(t)>0$ allows the square-root chain rule. The derivative of the square root at $Q(t)$ is $1/(2\sqrt{Q(t)})$, so $R'(t)=Q'(t)/(2r)=d_r$. Also, $Q(t)>0$ implies $R(t)=r>0$. Thus the quotient rule applies at $t$ to each of $x/R$ and $y/R$. Its numerator is the derivative of the coordinate times $r$ minus the coordinate times $d_r$, and its denominator is $r^2$. This gives the two asserted derivatives.

Finally, the square of a quotient is the quotient of the squares. Combining the terms over the common denominator and using $r^2=Q(t)$ gives
$$
\left(\frac{x(t)}r\right)^2+\left(\frac{y(t)}r\right)^2
=\frac{x(t)^2+y(t)^2}{r^2}
=\frac{Q(t)}{Q(t)}
=1.
$$
The square-root identity applies since $Q(t)\ge 0$, and the last equality uses $Q(t)>0$.

## Lean statements

- `OMA.S_mo_417156.main` states the two derivative formulas and the squared-length identity under the pointwise differentiability and positivity hypotheses. [Lean statement](statement.lean)
- `OMA.solution` proves that exact statement using the power and sum rules, the square-root chain rule, the quotient rule, and the squared-length calculation. [Lean proof](proof.lean)
