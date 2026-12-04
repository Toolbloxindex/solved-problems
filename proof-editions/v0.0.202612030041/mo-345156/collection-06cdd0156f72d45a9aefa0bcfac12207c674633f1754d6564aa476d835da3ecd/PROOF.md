# A smooth polynomial with a degenerate minimum on the unit disk

## Source and exact scope

In the MathOverflow problem *What does one call a Morse function whose nondegenerate condition is relaxed?*, user106458 asks for terminology and literature references for navigation functions when the target is allowed to be a degenerate critical point. The Lean statement (statement submitted by @Genbox) comes from the upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`. [Source problem](https://mathoverflow.net/questions/345156)

This supporting result gives an example of the relaxed condition on the closed unit disk. The polynomial is real analytic on the whole plane, and the theorem computes both first partial derivatives everywhere. Its unique zero and only critical point in the plane are at the origin, where it has its global minimum. Its maximum on the disk is one, attained all along the unit circle. The theorem gives the second derivatives of the two axis restrictions at the origin, both zero. The first-derivative formulas also imply that the mixed derivatives there vanish, so the minimum is degenerate.

**Theorem.** Let $f\colon\mathbb R^2\to\mathbb R$ be given by $f(x,y)=(x^2+y^2)^2$. Then $f$ is real analytic, in the sense of the top-order assertion `ContDiff ℝ ⊤ f`, and hence is $C^\infty$. For every $x,y\in\mathbb R$, the coordinate derivatives exist and satisfy

$$
\partial_x f(x,y)=4x(x^2+y^2),\qquad
\partial_y f(x,y)=4y(x^2+y^2).
$$

For all $x,y\in\mathbb R$, one has $f(x,y)\geq 0$, and $f(x,y)=0$ if and only if $x=y=0$. If $x^2+y^2\leq 1$, then $f(x,y)\leq 1$. If $x^2+y^2=1$, then $f(x,y)=1$. The two first partial derivatives vanish simultaneously if and only if $x=y=0$. At the origin, the second derivatives along the coordinate axes satisfy

$$
\left.\frac{d}{dx}\left(\frac{d}{dx}f(x,0)\right)\right|_{x=0}=0,
\qquad
\left.\frac{d}{dy}\left(\frac{d}{dy}f(0,y)\right)\right|_{y=0}=0.
$$

## Proof

The coordinate projections are real analytic. Real analyticity is preserved by sums and products, so it holds for their squares, the sum of those squares, and the square of that sum.

Fix $y$ and differentiate $t\mapsto(t^2+y^2)^2$ at $t=x$. The inner derivative is $2x$, since the identity has derivative $1$ and $y^2$ is constant in $t$. Differentiating the outer square contributes the factor $2(x^2+y^2)$, so the result is $4x(x^2+y^2)$. With $x$ fixed, the same rules give inner derivative $2y$ and outer factor $2(x^2+y^2)$ at $t=y$, giving $4y(x^2+y^2)$.

Write $r=x^2+y^2$. Both summands are nonnegative, so $r=0$ forces $x^2=y^2=0$ and hence $x=y=0$. Since $f(x,y)=r^2$, it is nonnegative, and if it is zero then $r=0$ by the zero-product property. Conversely, substituting the origin gives zero. This proves that the global minimum is unique. If $r\leq 1$, then $(1-r)r\geq 0$ because both factors are nonnegative. It follows that $r^2\leq r\leq 1$. If $r=1$, then $r^2=1$, giving the boundary value and the disk maximum.

Suppose both first derivatives vanish. If $r=0$, the sum-of-squares argument gives the origin. If $r\ne 0$, the equations $(4x)r=(4y)r=0$ give $4x=4y=0$. Since $4\ne 0$, this again forces $x=y=0$. Conversely, substituting the origin gives zero in both formulas.

On each coordinate axis, the first derivative of the restricted function is $g(t)=4t\cdot t^2$ by the respective partial derivative formula. The product rule gives $g'(0)=4\cdot 0^2+(4\cdot 0)(2\cdot 0)=0$. This proves both asserted second-derivative values. To see the degeneracy, the first-derivative formulas give $\partial_x f(0,y)=0$ for every $y$ and $\partial_y f(x,0)=0$ for every $x$. Differentiating these zero functions gives the two mixed derivatives at the origin. Together with the two axis values, they make the Hessian at the origin the zero matrix.

## Lean statements

- `OMA.S_mo_345156.f` defines the polynomial on pairs of real numbers.
- `OMA.S_mo_345156.main` states top-order smoothness, the two first-derivative formulas, the value and disk bounds, the characterization of simultaneous vanishing of the first derivatives, and the two second-derivative equalities on the axes.
- `OMA.solution` proves the proposition stated by `OMA.S_mo_345156.main`.

[Lean statement](statement.lean) · [Lean proof](proof.lean)
