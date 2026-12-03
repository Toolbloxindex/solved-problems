# The three-dimensional Gaussian is an eigenfunction of $\Delta-|\mathbf{x}|^2$ with eigenvalue $-3$

## Source and exact scope

The MathOverflow problem, credited in the catalogue to Lawless, asks for a Green’s function for $\Delta-|\mathbf{x}|^2$ in three dimensions. For a point $\mathbf{x}'\in\mathbb R^3$, the requested equation is $(\Delta-|\mathbf{x}|^2)f=\delta_{\mathbf{x}'}$, where $\delta_{\mathbf{x}'}$ is the Dirac delta at $\mathbf{x}'$. [MathOverflow problem](https://mathoverflow.net/questions/239319)

The Lean statement submitted by @Genbox appears in the upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`. For $\mathbf{x}=(x,y,z)$, use $|\mathbf{x}|^2=x^2+y^2+z^2$ and $\Delta=\partial_x^2+\partial_y^2+\partial_z^2$, with the other two coordinates held fixed in each derivative.

At every point of real three-dimensional space, with no further hypotheses, applying the operator to the product of three one-dimensional Gaussians gives $-3$ times that same product. This supporting result gives the action of the operator on a single eigenfunction.

**Theorem.** Define $g(t)=\exp(-t^2/2)$ for $t\in\mathbb R$ and $F(x,y,z)=g(x)g(y)g(z)$. For every $x,y,z\in\mathbb R$,
$$
\partial_x^2 F(x,y,z)+\partial_y^2 F(x,y,z)+\partial_z^2 F(x,y,z)
-(x^2+y^2+z^2)F(x,y,z)=-3F(x,y,z).
$$

## Proof

### Derivatives of the one-dimensional Gaussian

The identity function has derivative $1$ at every real $t$. Squaring by the power rule, dividing by the nonzero constant $2$, and negating show that $-t^2/2$ has derivative $-t$. The real exponential is differentiable everywhere with derivative equal to itself, so the chain rule gives
$$
g'(t)=-t\exp(-t^2/2)=-t g(t)
$$
at every $t$. In particular, the function $g'$ is given everywhere by the product of the differentiable functions $t\mapsto -t$ and $g$. Their product rule gives
$$
\frac{d}{dt}\bigl(-t g(t)\bigr)
=(-1)g(t)+(-t)(-t g(t))=(t^2-1)g(t).
$$

For any real constants $a,b$, the function $t\mapsto a g(t)b$ therefore has first derivative $t\mapsto a(-t g(t))b$ by the constant multiple rule. Because this equality holds at every real $t$, we can use that expression as the function to differentiate a second time. Applying the same rule to the derivative just computed yields
$$
\frac{d^2}{dt^2}\bigl(a g(t)b\bigr)=a\bigl((t^2-1)g(t)\bigr)b.
$$

### Applying the operator

Fix $x,y,z\in\mathbb R$. In the $x$ derivative, the constants $(a,b)$ are $(1,g(y)g(z))$. In the $y$ derivative they are $(g(x),g(z))$, and in the $z$ derivative they are $(g(x)g(y),1)$. These factors are independent of the coordinate being differentiated. The second derivative formula and associativity and commutativity of real multiplication give
$$
\begin{aligned}
\partial_x^2 F(x,y,z)&=(x^2-1)F(x,y,z),\\
\partial_y^2 F(x,y,z)&=(y^2-1)F(x,y,z),\\
\partial_z^2 F(x,y,z)&=(z^2-1)F(x,y,z).
\end{aligned}
$$
Adding these three identities and subtracting the potential term leaves the coefficient
$$
(x^2-1)+(y^2-1)+(z^2-1)-(x^2+y^2+z^2)=-3.
$$
This gives the claimed equality. Each real exponential is positive, so $F$ is nonzero and the identity gives an eigenfunction with eigenvalue $-3$.

## Lean statements

- `OMA.S_mo_239319.g` defines the one-dimensional Gaussian, and `OMA.S_mo_239319.F` defines the product of its three coordinate factors.
- `OMA.S_mo_239319.main` states the operator identity for all real $x,y,z$, expressing each pure second partial derivative as two successive ordinary derivatives of the corresponding coordinate function. [Lean statement](statement.lean)
- `mo239319_gaussian_derivative` gives the first derivative of $g$. `mo239319_gaussian_slope_derivative` differentiates the function $t\mapsto -t g(t)$. `mo239319_scaled_gaussian_second_derivative` gives the second derivative with arbitrary constant factors on the left and right.
- `OMA.solution` proves the type of `OMA.S_mo_239319.main` by applying the scaled derivative formula in the three coordinates and simplifying the resulting polynomial identity. [Lean proof](proof.lean)
