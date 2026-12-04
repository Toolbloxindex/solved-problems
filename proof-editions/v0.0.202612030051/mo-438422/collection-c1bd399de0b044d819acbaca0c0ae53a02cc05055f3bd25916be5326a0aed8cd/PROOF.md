# The half-line Gaussian image formula is nonnegative and strictly below the free heat kernel

## Source and exact scope

The source problem starts from the comparison between the Dirichlet and free heat kernels. It asks whether, on a proper domain $\Omega\subsetneq\mathbb R^n$, the Dirichlet heat evolution of nonnegative data can agree with the free heat evolution of the same data extended by zero. The catalogue credits Ilovemath for the source problem. [MathOverflow problem 438422](https://mathoverflow.net/questions/438422)

The upstream repository credits the Lean statement as “statement submitted by @Genbox” at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`. The Gaussian image formula on $(0,\infty)$ subtracts the contribution from the reflected point $-y$ from the free kernel at $x,y$.

At every positive time and every pair of positive positions, the theorem says that this subtraction leaves a nonnegative value and strictly decreases the original free-kernel value. This pointwise bound on the explicit formula is a supporting result for the kernel comparison in the source problem. The identification of the formula with the Dirichlet heat kernel and equality of the semigroup outputs are outside the scope of the Lean declaration.

**Theorem.** For $t>0$ and real displacement $z$, define the Gaussian profile by

$$
G_t(z)=\bigl(\sqrt{4\pi t}\bigr)^{-1}\exp\!\left(-\frac{z^2}{4t}\right),
$$

where the square root is the nonnegative real square root. For every $x,y,t\in\mathbb R$ satisfying $x>0$, $y>0$, and $t>0$,

$$
0\le G_t(x-y)-G_t(x+y)<G_t(x-y).
$$

## Proof

Fix $x,y,t$ satisfying the three positivity hypotheses. Since $x>0$ and $y>0$, the product $xy$ is positive. Expanding the squares gives

$$
[-(x-y)^2]-[-(x+y)^2]=(x+y)^2-(x-y)^2=4xy>0.
$$

In particular, $-(x+y)^2\le -(x-y)^2$. Division by $4t>0$ preserves this inequality. The real exponential is increasing, so

$$
\exp\!\left(-\frac{(x+y)^2}{4t}\right)
\le \exp\!\left(-\frac{(x-y)^2}{4t}\right).
$$

The prefactor $\bigl(\sqrt{4\pi t}\bigr)^{-1}$ is positive. Indeed, $\pi>0$ and $t>0$ give $4\pi t>0$, the square root of a positive real is positive, and the reciprocal of a positive real is positive. Multiplying the exponential comparison by this common prefactor gives $G_t(x+y)\le G_t(x-y)$. Hence $G_t(x-y)-G_t(x+y)\ge 0$.

The real exponential is positive at every real input. Together with positivity of the prefactor this gives $G_t(x+y)>0$. Subtracting this positive value from $G_t(x-y)$ gives the strict upper bound.

## Lean statements

- `OMA.S_mo_438422.G` defines the Gaussian profile as a function of real time and displacement.
- `OMA.S_mo_438422.main` states the two inequalities for all positive real $x,y,t$. [Lean statement](statement.lean)
- `OMA.solution` proves the type of `OMA.S_mo_438422.main` by comparing the Gaussian exponents and proving positivity of the reflected term. [Lean proof](proof.lean)
