# A necessary equation for a positive investment threshold

## Source and exact scope

Caroline’s MathOverflow problem “Hypergeometric function” asks how to determine the investment threshold $V^{*}$ and the scale $A$ in a proposed solution involving a confluent hypergeometric function. The candidate is required to satisfy a differential equation and a boundary condition at zero as well as the two conditions at the threshold. The problem also asks whether the threshold and scale can be obtained in closed form. [Source problem](https://mathoverflow.net/questions/234490)

Write $v=V^{*}$, let $I$ be the investment cost, and write the candidate function as $F(x)=Ax^\theta H(x)$, where the exponent $\theta$ is real. In the source application, $H$ denotes the composite function of $x$ obtained by fixing the hypergeometric parameters and including the fixed scaling of its argument. Thus $H'(v)$ is the derivative with respect to the investment variable, including that scaling. The real power $x^\theta$ is used near the positive point $v$.

The theorem gives a supporting result for the source problem. For any real scale, exponent, and cost, if the factor $H$ is differentiable at a positive point and the candidate has value equal to that point minus the cost and slope one there, the point must satisfy the equation below. The equation eliminates the scale, and its scope is limited to a necessary condition from the two conditions at that point.

In the source problem’s final display, the first term is $v^2$. Expanding the identity below and putting all terms on the left gives $v^2H'(v)$ as the corresponding term.

The Lean declaration is the statement submitted by @Genbox in the upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`.

**Theorem.** For every $H\colon\mathbb R\to\mathbb R$ and every $A,\theta,v,I\in\mathbb R$, suppose $v>0$ and $H$ is differentiable at $v$. Define $F\colon\mathbb R\to\mathbb R$ by $F(x)=Ax^\theta H(x)$ using the real power. If $F(v)=v-I$ and $F'(v)=1$, then

$$
v(v-I)H'(v)=\bigl((1-\theta)v+\theta I\bigr)H(v).
$$

## Proof

Since $v>0$, the real power rule applies at $v$ and gives the derivative $\theta v^{\theta-1}$ for $x\mapsto x^\theta$. The constant multiple rule and the product rule apply because both the power function and $H$ are differentiable at $v$. They give

$$
F'(v)=A\theta v^{\theta-1}H(v)+Av^\theta H'(v).
$$

For a positive base, the real exponent law gives $v^{\theta-1}=v^\theta/v$. Multiplying the derivative formula by $v$ and cancelling the nonzero denominator gives

$$
vF'(v)=Av^\theta\bigl(\theta H(v)+vH'(v)\bigr).
$$

The slope condition $F'(v)=1$ makes the left-hand side equal to $v$. Multiply this identity by $H(v)$ and regroup its right-hand side. By the value condition, the factor $Av^\theta H(v)$ is $v-I$, so

$$
vH(v)=(v-I)\bigl(\theta H(v)+vH'(v)\bigr).
$$

Expanding the right-hand side and moving $(v-I)\theta H(v)$ to the left gives

$$
v(v-I)H'(v)=\bigl(v-\theta(v-I)\bigr)H(v)
=\bigl((1-\theta)v+\theta I\bigr)H(v).
$$

## Lean statements

- `OMA.S_mo_234490.main` states the implication from differentiability, positivity, value matching, and smooth pasting to the necessary threshold equation.
- `mo234490_scaled_deriv` proves the product derivative identity after multiplication by the positive evaluation point.
- `OMA.solution` proves the type of `OMA.S_mo_234490.main` by applying that derivative identity and eliminating the scale using the two boundary conditions.

[Lean statement](statement.lean) · [Lean proof](proof.lean)
