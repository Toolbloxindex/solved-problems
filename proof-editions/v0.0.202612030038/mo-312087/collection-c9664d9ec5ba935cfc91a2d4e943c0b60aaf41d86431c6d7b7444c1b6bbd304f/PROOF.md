# The counterclockwise circle integral of $1/(z-w)$ is $2\pi i$ for an interior pole

## Source and exact scope

The problem asks whether integration of the de Rham residue along a smooth divisor $D$ agrees with integration over the corresponding homological tube, divided by $2\pi i$, when the smooth complex variety $X$ need not be projective. It also asks for a reference. The supplied LeftToSolve API text writes $U=X\setminus Z$ and leaves $Z$ undefined. For the residue and tubular maps along $D$, the relevant open variety is $X\setminus D$. The catalogue credits lore for the source problem. [MathOverflow problem 312087](https://mathoverflow.net/questions/312087)

The Lean theorem evaluates the integral of the reciprocal of the displacement from a pole. Its value is $2\pi i$ for every counterclockwise circle that strictly encloses the pole. This is a supporting result for the residue pairing on the complex affine line with point divisor $D=\{w\}$. The Laurent coefficient of $(z-w)^{-1}$ in $1/(z-w)$ is $1$, so dividing the contour integral by $2\pi i$ gives the residue of $dz/(z-w)$ at $w$. The source problem concerns the pairing for arbitrary de Rham classes and homology cycles in the indicated degrees.

The upstream repository records the statement submitted by @Genbox at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`.

**Theorem.** Let $c,w\in\mathbb C$ and $R\in\mathbb R$. If $|w-c|<R$, the counterclockwise circle integral is

$$
\oint_{|z-c|=R}\frac{dz}{z-w}=2\pi i.
$$

## Proof

Fix $c,w\in\mathbb C$ and $R\in\mathbb R$ with $|w-c|<R$. This inequality makes $R$ positive and ensures that $w$ is off the contour. The complex metric satisfies $\operatorname{dist}(w,c)=|w-c|$, so the inequality puts $w$ in the open metric ball of radius $R$ about $c$.

Mathlib's `circleIntegral.integral_sub_inv_of_mem_ball` takes this ball membership as its hypothesis and gives the circle integral of $(z-w)^{-1}$ around the counterclockwise circle centered at $c$ with radius $R$. Its value is $2\pi i$, as claimed. The Lean proof introduces the center, pole, radius, and ball-membership hypothesis, then applies the lemma directly to that hypothesis.

## Lean statements

- `OMA.S_mo_312087.main` states the circle integral identity under the open-ball hypothesis. [Lean statement](statement.lean)
- `OMA.solution` proves the same statement by applying Mathlib's `circleIntegral.integral_sub_inv_of_mem_ball`. [Lean proof](proof.lean)
