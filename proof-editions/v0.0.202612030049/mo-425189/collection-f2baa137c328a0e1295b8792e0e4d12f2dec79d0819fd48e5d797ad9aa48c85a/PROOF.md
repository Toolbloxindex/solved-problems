# The squared radius of the rapidly winding path is $1/n^2$

## Source and exact scope

Martin Geller’s MathOverflow problem *A path with zero increments and positive area* discusses uniform convergence, $p$-variation, and area for the paths $X_n(t)=\bigl(\cos(n^2t)/n,\sin(n^2t)/n\bigr)$ on $[0,2\pi]$. [MathOverflow problem](https://mathoverflow.net/questions/425189)

The statement submitted by @Genbox comes from repository commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`. This supporting result gives the pointwise estimate used for uniform convergence on the problem’s interval. For each positive natural index, the path stays at a constant squared distance from the origin equal to the reciprocal of the index squared, with time ranging over all of $\mathbb R$.

**Theorem.** For every $n\in\mathbb N$ with $n\ne 0$ and every $t\in\mathbb R$, writing $r$ for the image of $n$ in $\mathbb R$, one has

$$
\left(\frac{\cos(r^2t)}{r}\right)^2+
\left(\frac{\sin(r^2t)}{r}\right)^2=\frac{1}{r^2}.
$$

## Proof

Fix $n\in\mathbb N$ with $n\ne 0$ and $t\in\mathbb R$. Write $r$ for the real value of $n$ and set $\theta=r^2t$. The squared Euclidean distance from the origin is the sum of the squares of the two coordinates.

Squaring each quotient and combining the fractions over the common denominator gives

$$
\left(\frac{\cos\theta}{r}\right)^2+
\left(\frac{\sin\theta}{r}\right)^2
=\frac{\cos^2\theta+\sin^2\theta}{r^2}
=\frac{\sin^2\theta+\cos^2\theta}{r^2}
=\frac{1}{r^2}.
$$

The second equality uses commutativity of addition. The last uses the Pythagorean identity for real sine and cosine, stated in Mathlib as `Real.sin_sq_add_cos_sq`.

## Lean statements

- `OMA.S_mo_425189.main` states the squared-radius identity for every nonzero natural index and every real time. [Lean statement](statement.lean)
- `OMA.solution` proves that exact statement by squaring the quotients, combining them, and applying the real trigonometric identity after reordering the numerator. [Lean proof](proof.lean)
