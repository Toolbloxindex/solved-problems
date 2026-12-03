# Angular velocity is a scalar multiple of the displacement between two distinct zero-velocity points of a rigid velocity field

## Source and exact scope

The MathOverflow problem “Kinematics of rolling knots,” credited in the catalogue to Pedro Namtior, asks how to compute the trajectories of the contact points and the center of mass of a trefoil knot rolling without slipping on a plane with exactly two points of contact at each instant. It also asks for references on such calculations. [Source problem](https://mathoverflow.net/questions/207060)

The Lean statement comes from the OMA repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6` (statement submitted by @Genbox). It gives a supporting result about a single instant. The assumed rigid velocity field is $x\mapsto v+\omega\times x$, where $v$ is the constant velocity term and $\omega$ is the angular velocity. If the field vanishes at two distinct positions, the angular velocity is a scalar multiple of their displacement, which allows the angular velocity to be zero. Their cross product vanishes as well.

For a knot rolling without slipping on a stationary plane, the material points touching the plane have zero velocity at that instant. The theorem supplies a constraint at each such instant. Computing the trajectories requires tracking the contact geometry and motion over time.

**Theorem.** Let $v,\omega,p,q$ be arbitrary real triples. Assume $p\ne q$, $v+\omega\times p=0$, and $v+\omega\times q=0$. Then

$$
\omega\times(p-q)=0
\qquad\text{and}\qquad
(\omega,p-q)\text{ is linearly dependent over }\mathbb R.
$$

## Proof

Assume $p\ne q$ and that the velocity vanishes at $p$ and $q$. Equating the two zero velocities and cancelling the common term $v$ gives $\omega\times p=\omega\times q$. The cross product with fixed first argument $\omega$ is linear in the second argument, so

$$
\omega\times(p-q)=\omega\times p-\omega\times q=0.
$$

Also $p-q\ne 0$, since $p-q=0$ would imply $p=q$.

To prove the dependence, let $a,b\in\mathbb R^3$ satisfy $b\ne 0$ and $a\times b=0$. The three coordinates of the cross-product equation give

$$
a_1b_2-a_2b_1=0,\qquad
a_2b_0-a_0b_2=0,\qquad
a_0b_1-a_1b_0=0.
$$

Lean checks all nine ordered pairs $(i,j)\in\{0,1,2\}^2$ and proves $a_i b_j-a_j b_i=0$ in each case. The three diagonal cases subtract an expression from itself, the pairs $(1,2),(2,0),(0,1)$ give the displayed equations, and reversing each of those pairs negates the corresponding left-hand side.

Since $b\ne 0$, some coordinate $b_i$ is nonzero. For every $j$ the identity for $(i,j)$ gives

$$
b_i a_j+(-a_i)b_j=-(a_i b_j-a_j b_i)=0.
$$

Thus the linear combination $b_i a+(-a_i)b$ is the zero vector. Linear independence of the ordered pair would force both coefficients in this zero combination to vanish, contradicting $b_i\ne 0$. Applying this argument to $a=\omega$ and $b=p-q$ proves the second conclusion. Dividing the zero combination by $b_i$ gives $a=(a_i/b_i)b$, which yields the scalar-multiple description in the title.

## Lean statements

- `OMA.S_mo_207060.main` states the two conclusions for any rigid velocity field of the given form and any two distinct points at which it vanishes. [Lean statement](statement.lean)
- `mo207060_dependent_of_crossProduct_eq_zero` is the private lemma proving linear dependence for two real triples whose cross product vanishes when the second triple is nonzero. `OMA.solution` proves the type of `OMA.S_mo_207060.main` by deriving the cross-product identity and applying that lemma. [Lean proof](proof.lean)
