# A counterexample to the existence of a smooth effective Cartier divisor of positive degree in $\mathbb P^3_{\mathbb C}$ containing $V(x,z)$, avoiding $V(y)\setminus V(x,y)$, and meeting $V(x)$ in ambient codimension two

## Source and exact scope

In the 2022 MathOverflow problem *Extending effective Cartier divisors*, user45397 asks whether, in a smooth quasi-projective complex variety $X$ of dimension at least three, an integral codimension-one closed subscheme $C$ of an integral effective divisor $D_1$ extends to an effective Cartier divisor $D$. Given a second integral effective divisor $D_2$ with $D_1\cap D_2$ of codimension two in $X$, the extension must avoid $D_2\setminus(D_1\cap D_2)$ and meet $D_1$ in codimension two in $X$. The problem also asks whether $D$ can be smooth when $C$ is smooth, allowing $D_1$, $D_2$, and their intersection to be assumed smooth. [MathOverflow problem](https://mathoverflow.net/questions/420634)

The formalization uses the statement from LeftToSolve's open-math-agents repository (commit 58c2f8300d91620caef2883f55992b6e53c947aa). It fixes the smooth projective threefold $X=\mathbb P^3_{\mathbb C}$ with homogeneous coordinates $[x:y:z:t]$, $D_1=V(x)$, $D_2=V(y)$, and $C=V(x,z)$, where $V$ denotes the projective zero locus. The coordinate hyperplanes are effective Cartier divisors, each a copy of $\mathbb P^2_{\mathbb C}$ and hence smooth and integral. Their scheme-theoretic intersection $V(x,y)$ and the line $C$ are each copies of $\mathbb P^1_{\mathbb C}$, so both are smooth and integral. The intersection has codimension two in $X$, and $C$ has codimension one in $D_1$.

Every effective Cartier divisor in $\mathbb P^3_{\mathbb C}$ is the zero scheme of a nonzero section of some $\mathcal O(d)$, since these are all the line bundles on projective space. Nonzero sections exist only for $d\ge 0$, and the nonzero sections for $d=0$ have empty zero scheme. A divisor containing $C$ therefore has $d>0$ and is cut out by a homogeneous form of that degree. The restriction to $C$ vanishes as a polynomial exactly when it vanishes at every projective point of this reduced line. The points of $D_2$ outside $D_1$ have $y=0$ and $x\ne 0$, so avoidance means the form is nonzero at every such point. On $D_1$, a nonzero restriction cuts out a plane curve, which has codimension two in $X$. An identically zero restriction makes the intersection all of $D_1$.

At any nonzero vector $p$ representing a point of the hypersurface, choose a coordinate $p_j\ne 0$. The projective Jacobian criterion tests the coordinate derivatives in the chart obtained by fixing that coordinate at $p_j$. Euler's identity gives $\sum_i p_i\partial_i f(p)=d f(p)=0$. Thus if the chart derivatives all vanish, the derivative in coordinate $j$ vanishes too. Smoothness is equivalent to having at least one nonzero coordinate derivative at each such $p$.

For these planes and this line, there is no smooth positive-degree effective Cartier divisor through the line that misses the part of the second plane outside the first and cuts a curve on the first plane. This gives a negative answer to the smoothness question even with smooth $C$, $D_1$, $D_2$, and $D_1\cap D_2$. The checked conclusion is limited to smooth extensions. The MathOverflow answer of 25 April 2022 already gives the same counterexample and locates the necessary singularity at $[0:0:0:1]$. [MathOverflow answer](https://mathoverflow.net/a/421041)

**Counterexample.** In $\mathbb P^3_{\mathbb C}$ take $D_1=V(x)$, $D_2=V(y)$, and $C=V(x,z)$. There is no pair consisting of a positive integer $d$ and a homogeneous polynomial $f\in\mathbb C[x,y,z,t]$ of degree $d$ satisfying all four conditions below. Write $e_x,e_y,e_z,e_t$ for the four standard coordinate vectors in $\mathbb C^4$.

1. For all $y,t\in\mathbb C$, $f(0,y,0,t)=0$.
2. For all $x,z,t\in\mathbb C$ with $x\ne 0$, $f(x,0,z,t)\ne 0$.
3. For some $y,z,t\in\mathbb C$, $f(0,y,z,t)\ne 0$.
4. For every $p\in\mathbb C^4\setminus\{0\}$ with $f(p)=0$, there is an $i\in\{x,y,z,t\}$ such that $\left.\frac{d}{ds}f(p+s e_i)\right|_{s=0}\ne 0$.

## Proof

Suppose such $d$ and $f$ exist.

### Restriction to the second plane

Fix $x\ne 0$ and arbitrary $z,t$. Substitute $(x,0,sz,st)$ into $f$ to obtain a one-variable complex polynomial $q(s)$. Polynomial substitution and evaluation commute because evaluation is a ring homomorphism, so evaluating $q$ at any $s\in\mathbb C$ gives $f(x,0,sz,st)$. By condition 2 this value is nonzero for every $s$. Every positive-degree polynomial over $\mathbb C$ has a root, so $q$ is constant. Its values at $s=1$ and $s=0$ give
$$
f(x,0,z,t)=f(x,0,0,0).
$$
Every monomial with nonzero coefficient in a homogeneous form of degree $d$ has exponents summing to $d$. Scaling all coordinates by $x$ therefore multiplies each such monomial by $x^d$. Applying this to $(1,0,0,0)$ gives $f(x,0,0,0)=x^d A$, where $A=f(1,0,0,0)\ne 0$ by condition 2.

For fixed $z,t$, both $x\mapsto f(x,0,z,t)$ and $x\mapsto x^d A$ are continuous. Their equality set is closed and contains the dense subset $\mathbb C\setminus\{0\}$. This gives the following restriction identity for all $x,z,t\in\mathbb C$.
$$
f(x,0,z,t)=x^d A.
$$

### Degree one

If $d=1$, every monomial with nonzero coefficient is a scalar multiple of one coordinate, so evaluation of $f$ is additive on $\mathbb C^4$. For any $y,z,t\in\mathbb C$, split $(0,y,z,t)$ into $(0,y,0,t)+(0,0,z,0)$. Condition 1 gives zero on the first vector and the restriction identity gives zero on the second. Hence $f(0,y,z,t)=0$ for all $y,z,t$, contradicting condition 3.

### Higher degree

If $d\ne 1$, then $d\ge 2$. The vector $p=(0,0,0,1)$ is nonzero and $f(p)=0$ by condition 1. It represents the point $C\cap D_2$. The four coordinate paths through $p$ give
$$
\begin{aligned}
f(p+s e_x)&=f(s,0,0,1)=A s^d,\\
f(p+s e_y)&=f(0,s,0,1)=0,\\
f(p+s e_z)&=f(0,0,s,1)=0,\\
f(p+s e_t)&=f(0,0,0,1+s)=0.
\end{aligned}
$$
The values in the first and third rows follow from the restriction identity, with $0^d=0$ in the third. The second and fourth use condition 1. The derivative of $A s^d$ at zero is $A d\,0^{d-1}=0$ since $d-1\ge 1$. Each of the other three functions is constant and has derivative zero. The Lean proof enumerates all four coordinate indices in $\{x,y,z,t\}$ and proves that for every hypothesized $f$ of degree $d\ge 2$ each corresponding derivative at $s=0$ is zero. This contradicts condition 4 at $p$.

## Lean statements

The Lean files contain the existence proposition and the proof of its negation. [Lean statement](statement.lean) · [Lean proof](proof.lean)

- Within `OMA.S_mo_420634`, `value` evaluates a polynomial at the ordered coordinates $(x,y,z,t)$, `smooth` imposes condition 4, and `main` is the existence assertion for a positive degree and a homogeneous polynomial satisfying conditions 1 through 4.
- In the same namespace, `mo420634_eval_sum` expands evaluation as the sum of supported monomials, and `mo420634_support_degree` identifies their total degree. `mo420634_eval_scale` gives the scaling law, and `mo420634_eval_add` gives additivity in degree one.
- `mo420634_eval_path` identifies evaluation after polynomial substitution with coordinatewise evaluation of the substituted polynomials. `mo420634_restrict_nonzero` shows that on $y=0$ with $x\ne0$, evaluation is independent of $z,t$. `mo420634_restrict` gives the restriction identity on the entire plane $y=0$.
- `OMA.disproof` proves the negation of the existence proposition in `OMA.S_mo_420634.main`.
