# The squared derivatives of the proposed trefoil coordinates sum to $-16z-36z^4$

## Source and exact scope

The MathOverflow problem asks for an Enneper–Weierstrass or isothermal parametrization starting from a trigonometric parametrization of the trefoil. It proposes the complex coordinate polynomials

$$
\Gamma_1(w)=w-2w^2,\qquad
\Gamma_2(w)=-i(w+2w^2),\qquad
\Gamma_3(w)=-2iw^3,
$$

where $i^2=-1$. On the unit circle, substituting $w=e^{i\theta}$ and taking real parts gives the trigonometric coordinates in the problem, since $\operatorname{Re}(e^{ik\theta})=\cos(k\theta)$ and $\operatorname{Re}(-ie^{ik\theta})=\sin(k\theta)$. The catalogue credits Aobara for the source problem. [MathOverflow problem 239017](https://mathoverflow.net/questions/239017)

The upstream attribution at repository commit `7f5e0bbdd1037c502ba75c1568f45719830447b6` reads “statement submitted by @Genbox”.

This supporting result computes the sum of the three squared derivatives everywhere in the complex plane. The sum is nonzero at $1$, so it is a nonzero polynomial and fails the nullity condition somewhere in every nonempty open domain. This rules out using the proposed polynomials directly as Enneper–Weierstrass coordinates.

**Theorem.** For every $z\in\mathbb C$, both

$$
\Gamma_1'(z)^2+\Gamma_2'(z)^2+\Gamma_3'(z)^2=-16z-36z^4
\qquad\text{and}\qquad
-16\cdot 1-36\cdot 1^4\ne 0
$$

hold in $\mathbb C$. The primes denote complex derivatives and the squares are ordinary complex squares.

## Proof

Fix $z\in\mathbb C$. The identity function $w\mapsto w$ has derivative $1$ at $z$. The power rule gives derivatives $2z$ and $3z^2$ for its square and cube. The sum, difference and constant-multiple rules then give

$$
\Gamma_1'(z)=1-4z,\qquad
\Gamma_2'(z)=-i(1+4z),\qquad
\Gamma_3'(z)=-6iz^2.
$$

Lean uses the derivative rules to establish each `HasDerivAt` and then identifies the corresponding `deriv` value. Substituting these values and using $i^2=-1$ gives

$$
\begin{aligned}
\Gamma_1'(z)^2+\Gamma_2'(z)^2+\Gamma_3'(z)^2
&=(1-4z)^2-(1+4z)^2-36z^4\\
&=(1-8z+16z^2)-(1+8z+16z^2)-36z^4\\
&=-16z-36z^4.
\end{aligned}
$$

Lean checks this identity by ring normalization. The separate numerical check has the single input $1\in\mathbb C$. The expression $-16\cdot 1-36\cdot 1^4$ equals $-52$, and numerical normalization in Lean verifies that the expression is nonzero.

For the geometric interpretation, write $w=u+iv$ with $u,v\in\mathbb R$ and let $X(w)=\operatorname{Re}(\Gamma_1(w),\Gamma_2(w),\Gamma_3(w))$, with real parts taken coordinatewise. Write the vector of complex derivatives at $w$ as $a+ib$ with $a,b\in\mathbb R^3$. Holomorphicity gives $X_u=a$ and $X_v=\operatorname{Re}(i(a+ib))=-b$. The equal-length and orthogonality equations for conformal coordinates are $|a|^2=|b|^2$ and $a\cdot b=0$. Together they require the sum of the derivative squares, $|a|^2-|b|^2+2i\,a\cdot b$, to vanish. At $w=1$ the sum is $-52$. A nonzero polynomial in one complex variable has only finitely many roots, so the required vanishing cannot hold throughout any nonempty open domain.

## Lean statements

- `OMA.S_mo_239017.main` states the derivative-square identity for every complex input together with the nonvanishing numerical expression at $1$. [Lean statement](statement.lean)
- `OMA.solution`, credited to @Toolbloxindex, proves that proposition by differentiating the three polynomials, simplifying their squared sum, and verifying the inequality at $1$. [Lean proof](proof.lean)
