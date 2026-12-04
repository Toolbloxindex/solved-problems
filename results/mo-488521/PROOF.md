# Counterexample to simultaneous Artin approximation for $t^2=t$ on connected étale neighborhoods of $0$ and $1$ in the complex affine line with respective residues $0$ and $1$

## Source and exact scope

Philip Engel’s MathOverflow problem asks whether formal solutions of one polynomial system at finitely many closed points of a connected complex affine variety can be approximated simultaneously to a prescribed order by a regular solution on a connected étale neighborhood. The proof uses the upstream statement credited to @futurum-dev from commit `a6955ee74b54dd6a5a17c7ee915f3a61a996b845`. [Artin approximation for finite sets?](https://mathoverflow.net/questions/488521)

The example takes $t^2=t$ on the complex affine line and prescribes the constant formal solution $0$ at the origin and $1$ at the point with coordinate one. These constants lie in the completed local rings at two distinct closed points of a connected affine variety. On every connected étale neighborhood, any global solution that matched the prescribed data would have to take the value zero in the residue field at the lift of the origin and one in the residue field at the lift of the other point. The counterexample rules this out for every choice of lifts. Failure modulo the first power of the maximal ideal at each lift answers the problem in the negative, since any higher-order agreement would imply agreement of residues.

**Counterexample.** Let $X=\operatorname{Spec}(\mathbb C[x])$. For $a\in\mathbb C$ let $x_a$ be the prime ideal $\ker(f\mapsto f(a))$, and let $\widehat{\mathcal O}_{X,x_a}$ be the completion of the local ring at its maximal ideal. Then $X$ is connected, $x_0$ and $x_1$ are distinct closed points, and $0\in\widehat{\mathcal O}_{X,x_0}$ and $1\in\widehat{\mathcal O}_{X,x_1}$ each satisfy $t^2=t$. For every étale morphism $p\colon U\to X$ from a connected scheme and every pair $u_0,u_1\in U$ satisfying $p(u_0)=x_0$ and $p(u_1)=x_1$, there is no global section $t\in\Gamma(U,\mathcal O_U)$ with $t^2=t$ and images $0$ in $\kappa(u_0)$ and $1$ in $\kappa(u_1)$.

## Proof

The polynomial ring $\mathbb C[x]$ is an integral domain. Its zero ideal is therefore a prime whose closure is the entire spectrum, since every prime contains the zero ideal. The spectrum is irreducible and hence connected.

For any $a\in\mathbb C$, evaluation at $a$ surjects onto $\mathbb C$, since it sends the constant polynomial with value $b$ to $b$ for every $b\in\mathbb C$. Its kernel is maximal because the quotient is a field, so the corresponding singleton in the spectrum is closed. The polynomial $x$ belongs to the kernel at $0$ and has value $1$ at $1$, so the two points are distinct. The identities $0^2=0$ and $1^2=1$ hold in the respective completion rings by the ring laws. Under pullback to any chosen lifts, these formal solutions have residues $0$ and $1$ respectively, since the residue field maps preserve those constants.

Suppose $U$, $p$, and the two lifts are as in the counterexample, and suppose a global section $t$ satisfies the equation and both residue conditions. Write $t(u)$ for its residue in the field $\kappa(u)$ at $u\in U$. Evaluation is a ring homomorphism, so $t^2=t$ gives $t(u)^2=t(u)$. Thus $t(u)(t(u)-1)=0$, which implies $t(u)=0$ or $t(u)=1$ because $\kappa(u)$ is a field.

For a global section $s$, the scheme basic open $D(s)$ consists of points at which the germ of $s$ is a unit. In a local ring the units are exactly the elements outside the maximal ideal, so $u\in D(s)$ if and only if $s(u)\ne 0$. Since $t(u)$ is either $0$ or $1$ and $(1-t)(u)=1-t(u)$, the complement of $D(t)$ is exactly $D(1-t)$. Both basic opens are open, so $D(t)$ is also closed.

The residue condition at $u_1$ puts $u_1$ in $D(t)$. A nonempty open and closed subset of a connected space is the entire space, since a nonempty complement would give a separation. Hence $u_0\in D(t)$, which forces $t(u_0)\ne 0$ and contradicts the residue condition there. This obstruction uses only connectedness and the residue conditions once the two lifts are given, so it applies in particular to the étale morphisms in the statement.

## Lean statements

- `OMA.S_mo_488521.line`, `OMA.S_mo_488521.point`, and `OMA.S_mo_488521.completionAt` define the affine line, the point given by the kernel of evaluation at a complex number, and the completion of its stalk at the maximal ideal. `OMA.S_mo_488521.main` states the counterexample, including connectedness, distinctness and closedness of the points, and the two formal solutions. [Lean statement](statement.lean)
- `mo488521_mem_basicOpen` characterizes membership in a scheme basic open by nonzero residue. `mo488521_basicOpen_clopen` proves that the basic open of an idempotent global section is both open and closed.
- `mo488521_point_closed` proves closedness at each complex evaluation point, and `mo488521_points_distinct` distinguishes the points at zero and one. `OMA.solution` proves the proposition stated by `OMA.S_mo_488521.main`. [Lean proof](proof.lean)
