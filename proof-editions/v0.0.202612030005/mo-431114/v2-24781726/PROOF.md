# An irreducible plane sextic with smooth local branches and nonabelian fundamental group of the complement

## Source and exact scope

The [2022 MathOverflow problem](https://mathoverflow.net/questions/431114) asks for an irreducible complex projective plane curve with unramified normalization and noncommutative complement fundamental group. The checked regularity condition is that in each affine chart, the germ at every curve point is a finite union of zero sets of complex analytic functions vanishing there with nonzero derivative. This expresses smoothness of the local branches, including at a point where branches meet. The group is the fundamental group in the usual complex projective topology, at a base point outside the curve.

**Theorem.** There is an irreducible homogeneous polynomial in three complex variables whose projective curve has the stated smooth local branches in every affine chart and whose complement has a nonabelian fundamental group at some base point.

## Proof

### Equation and irreducibility

In homogeneous coordinates $[z:x:y]$ set
$$
P=xy,\qquad Q=xz^2+2x^2y-y^3,\qquad F=Q^2-P^3.
$$
This is homogeneous of degree six. Regard it as a polynomial of degree four in $z$ with coefficients in $\mathbb C[x,y]$, leading coefficient $x^2$. Substitute $x=1,y=h^2$ in its coefficients. The resulting polynomial factors as
$$
\bigl(z^2-h^2(h^4+h-2)\bigr)\bigl(z^2-h^2(h^4-h-2)\bigr).
$$
Each monic quadratic is irreducible over $\mathbb C[h]$. In fact its constant term up to sign is $h^2(h^4+\epsilon h-2)$ with $\epsilon=\pm1$, which has a simple zero at $h=\epsilon$: the value vanishes there and the derivative is $5\epsilon$. It is therefore not a square, and a monic quadratic of the form $z^2-D$ over this ring would have a root if it factored. The two quadratics are distinct and are exchanged by $h\mapsto-h$.

Any factors specialized from the original coefficients are fixed by $h\mapsto-h$. Unique factorization in $\mathbb C[h,z]$ implies that a fixed divisor of the displayed product contains either both irreducible factors or neither. So one specialized factor in any factorization of $F$ has degree zero in $z$. In the specialization the leading coefficient of $F$ becomes one, so the degrees of both factors in $z$ are preserved. Hence the original constant-in-$z$ factor divides $x^2$. It cannot be divisible by $x$, because the coefficient of $z^0$ of $F$ at $x=0$ is $y^6$. It is therefore a unit. This proves irreducibility.

### The local branches

At a point where the projective gradient of $F$ is nonzero, its dehomogenized equation gives the required local branch. Euler's identity for a homogeneous polynomial shows that vanishing of the affine derivative on the curve would imply vanishing of the remaining homogeneous partial derivative as well.

The only points on the curve with vanishing homogeneous gradient are $[1:0:0]$ and $[0:1:0]$. To verify the exclusion of other points, suppose $P\ne0$ and all the partial derivatives vanish. Then $Q\ne0$, and $F_z=4Qxz=0$ gives $z=0$. With $A=2x^2-y^2$, the equations $F=0$ and $F_y=0$ reduce to
$$
A^2=x^3y,\qquad 2A(2x^2-3y^2)=3x^3y .
$$
Here $A\ne0$, so subtraction gives $2x^2+3y^2=0$. Substituting this relation in $9A^2=9x^3y$ then gives $64x=9y$. Together the two identities imply $12450x^2=0$, a contradiction. If $P=0$, then $Q=0$. If $x=0$, $Q=-y^3$ forces $y=0$. If $y=0$, $xz^2=0$, giving the other possibility. Lean verifies the gradient and these polynomial identities.

Near either of these two points the local functions satisfy $P=a^2+bQ$ for analytic functions $a,b$ with $a=0$ at the point. In the chart $z=1$ take $D=1+2xy$, $a=y^2/\sqrt D$ and $b=y/D$, since $PD=y^4+yQ$. In the chart $x=1$ take $D=1-y^2/2$, $a=iz/(\sqrt2\sqrt D)$ and $b=1/(2D)$, since $PD=-z^2/2+Q/2$. Each square root is chosen analytically near $D=1$ with value one. Also $dQ$ is nonzero at the point, by its linear term $x$ or $2y$, respectively.

For small $ba$, the equation $w-w^3=ba$ has two analytic solutions $w_+,w_-$ near $1,-1$ by the inverse function theorem, since the derivative at both is $-2$. Put $q_\pm=(a/w_\pm)^3$. The defining equation of $w_\pm$ gives $a^2+bq_\pm=a^2/w_\pm^2$, so both $q_\pm$ solve $q^2=(a^2+bq)^3$. The factorization near the point is
$$
q^2-(a^2+bq)^3
=(q-q_+)(q-q_-)
  \bigl(1-b^2[(a^2+bq)+(a^2+bq_+)+(a^2+bq_-)]\bigr).
$$
For $a\ne0$ the two roots are distinct in a small neighborhood and polynomial division gives the formula. When $a=0$, both roots are zero and it holds directly. With $q=Q$ the last factor is nonzero near the point because it equals one there. Therefore $Q-q_+$ and $Q-q_-$ define the two local branches. Both derivatives are $dQ$ at the point, since a cube of an analytic function vanishing there has zero derivative. This supplies the analytic equations with nonzero derivative in the two singular charts.

### The complement and its covering

Over a point $[v]$ of the complement use the three roots of
$$
t^3-3P(v)t-2Q(v)=0.
$$
Under $v\mapsto cv$, $t$ scales by $c$, so the root fibers are intrinsically defined. Equivalently a root gives the vector $t\overline v/\sum_i|v_i|^2$, independent of the choice of representative. The cubic has distinct roots: a multiple root would satisfy $t^2=P(v)$ and then $t^3=-Q(v)$, implying $Q(v)^2=P(v)^3$. Locally in a projective chart, normalize a nonzero coordinate to one. The simple roots extend to three distinct continuous root functions by the implicit function theorem, and account for all roots. They furnish local covering charts.

Put $\omega=\exp(2\pi i/3)$ and use complex parameters $u$ with $1/2<|u|<2$ and $u^6\ne1$. Set
$$
C(u)=(u^3+u^{-3})/2,\qquad v(u)=\bigl(\sqrt{4064+64C(u)},1,16\bigr).
$$
The square root is continuous using the logarithm on the right half-plane, since $|C(u)|<8$. Here $P(v)=16$ and $Q(v)=64C(u)$. The discriminant expression is $4096(C(u)^2-1)\ne0$, since $C(u)^2-1=(u^3-u^{-3})^2/4$. The three continuous roots on this parameter space are
$$
t_j(u)=4(\omega^ju+\omega^{-j}u^{-1}),\qquad j=0,1,2.
$$
The formula follows by cubing and using $\omega^3=1$, and the roots are distinct by the discriminant test.

Take $u_0=3i/2$. Use one path on the circle of radius $3/2$ from $u_0$ to $\omega u_0$, and another on that circle to $-u_0$ followed by a radial path to $u_0^{-1}=-2i/3$. The radius along the second segment passes through one, but the negative imaginary ray contains no sixth root of unity there. Both paths project to loops based at $[v(u_0)]$, because $C$ takes the same value at both endpoints as at $u_0$. Lifting along the first path takes sheet $j$ to $j+1$ modulo three. Lifting along the second takes $j$ to $-j$ modulo three. These identities follow from the displayed roots, with the finite sheet calculations checked in Lean. In particular the reflection fixes sheet zero and moves sheet one, whereas the turn takes zero to one. The two permutations do not commute. Monodromy of a covering depends only on the based homotopy class, so the two loop classes in the complement do not commute.

## Lean statements

OMA.S_mo_431114.main states existence of an irreducible homogeneous plane equation with the specified local branch condition and nonabelian fundamental group at a complement point. OMA.solution proves the statement. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030020/results/mo-431114/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030020/results/mo-431114/proof.lean)
