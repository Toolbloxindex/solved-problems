# The A₁ blowdown chart maps into a quadratic cone and its normal derivatives span ℂ³

## Source and exact scope

The MathOverflow problem concerns blow-ups and tangent cones. The Lean statement is a supporting calculation for the problem’s $(-2)$-curve example, using an affine chart of the standard $A_1$ resolution. The statement header credits an AI-generated formalization with Codex, submitted by @Genbox. [Blow-up and tangent cone](https://mathoverflow.net/questions/176020)

In this chart, $u$ is the coordinate transverse to the exceptional locus $u=0$, and $t$ is the coordinate along it. Set $F(u,t)=(u,ut,ut^2)$ in $\mathbb C^3$, with coordinates indexed by $0,1,2$ in Lean. The normal derivative here means the complex derivative with respect to $u$ at $u=0$ for fixed $t$, taken coordinate by coordinate. The theorem gives the contraction and derivative along $u=0$, the cone equation for the entire chart image, and a spanning identity for the three derivatives at $t=-1,0,1$.

**Theorem.** For every $t\in\mathbb C$, one has $F(0,t)=(0,0,0)$, and the three coordinate functions of $u\mapsto F(u,t)$ have complex derivatives $1,t,t^2$, respectively, at $u=0$. For every $u,t\in\mathbb C$, writing $(X,Y,Z)=F(u,t)$ gives $XZ=Y^2$. For every $x,y,z\in\mathbb C$, there exist $a,b,c\in\mathbb C$ such that
$$
x=a+b+c,\qquad y=-a+c,\qquad z=a+c.
$$

## Proof

Fix $t\in\mathbb C$. At $u=0$ the three coordinates of $F(0,t)$ are $0$, $0\cdot t$, and $0\cdot t^2$, all zero. Lean proves the equality of vectors by checking equality at each index in the finite set $\{0,1,2\}$. All three coordinate equalities were machine-checked by simplification after enumerating the indices.

The identity function on $\mathbb C$ has derivative $1$ at $0$. The constant-multiple rule says that if $f$ has derivative $d$ at $0$, then $u\mapsto f(u)k$ has derivative $dk$ there for any fixed $k\in\mathbb C$. Apply this rule to the identity with $k=t$ and $k=t^2$. Both are constant as $u$ varies, and $1\cdot t=t$ and $1\cdot t^2=t^2$. Together with the derivative of the first coordinate, this gives the normal derivative $(1,t,t^2)$.

For any $u,t\in\mathbb C$, associativity and commutativity of multiplication give
$$
XZ=u(ut^2)=u^2t^2=(ut)^2=Y^2.
$$
The normal derivative also satisfies the same cone equation, since $1\cdot t^2=t^2$.

At $t=-1,0,1$, the derivative vectors are $(1,-1,1)$, $(1,0,0)$, and $(1,1,1)$, respectively. Their linear combination with coefficients $a,b,c$ has coordinates $(a+b+c,-a+c,a+c)$. Given any $(x,y,z)\in\mathbb C^3$, choose
$$
a=\frac{z-y}{2},\qquad b=x-z,\qquad c=\frac{z+y}{2}.
$$
Division by $2$ is valid in $\mathbb C$. The sum $a+c$ is $2z/2=z$, the difference $-a+c$ is $2y/2=y$, and $a+b+c=z+(x-z)=x$. This gives the required identities and shows that these three normal derivatives span $\mathbb C^3$. Lean verifies the cone equation and the three coefficient identities by normalizing the ring expressions.

## Lean statements

- `OMA.S_mo_176020.F` defines the chart map as a three-coordinate complex vector.
- `OMA.S_mo_176020.main` states the contraction and coordinate derivatives, the cone equation for the chart image, and the three spanning identities with existential coefficients. [Lean statement](statement.lean)
- `OMA.solution` proves the proposition stated by `OMA.S_mo_176020.main`. [Lean proof](proof.lean)
