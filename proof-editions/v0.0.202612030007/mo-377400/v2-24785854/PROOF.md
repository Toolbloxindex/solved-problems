# A counterexample to scheme pushouts of smooth surjections with connected fibers

## Source and exact scope

[MathOverflow problem](https://mathoverflow.net/questions/377400) (2020).

**Counterexample.** There are two smooth surjective morphisms with connected fibers from the same finite-type scheme over $\mathbb Q$ whose pushout in the category of schemes does not exist. The maps are a projection and an additive group action on affine four-space.

## Proof

Let $Y=\mathbb A^4$ have coordinates $(x,y,u,v)$. The two maps from $Y\times\mathbb A^1$ to $Y$ are the projection and $(x,y,u,v,t)\mapsto(x,y,u+tx,v+ty)$. The change of coordinates adding $(tx,ty)$ to $(u,v)$ is invertible, so each map is a smooth surjective projection up to isomorphism and has affine-line fibers. The zero section is a common section. In any pushout $P$ the two maps from $Y$ to $P$ must therefore agree, giving one invariant map $r:Y\to P$.

The invariant map $\pi=(x,y,xv-yu):Y\to\mathbb A^3$ induces $h:P\to\mathbb A^3$. For each nonzero rational $a$, the image of $\pi$ avoids the closed point $(0,0,a)$: in its residue field the equations $x=y=0$ force $xv-yu=0$. Hence $\pi$ factors through the complement of that point. The pushout property implies that $h$ also factors through the complement, since composing that factorization with the open inclusion gives the same cocone.

We now show that some nonzero point of this form must be in the image of $h$. Choose an affine open neighborhood $V$ of $r(0,0,0,0)$ and a basic open $D(f)\subseteq r^{-1}(V)$ with $f(0,0,0,0)\ne0$. Let $z$ denote the third coordinate of $\mathbb A^3$. Over the fraction field $\mathbb Q(x,y,z)$, the action with parameter $-z/(xy)$ sends $(x,y,0,z/x)$ to $(x,y,-z/y,0)$, so their images in $V$ agree. The two maps into $V$ are defined on basic opens in $\mathbb A^3$. Their denominators are $x b_0$ and $y b_1$, where $b_0,b_1$ are obtained by clearing the powers of $x,y$ in the two evaluations of $f$. After setting $z=0$, the two denominators become powers of $x$ and $y$ times $f(x,y,0,0)$.

The coordinate ring of $V$ therefore maps into the intersection of the two localized rings inside $\mathbb Q(x,y,z)$. In the polynomial unique factorization domain this is the localization at $d=\gcd(xb_0,yb_1)$: the denominator of a reduced fraction can involve only common prime factors. Moreover $d(0,0,0)\ne0$. A common prime factor vanishing at the origin would specialize at $z=0$ to a nonzero polynomial dividing both powers-times-$f(x,y,0,0)$ expressions. Since $x,y$ are coprime, the specialization divides $f(x,y,0,0)$, contradicting its nonzero value at the origin. Thus the rational map to $V$ extends over $D(d)$, and composition with $h$ there is the inclusion by equality of the coordinate maps in the fraction field. The polynomial $d(0,0,z)$ has nonzero constant term, so some nonzero rational $a$ satisfies $d(0,0,a)\ne0$. This puts $(0,0,a)$ in the image of $h$, a contradiction.

## Lean statements

- `OMA.S_mo_377400.main` states the proposed existence of the pushout under the smooth connected-fiber hypotheses. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030007/results/mo-377400/statement.lean).
- `OMA.disproof` constructs the affine action and proves the pushout obstruction. [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030007/results/mo-377400/proof.lean).
