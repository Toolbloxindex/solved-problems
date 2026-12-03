# No starting triangle keeps the empty-circumdisk iteration both collinearity-free and bounded

## Source and exact scope

The [2017 MathOverflow problem](https://mathoverflow.net/questions/283093) asks if iterated insertion of Delaunay circumcenters, starting from a noncollinear triangle, can avoid both collinear triples and unbounded diameter. The checked rule adds the circumcenter of every nondegenerate triangle of current sites whose open circumdisk contains no site. In particular it allows other sites on the boundary and does not choose a triangulation in case of ties.

**Theorem.** Under this rule, for every three noncollinear initial sites in $\mathbb R^2$, some stage contains three distinct collinear sites or the diameters of the successive site sets are unbounded.

## Proof

The checked argument forces the collinearity alternative in the first three rounds. Translation and positive scaling carry the updates bijectively to the corresponding updates of transformed sites, since they preserve circumcenters and scale all distances by the same factor. Normalize the initial vertices $a,b,c$ to the unit circle about $0$. The first update gives $S_1=\{0,a,b,c\}$. Assume that $S_1,S_2,S_3$ contain no collinear triple. Then no pair of original vertices is antipodal, and the inner product of any two distinct original vertices lies strictly between $-1$ and $1$.

For a pair $x,y$ of original vertices put
$$
m_{xy}=\frac{x+y}{2(1+x\cdot y)}.
$$
It satisfies $x\cdot m_{xy}=y\cdot m_{xy}=1/2$, so it is equidistant from $0,x,y$. Also $\|m_{xy}\|^2=1/[2(1+x\cdot y)]$. The remaining vertex $z$ is outside or on the corresponding circle exactly when
$$
(x+y)\cdot z\le 1+x\cdot y.
$$
This follows by subtracting $\|m_{xy}\|^2$ from $\|z-m_{xy}\|^2$. The condition is equivalent to $(x-z)\cdot(y-z)\ge0$. Every candidate for a new point of $S_2$ is one of these three pair centers, since the four triples from $S_1$ consist of the original triangle and the three triples with $0$. Each pair center satisfying its inequality occurs in $S_2$.

### Obtaining a new site on a bisector

Suppose $S$ is a finite site set with no collinear triple, and $p,q\in S$ are distinct. Choose a point $d$ on their perpendicular bisector and a direction $u$ parallel to that bisector, with some $z\in S$ satisfying $u\cdot(z-p)>0$. For any $x\in S$, the difference of squared distances to $x$ and $p$ at $d+tu$ is
$$
\|x-d\|^2-\|p-d\|^2-2t\,u\cdot(x-p).
$$
Assume this difference at $t=0$ is nonnegative whenever $u\cdot(x-p)=0$. Also assume either all $u\cdot(x-p)\ge0$ or the difference at $t=0$ is nonnegative for every site. Minimize the ratio of the initial difference to $2u\cdot(x-p)$ over sites with positive denominator. At the resulting $t$, all squared-distance differences are nonnegative. For positive denominators this is minimality, and for zero denominators the differences are constant. If there are negative denominators then the second assumption gives $t\ge0$, so those differences stay nonnegative too. There is equality for $q$ and for a minimizing site. The three boundary sites are distinct and noncollinear, so $d+tu$ is inserted by the rule. Its distance to $p$ is positive, since it is equidistant from the distinct sites $p,q$. If it were already a site, its distance to itself would be zero, contradicting minimality of the distance to $p$. If two distinct existing sites lie on the same bisector, this new site is the third collinear point.

### When all three disks are empty

All three original angles are then at most $\pi/2$. If $x\cdot y>0$, the corresponding chord length is less than $\sqrt2$. The sine law on the unit circumcircle implies that the opposite angle is less than $\pi/4$, since its sine is less than $\sqrt2/2$ and it is at most $\pi/2$. There cannot be two such angles since the angles sum to $\pi$ and the third is at most $\pi/2$. So we can choose a vertex $a$ with $a\cdot b\le0$ and $a\cdot c\le0$.

Both $m_{ab}$ and $m_{ac}$ lie in $S_2$ on the perpendicular bisector of $0,a$. They are distinct: a common center would be equidistant from $a,b,c$, so would be $0$, whereas their scalar product with $a$ is $1/2$. The disk of center $a/2$ through $0,a$ is empty in $S_2$. The required squared-distance difference for a site $z$ is $\|z\|^2-a\cdot z$. It is nonnegative for $0,a,b,c$ by Cauchy–Schwarz. For $m_{ab},m_{ac}$ it is nonnegative by the squared-norm formula and the nonpositive inner products at $a$. For $m_{bc}$ it is nonnegative because $a\cdot(b+c)\le0$. Use the bisector argument with $d=a/2$ and with $u$ the component of $b$ perpendicular to $a$. It is nonzero because $0,a,b$ are not collinear, and $u\cdot b=\|u\|^2>0$. The new center gives the third collinear site in $S_3$.

### When one disk is not empty

Relabel so $(a+b)\cdot c>1+a\cdot b$. Put $A=a\cdot b$, $B=a\cdot c$, $C=b\cdot c$. Since $1+A>0$, at least one of $B,C$ is positive. Exchange $a,b$ if necessary to have $B>0$. Every point $z\in S_2$ satisfies $(a+c)\cdot z\le1+B$, with equality only at $a,c$. For $0$ this is strict. For $b$, use $A+C<B+2C-1<1+B$. The center $m_{ab}$ is excluded by the failed empty-disk test. For $m_{ac}$ the scalar product is $1<1+B$. For any included $m_{bc}$, the scalar product is
$$
\frac{A+B+C+1}{2(1+C)}
<\frac{B+C}{1+C}<1+B.
$$
The first strict inequality uses $A+1<B+C$, and the second uses $1+BC>0$ from $0<B<1$ and $-1<C<1$. Moreover $m_{ac}$ does occur in $S_2$ by the bound just shown for $b$.

Now use $p=a,q=c$, their midpoint for $d$, and $u=-(a+c)$ in the bisector argument. For every site $z$, $u\cdot(z-a)=1+B-(a+c)\cdot z\ge0$, and it vanishes only at the two sites equidistant from the midpoint. The site $0$ has strict inequality. Thus a new site is inserted on the bisector of $a,c$. That bisector already contains $0$ and $m_{ac}$, which are distinct since $a\cdot m_{ac}=1/2$. Again there are three distinct collinear sites in $S_3$. Lean checks the finite indexing of the initial triples and verifies the displayed identities used to test their circumdisks.

## Lean statements

OMA.S_mo_283093.main asserts existence of a starting triangle avoiding both outcomes. The checked argument refutes it by producing collinearity by round three under the empty-open-disk rule. OMA.disproof proves its negation. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030020/results/mo-283093/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030020/results/mo-283093/proof.lean)
