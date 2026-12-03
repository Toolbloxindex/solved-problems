# No odd homogeneous harmonic polynomial map of degree at least three is injective on the unit ball in $\mathbb R^3$

## Source and exact scope

The source asks whether three harmonic real polynomials of one odd homogeneous degree at least three, vanishing as a map at the origin, can give an injective map of the open unit ball in $\mathbb R^3$ into $\mathbb R^3$. Harmonic means that the sum of the three second partial derivatives is the zero polynomial. [MathOverflow 195491 (2015)](https://mathoverflow.net/questions/195491).

**Theorem.** There are no odd integers $m\ge3$ and triples $P=(P_1,P_2,P_3)$ of harmonic homogeneous real polynomials of degree $m$ such that $P(0)=0$ and $P$ is injective on the open unit ball.

## Proof

### A singular point on the sphere

Suppose such a map exists. Homogeneity and scaling any pair of points into the ball with the same positive factor make $P$ globally injective. The matrix $A=DP$ has harmonic homogeneous entries of degree $k=m-1$. Suppose it is nonsingular on the sphere. Choose a unit vector $x$ minimizing $|\det A(x)|$. Change to orthonormal input coordinates with third vector $x$, and apply a constant invertible output map making $A(x)=I$. This preserves homogeneity, harmonicity and the minimizing location, since it scales the absolute determinants by a constant. The determinant is positive near $x$ in the new coordinates, so it has a local minimum along the two great circles through $x$ with initial directions $e_1,e_2$.

Let $B_j$ and $C_j$ be the first and second derivatives of $A$ along these circles at $x$, for $j=1,2$. Then $B_j=\partial_j A(x)$. Euler's identity gives $\partial_3 A(x)=kI$, and equality of mixed partials gives the third columns of $B_1,B_2$ as $ke_1,ke_2$. The first column of $B_2$ is the second column of $B_1$ by the same symmetry. The sum of the three second derivatives of each $P_i$ vanishes, giving the second column of $B_2$ as minus the first column of $B_1$ minus $ke_3$. Thus for real entries $a,b,c,d,e,f$,
$$
B_1=\begin{pmatrix}a&d&k\\ b&e&0\\ c&f&0\end{pmatrix},
\qquad B_2=\begin{pmatrix}d&-a&0\\ e&-b&k\\ f&-k-c&0\end{pmatrix}.
$$
At the identity the first derivative of the determinant is the trace. Since both first derivatives vanish, $e=-a$ and $d=b$. Multiplying the matrices gives
$$
\operatorname{tr}(B_1^2)+\operatorname{tr}(B_2^2)=4(a^2+b^2)-2k^2 .
$$
The circle accelerations are both $-x$, so $C_1+C_2=\partial_1^2 A(x)+\partial_2^2 A(x)-2kI=-k(k+1)I$. Here harmonicity replaces the first two derivatives by $-\partial_3^2A$, and homogeneity gives $\partial_3^2 A(x)=k(k-1)I$. At the identity the second derivative of the determinant along either circle is $\operatorname{tr}C_j+(\operatorname{tr}B_j)^2-\operatorname{tr}(B_j^2)$, by the quadratic terms in the determinant expansion. Lean checks the matrix and determinant algebra. Summing gives $-k^2-3k-4(a^2+b^2)<0$. At a local minimum both second derivatives must be nonnegative. Hence $A$ is singular at some unit vector $x$.

### Three zero-set branches

Choose a nonzero output linear functional $\ell$ vanishing on the image of $DP(x)$ and put $q=\ell\circ P$. Then $Dq(x)=0$ and Euler's identity gives $q(x)=0$. Write points as $y+zx$ with $y\perp x$. If $q$ is zero, choose any three distinct rays in the affine plane $x+x^\perp$ from $x$. Otherwise expand $q(y+zx)=\sum_{j=0}^m z^j Q_j(y)$ with $Q_j$ homogeneous of degree $m-j$. If $s$ is the largest index for which $Q_s\ne0$, its degree $d=m-s$ is at least two by $q(x)=0$ and $Dq(x)=0$. The coefficient of $z^s$ in the Laplacian of $q$ is the transverse Laplacian of $Q_s$, since the term from two $z$-derivatives would come from a coefficient above $s$. Thus $Q_s$ is harmonic.

On the unit circle in the transverse plane write $g(\theta)=Q_s(\omega(\theta))$, with $\omega$ the unit direction. Homogeneity and the polar Laplacian give $g''+d^2g=0$. As $Q_s\ne0$, this is a nonzero linear combination of $\cos(d\theta)$ and $\sin(d\theta)$, so there are at least three distinct simple zeros modulo $2\pi$ since $d\ge2$. The function
$$
r^{-d}q(x+r\omega(\theta))
=\sum_{j=0}^s r^{s-j}Q_j(\omega(\theta))
$$
for $r\ne0$ extends smoothly to $r=0$, where it is $g(\theta)$. The implicit function theorem at three simple zeros supplies three continuous branches of points $x+r\omega(\theta_i(r))$ in $q^{-1}(0)$ for small $r\ge0$. Their initial directions are distinct and remain separated for sufficiently small radii. Distinct radii give different points by distance from $x$, so the branches meet only at $x$.

### The projective obstruction

Injectivity and $P(0)=0$ imply $P(x)\ne0$. All the branch images lie in the two-dimensional plane $\ker\ell$. Choose linear coordinates $(u,v)$ on this plane with $u(P(x))>0$. On short enough branches, $u(P(\cdot))>0$ by continuity. The ratio $v(P(\cdot))/u(P(\cdot))$ is injective on their union. In fact equality makes the two images positive scalar multiples with some multiplier $\lambda>0$. By homogeneity and global injectivity, the original inputs then differ by the multiplier $\lambda^{1/m}$. Both have $x$-coordinate one, so that multiplier is one and the inputs coincide.

The three arcs cannot map continuously and injectively to the real line. Take short, disjoint nontrivial arcs sharing only their initial point. Two of their terminal values must lie on the same side of the initial value. By the intermediate value theorem each of those two arcs hits a common value strictly between the initial value and both terminal values. The two inputs are distinct, a contradiction.

## Lean statements

`OMA.S_mo_195491.main` states the proposed existence and `OMA.disproof` rules it out. `mo195491Singular` finds a singular point, `mo195491Branches` gives the three branches, and `mo195491No_germs` proves the obstruction from their image ratios. [Audited statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030016/results/mo-195491/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030016/results/mo-195491/proof.lean).
