# An odd homogeneous harmonic polynomial map in three dimensions cannot be injective

Let $P:\mathbb R^3\to\mathbb R^3$ have harmonic homogeneous components of the same odd degree $m\ge3$. Injectivity on the unit ball would imply global injectivity, by scaling any two points into the ball with the same positive factor. We show that injectivity is impossible.

## A singular point on the unit sphere

The entries of $DP$ are harmonic homogeneous polynomials of degree $k=m-1$. Suppose the minimum of $|\det DP|$ on the unit sphere is positive and is attained at $x$. Use an orthonormal input basis with third vector $x$, and a linear output change normalizing the Jacobian $A$ to $A(x)=I$. Write $B_1,B_2$ for the first derivatives of $A$ at $x$ along the first two coordinate directions and $C_1,C_2$ for its second derivatives along the corresponding great circles. Euler’s identity gives the radial derivative $kI$. Mixed partial symmetry and the vanishing Laplacian of each component then give the forms
$$
B_1=\begin{pmatrix}a&d&k\\ b&e&0\\ c&f&0\end{pmatrix},
\qquad
B_2=\begin{pmatrix}d&-a&0\\ e&-b&k\\ f&-k-c&0\end{pmatrix}.
$$
Since the determinant has a positive local minimum along both circles, the first derivative, $\operatorname{tr} B_j$, is zero. Thus $e=-a$ and $d=b$, and matrix multiplication gives
$$
\operatorname{tr}(B_1^2)+\operatorname{tr}(B_2^2)=4(a^2+b^2)-2k^2.
$$
The sum $C_1+C_2$ equals $-k(k+1)I$, since each entry of $A$ is a spherical harmonic of degree $k$ restricted to the sphere. At the normalized point the second derivative of the determinant in direction $j$ equals $\operatorname{tr}C_j+(\operatorname{tr}B_j)^2-\operatorname{tr}(B_j^2)$. The sum of the two second derivatives is therefore $-k^2-3k-4(a^2+b^2)<0$, contradicting the minimum. So there is a unit $x$ with singular Jacobian.

## The zero set through the singular point

Choose a nonzero output linear functional annihilating the image of $DP(x)$, and denote its composition with $P$ by $q$. Then $Dq(x)=0$ and $q(x)=0$ by homogeneity. Use the affine plane through $x$ perpendicular to $x$. If $q=0$, three different rays in this plane already give three branches through $x$. Otherwise expand $q(y+z x)$, with $y\perp x$, in powers of $z$. The highest power of $z$ having a nonzero coefficient has a homogeneous coefficient $Q(y)$ of degree $d\ge2$, because the terms of transverse degree zero and one vanish at $x$. The equation $\Delta q=0$ shows that this leading coefficient is harmonic in the two transverse variables. It is also the first nonzero homogeneous term of $q(x+y)$.

On the unit circle of the transverse plane write this coefficient as $g(\theta)$. The polar Laplacian gives $g''+d^2g=0$. Since $g$ is nonzero and $d\ge2$, it has at least three distinct simple zeros. The function $r^{-d}q(x+r\omega(\theta))$, with $\omega(\theta)$ the unit direction, extends smoothly to $r=0$ and equals $g(\theta)$ there. The implicit function theorem at three simple zeros gives three arcs on the zero set of $q$, starting at $x$ and disjoint away from $x$ for sufficiently small radii. Indeed each arc has a different limiting direction, and its distance from $x$ is its radius parameter.

## The projective obstruction

If $P$ is injective, $P(x)\ne0$. All three arcs map into the same output plane, and near $P(x)$ choose linear coordinates $(u,v)$ in that plane with $u>0$. The ratio $v/u$ is continuous and injective on the three arcs together: equality of ratios says their images differ by a positive multiple, which by homogeneity and injectivity makes the original points positive multiples. Since the original points lie in the affine plane $x\cdot z=1$, that multiple must be one.

A continuous injection of these three arcs into the real line is impossible. The other endpoints of two arcs must lie on the same side of the common starting value. The intermediate value theorem then gives a value attained at interior points of both arcs. This contradicts injectivity and completes the proof. [Original MathOverflow problem](https://mathoverflow.net/questions/195491)
