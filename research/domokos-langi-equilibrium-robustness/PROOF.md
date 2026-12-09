# Exact downward robustness and strict local maximality of regular polygons with at least four sides, and the square comparison for four-stable parallelograms

The full downward robustness of a homogeneous planar convex body is the infimum of the fraction of its area that must be removed to leave an admissible convex body with fewer stable equilibria about its own centroid, where admissibility requires a piecewise smooth boundary and nondegenerate equilibria. We give an exact formula for this quantity for every regular polygon with at least four sides. Centroid-balanced circular cuts approach the infimum, and two first-moment inequalities give a matching lower bound over all admissible convex truncations. Every regular polygon in this range is a strict local maximizer among convex polygons with the same number of sides, up to similarity. The square has strictly greater full downward robustness than every nonsquare homogeneous parallelogram with four nondegenerate stable equilibria. These results give partial progress on Domokos and Lángi’s Conjecture 1 on global maximality.

## Introduction
A planar convex body can rest stably at a local minimum of the distance from its boundary to its center of mass. Truncation changes both the boundary and the center of mass of a homogeneous body. Domokos and Lángi separate the effects of these changes. With the reference point held fixed, the regular polygon maximizes downward external robustness for a prescribed stable count. With the boundary held fixed, the regular polygon also maximizes internal robustness. In their 2014 paper, Domokos and Lángi conjecture that for each integer \(n>2\) the supremum of full downward robustness among convex bodies with \(n\) stable equilibria equals the robustness of the regular \(n\)-gon. The reference point is the centroid of the retained body [Domokos and Lángi, Definition 1, Theorems 1 and 2, and §7.2, Conjecture 1](https://arxiv.org/pdf/1301.4031v1#page=17). The survey of Lángi and Várkonyi reviews the two fixed-component results and the moving-centroid definition [Lángi and Várkonyi, §3.3](https://arxiv.org/html/2407.19177v2#S3.SS3).

Write \(g(K)\) for the uniform centroid of a convex body \(K\), and let \(S(K)\) count the stable equilibria about \(g(K)\). We use piecewise smooth boundaries and nondegenerate equilibria as in Domokos and Lángi. In the plane the stable and unstable counts agree, so a strict decrease in \(S\) is equivalent to a strict decrease in the total equilibrium count. Define
\[
 \rho(K)=\inf\left\{\frac{|K\setminus C|}{|K|}: C\subseteq K\text{ is an admissible convex body and }S(C)<S(K)\right\}.
\]
Here admissibility excludes degenerate equilibria. The infimum accommodates limits that are degenerate, as discussed in the original paper [Domokos and Lángi, §7.2](https://arxiv.org/pdf/1301.4031v1#page=17).

**Theorem 1 (exact regular values).** For \(n\ge4\), set \(x=\pi/n\), and let \(r_n\in(1,21/20)\) be the unique root in this interval of
\[
 r_n-1=\frac{1-\cos(2x)}{6n}r_n^3.
\]
For the regular \(n\)-gon \(P_n\),
\[
 \rho(P_n)=\frac{\tan x-x}{n\tan x}\,r_n^2.
\]
In particular \(\rho(P_4)\) lies between \(0.05891920564593581\) and \(0.05891920564593582\).

**Theorem 2 (local maximality among polygons).** For each \(n\ge4\), there is a Hausdorff neighborhood of \(P_n\) in which every convex \(n\)-gon has \(n\) stable equilibria. Every such polygon that is nonsimilar to \(P_n\) has strictly smaller full downward robustness.

**Theorem 3 (parallelograms).** Every homogeneous nonsquare parallelogram with four nondegenerate stable equilibria about its centroid has strictly smaller full downward robustness than the square.

Domokos and Lángi’s Figure 6 records count changes for straight cuts of the square [Domokos and Lángi, Figure 6](https://arxiv.org/pdf/1301.4031v1#page=19). Their fixed-reference theorem and straight-cut analysis leave the infimum over arbitrary convex retained bodies open. Theorem 1 evaluates the regular reference bodies in Conjecture 1 for \(n\ge4\). Theorems 2 and 3 prove restricted comparisons in that conjecture. The global comparison with all convex bodies of the same stable count remains open here, as does the exact value for the equilateral triangle.

Section 2 computes the area and projected first moments of a rounded corner with unequal support distances. For Theorem 1 we balance the centroid of a symmetric cut, then use an alternating sequence of radial values to locate a compulsory removed cap in any successful truncation. Two moment tests bound the removed area. For Theorem 2 we balance a cap at every corner of a nearby polygon and compare their first-order area changes. Theorem 3 uses monotonicity of the cap and its moments at a corner whose outward normals turn by at most a right angle.

## Area and first moments of a corner cap

Take coordinates relative to a proposed circle center \(p\). At a polygon vertex let \(n_1=(1,0)\) and \(n_2=(c,s)=(\cos\alpha,\sin\alpha)\) be the consecutive outward normals, with \(0<\alpha<\pi\). Let \(a,b>0\) be the corresponding support distances from \(p\). Assume for now that \(a\ge b>ac\) and that the perpendicular feet \(a n_1,b n_2\) lie in their side interiors. The sector between the two normal rays in the polygon is the quadrilateral with vertices \(0,a n_1,V,b n_2\), where \(V=(a,(b-ac)/s)\). Its area is
\[
 T(a,b,\alpha)=\frac{2ab-c(a^2+b^2)}{2s}.
\]
The cap \(D\) is the region of this sector outside the disk of radius \(a\). Its boundary includes the arc from the tangency on side 1 to the point on side 2 at polar angle
\[
 \theta=\alpha-\arccos(b/a).
\]
The latter point has signed side coordinate \(-\sqrt{a^2-b^2}\) along the positive tangent \((-s,c)\) to side 2. The cap replaces the corner by an arc with outward normals between the two original side normals. The resulting boundary is simple, and its oriented tangent turns monotonically once around the circle. The tangent line at each smooth point supports the whole curve, since the derivative of the projection onto its outward normal is nonpositive up to the opposite tangent and nonnegative for the rest of the traversal. At a corner the same argument applies to normals between the two limiting normals. Thus the retained body is convex. This also covers \(a=b\), when the arc joins both sides tangentially.


Let \(W=|D|\) and \(I_j=\int_D n_j\cdot y\,dy\) in these coordinates. Define
\[
 t=\tan(\alpha/2),\qquad f=t-\alpha/2,\qquad H=\frac{t(1-c)}6.
\]
At \(a=b\), subtracting the circular sector from the quadrilateral gives \(W=f b^2\). The two triangles that make up the quadrilateral each have area \(b^2t/2\). Their centroid projections on \(n_1\) are \(2b/3\) and \((1+c)b/3\). The sector's moment on \(n_1\) is \(s b^3/3\). Subtraction, followed by reflection, gives
\[
 I_1(b,b)=I_2(b,b)=H b^3.
\]

With \(a>b\), put \(z=(b/a-c)/s=\sin\theta-(c/s)(1-\cos\theta)\) and \(L=(a-bc)/s-\sqrt{a^2-b^2}\). Increasing \(a\) at fixed \(b\) adds a strip along side 1 from height 0 to \(az\), and removes a strip along the arc of radius \(a\). Integrating the normal projections on these two moving boundary pieces gives
\[
 \begin{aligned}
 W_a&=a(z-\theta),\\
 (I_1)_a&=a^2(z-\sin\theta),\\
 (I_2)_a&=a^2\{cz+sz^2/2-c\sin\theta-s(1-\cos\theta)\}.
 \end{aligned}                                                    \tag{1}
\]
The integration endpoints move continuously, and their intersections have zero boundary length. In particular these formulas follow from the first variation of the strip integrals on each open branch and extend to \(a=b\) from \(a>b\). Increasing \(b\) at fixed \(a\) adds a strip of length \(L\) along side 2. Along that segment the projection on \(n_1\) decreases linearly from \(a\) with slope \(-s\). Thus
\[
 W_b=L,\qquad (I_1)_b=aL-sL^2/2,\qquad (I_2)_b=bL.                 \tag{2}
\]

When \(\alpha\le\pi/2\), all three derivatives in (1) are nonpositive. For the last derivative, regard the expression in braces as a function of \(\theta\). Its derivative is \((c+sz)(z'-1)\le0\) and it vanishes at \(\theta=0\). At \(\theta=\alpha\) the braces equal \(-s/2\), and \(z-\theta=t-\alpha\). The function \(t-\alpha\) decreases on \((0,\pi/2]\). It follows that
\[
 W_a\ge-a(\pi/2-1),\qquad (I_2)_a\ge-a^2s/2.                       \tag{3}
\]
At fixed \(b\), \(L\) is nonincreasing with \(a\) in the active range \(a c<b\), since \(1/s\le a/\sqrt{a^2-b^2}\). Thus \(0\le L\le bt\). The derivatives of both moments in (2) are nonnegative, since the strip is in the sector where both projections are nonnegative in this angle range. The cap can be extended by zero to \(b\le ac\) in formulas involving only acute normal wedges. Its area and moments vanish continuously at the endpoint \(b=ac\).

### From centroid balance to a successful cut

Put the original centroid at the origin and write \(h_1,h_2\) for its support distances to the two sides. If the proposed circle center is \(p\), then \(n_1\cdot p=h_1-a\) and \(n_2\cdot p=h_2-b\). The retained centroid \(q\) satisfies
\[
 (A-W)n_j\cdot(q-p)=A(a_j-h_j)-I_j,
 \qquad (a_1,a_2)=(a,b),                                           \tag{4}
\]
where \(A\) is the area of the original polygon. A zero of the right-hand side balances the cap at the retained centroid. The following perturbations apply when all original side feet at this balanced point lie in their side interiors.

If \(a>b\) and the Jacobian of the right-hand side in \((a,b)\) is invertible, vary \(p\) so that \(q-p\) points at an angle strictly between \(\theta\) and \(\alpha\), and tends to zero through such displacements. The inverse function theorem applies to (4), since its denominator \(A-W\) is positive and its numerator vanishes at the balanced point. The distance to \(q\) strictly decreases along side 1 toward the tangent point and along the full arc. Indeed its squared derivative on the arc, with respect to the polar angle, is \(-2a(q-p)\cdot(-\sin\psi,\cos\psi)\) at angle \(\psi\). At the side 2 intersection the derivative along side 2 stays negative by continuity from the balanced position, where its sign comes from the signed side coordinate \(-\sqrt{a^2-b^2}\). Hence side 1 and the arc contribute no stable equilibria, and side 2 retains its interior foot. Each other unchanged vertex remains a strict maximum, since its incident original side feet stay interior. The resulting polygon with a rounded corner has one fewer stable equilibrium, with all equilibria nondegenerate.

If \(a=b=r\) at balance, then \(h_1=h_2\). Increase the two support distances simultaneously above \(r\). If \(A-3H r^2>0\), (4) makes \(q-p\) a small positive displacement along the bisector of the two normals. The arc is tangent to both sides. The feet on the two original sides lie past the tangent points in the removed segments. The arc has one strict distance minimum on the bisector, with positive second derivative. The distance derivatives at the joins are nonzero. The other equilibria stay nondegenerate by the same side-foot argument. This again leaves one fewer stable equilibrium. In both cases the balanced cap area divided by \(A\) is an upper bound for \(\rho\) by taking the limit of the admissible cuts.

## Exact values for regular polygons

Normalize \(P_n\) to inradius 1. In this section \(\alpha=2\pi/n\), \(t,f,H\) have the meanings above, and \(A=nt\). Write \(r=r_n\). Since \(0<H/A\le1/24\), the function \(u-1-(H/A)u^3\) is strictly increasing on \([1,21/20]\) and has opposite signs at the two endpoints. Its zero is \(r\). For a corner take the circle center at support distances \(a=b=r\), on the inward bisector from the original centroid. Its displacement has norm \((r-1)/\cos(\pi/n)\), which is at most
\[
 \frac{\sqrt2}{3n}(21/20)^3 t^2<t,
\]
by \(1-c\le2t^2\) and \(t\le1\). It lies in the polygon, since its norm is also less than 1. Each original side of the regular polygon has half-length \(t\), so all side feet are interior. The equality \(A(r-1)=H r^3\) balances the cap, and \(A-3H r^2>0\). The symmetric perturbation above proves \(\rho(P_n)\le f r^2/A\).

For the reverse inequality let \(C\) be an admissible convex subset with fewer than \(n\) stable equilibria, let \(m=|P_n\setminus C|\) and let \(p=g(C)\). Suppose \(m<f r^2\). The circumradius is \(\sqrt{1+t^2}\le\sqrt2\), so the centroid identity gives \(|p|\le\sqrt2 m/(A-m)\). Since \(f/t=1-\arctan(t)/t\) increases with \(t\), \(m/A<(21/20)^2(1-\pi/4)/4<3/50\), and hence \(|p|<1/10\). Also \(f=\int_0^t x^2/(1+x^2)\,dx\le t^3/3\). This gives \(m/A<(21/20)^2t^2/(3n)<t^2/10\) and \(|p|<\sqrt2 t^2/9<t\). Consequently all the original side feet of \(p\) are interior.

The consecutive foot rays from \(p\) partition the polygon into the sectors of Section 2. If \(C\) met the open high-radius cap in every sector, the radial function of \(C\) about \(p\) would have a high value in each sector strictly above its values on both neighboring foot rays. Consecutive high values bound an interval containing a strictly lower value, so the radial function would have at least \(n\) local minima. A local distance minimum on a convex boundary is a stable equilibrium in the nondegenerate setting. At a smooth point its tangent is perpendicular to the radius and supports the body. A genuine convex corner cannot be a distance minimum, since the inward radius is in the interior cone and makes an acute angle with at least one outgoing side tangent, along which distance decreases. This is the sector argument of Domokos and Lángi [Domokos and Lángi, proof of Theorem 1](https://arxiv.org/pdf/1301.4031v1#page=6). Applied at the retained centroid, it forces the removal of one whole cap \(D\) up to its boundary.

Order the two support distances in the cap so that \(a\ge b\). They lie in \([9/10,11/10]\), and interior feet imply \(b>ac\). Write \(M=\max_{x\in P_n}(-n_2\cdot x)\), equal to 1 if \(n\) is even and to \(\sec(\pi/n)\le5/4\) if \(n\) is odd. Over \(P_n\), both \(1-n_1\cdot x\) and \(M+n_2\cdot x\) are nonnegative. Integrate each over \(P_n\setminus C\) in the original coordinates and bound it below by its integral over \(D\). The first moment of the removed set is \(-(A-m)p\), with \(n_1\cdot p=1-a\), \(n_2\cdot p=1-b\). After translating the cap integrals by \(p\), the two inequalities give
\[
 m\ge F(a,b)=W+\frac{A(a-1)-I_1}{a},\qquad
 m\ge G(a,b)=W+\frac{I_2-A(b-1)}{M+1-b}.                            \tag{5}
\]
At \((r,r)\), both right-hand sides equal \(fr^2\).

Here are the monotonicities needed to compare with \((r,r)\). By (1)–(3), writing \(d=M+1-b\),
\[
 \begin{aligned}
 F_a&=W_a+(A+I_1)/a^2-(I_1)_a/a,\\
 F_b&=sL^2/(2a)\in[0,11/20],\\
 G_a&=W_a+(I_2)_a/d\le0,\\
 (F+G)_a &\ge A/a^2-2a(\pi/2-1)-a^2/(2d)>0.
 \end{aligned}
\]
For the last inequality use \(A=n\tan(\pi/n)\ge\pi>3\), \(d\ge9/10\), \(a\le11/10\) and \(\pi<22/7\). It follows that \(F_a>0\). Also
\[
 d^2G_b=(M+1)dL+I_2-AM.
\]
We have \(L\le bt\) and \(I_2\le H b^3\le t/4\). When \(M=1\), \((M+1)(M+1-b)b=2(2-b)b\le2\), so the numerator is at most \(-7A/16\), with \(d\le11/10\). When \(M\le5/4\) and \(n\ge5\), \((M+1)(M+1-b)b\le(M+1)^3/4\le729/256\), so the numerator is at most \(-487A/1280\), with \(d\le27/20\). In either case \(G_b<-11/20\) using \(A>3\). Thus \((F+G)_b<0\). Continuity extends these comparisons to \(a=b\).

If \(a\le r\), increase \(b\) to \(a\), then increase both coordinates to \(r\). Throughout this path \(G\) cannot increase. If \(b\ge r\), decrease \(a\) to \(b\), then decrease both coordinates to \(r\). Throughout this path \(F\) cannot increase. In the remaining case move along the segment from \((r,r)\) to \((a,b)\), increasing \(a\) and decreasing \(b\). Along this segment \(F+G\) cannot decrease. All paths stay in the convex domain \(b\le a\), \(b>ac\), \(9/10\le a,b\le11/10\). In every case (5) gives \(m\ge fr^2\), a contradiction. This proves Theorem 1. The factor before \(r_n^2\) equals the external robustness of \(P_n\) in Domokos and Lángi's Theorem 1. By the cubic and the Taylor expansions of cosine and tangent,
\[
 \lim_{n\to\infty} n^3\rho(P_n)=\frac{\pi^2}3,
 \qquad
 \lim_{n\to\infty} n^6\bigl(\rho(P_n)-\rho^{\mathrm{ex}}(P_n,g(P_n))\bigr)
 =\frac{2\pi^4}9.
\]
Indeed \(r_n\to1\), \(n^3(r_n-1)\to\pi^2/3\), and \(n^3 f/A\to\pi^2/3\).

## Local maximality

Fix \(n\ge4\) and the notation \((\alpha,t,f,H,A,r)\) of Section 3. Normalize nearby polygons to area \(A\) and centroid zero. Denote the outward normals of consecutive sides by \(n_i\), their successive turns by \(\alpha_i\), and the side support distances by \(h_i\), with indices cyclic. Write
\[
 \epsilon=\max_i\{|h_i-1|,|\alpha_i-\alpha|\}.
\]
A convex \(n\)-gon sufficiently close in Hausdorff distance to \(P_n\) has one vertex near each vertex of \(P_n\), since each regular vertex is strictly exposed in some direction and there are exactly \(n\) vertices. Its side data therefore converge to those of \(P_n\). All original centroid feet are interior for nearby polygons. The area formula in Section 2 gives \(A=\sum_i T(h_i,h_{i+1},\alpha_i)\), where \(T_a=T_b=t\) at the regular data. The angles sum to \(2\pi\). Taylor expansion of this area identity gives
\[
 \sum_i(\alpha_i-\alpha)=0,qquad \sum_i(h_i-1)=O(\epsilon^2).       \tag{6}
\]

At each corner use the map \((a,b)\mapsto(h_i,h_{i+1})+(I_1,I_2)/A\) to balance its cap. When \(b>a\), interchange the two sides in the definition and restore the labels of the moments. At \((r,r,\alpha)\), the one-sided derivatives from \(a>b\) are
\[
 \begin{array}{c|cc}
 &\partial_a&\partial_b\\ \hline
 W&r(t-\alpha)& rt\\
 I_1&r^2(t-s)&r^2s/2\\
 I_2&-r^2s/2&r^2t .
 \end{array}                                                       \tag{7}
\]
The sum of the absolute entries in each moment row is bounded by \(3r^2/2<A\). The branch with \(b>a\) has the interchanged rows and columns. The derivatives extend continuously to the diagonal on each branch by (1) and (2). For \(\alpha_i\) close to \(\alpha\) the moment map divided by \(A\) is therefore a contraction on a sufficiently small closed square around \((r,r)\). A line segment in this square stays in one branch or crosses the diagonal once, so the one-sided bounds give a common Lipschitz bound less than 1. Continuity of the map at the regular data makes it a self-map of this square for sufficiently small \(\epsilon\). This proves existence and uniqueness of a balanced cap there. The fixed point differs from \((r,r)\) by \(O(\epsilon)\), by the contraction bound and the differentiability of the diagonal formulas in \(\alpha_i\).

The original side feet at the balanced center lie in their side interiors for small \(\epsilon\), by continuity from the regular cap. At unequal distances, the Jacobian in (4) is invertible by the derivative norm bound. At equal distances the condition \(A-3H(\alpha_i)a^2>0\) holds by continuity. The perturbations in Section 2 show that each balanced cap gives an admissible limiting upper bound, even when \(\alpha_i\) is slightly larger than \(\pi/2\).

Let \(u=(a+b)/2-r\), \(v=(a-b)/2\) at a balanced cap, and put \(\delta=\alpha_i-\alpha\). Set \(\gamma=1-3H r^2/A>0\). The diagonal formulas and (7) yield the expansions
\[
 \begin{aligned}
 W-fr^2&=2fr u-r\alpha|v|+r^2 f'(\alpha)\delta+o(\epsilon),\\
 (I_1+I_2)/2-Hr^3&=3Hr^2 u-r^2 s|v|+r^3 H'(\alpha)\delta+o(\epsilon),\\
 (I_1-I_2)/2&=3Hr^2 v+o(\epsilon).
 \end{aligned}                                                     \tag{8}
\]
To see the uniform remainder across the two branches, first expand the diagonal expressions at \((r,r,\alpha)\). Then vary the difference of the distances from zero to \(2v\) and use the continuous one-sided derivatives. Substituting (8) in the two balance equations gives
\[
 \gamma v=(h_i-h_{i+1})/2+o(\epsilon),\qquad
 \gamma u=(h_i+h_{i+1}-2)/2-(r^2s/A)|v|+(r^3 H'(\alpha)/A)\delta+o(\epsilon).
\]
Consequently the balanced cap area at corner \(i\) changes by
\[
 C_0\frac{h_i+h_{i+1}-2}{2}+D_0(\alpha_i-\alpha)
 -E_0\frac{|h_i-h_{i+1}|}{2}+o(\epsilon),                           \tag{9}
\]
where
\[
 C_0=\frac{2fr}{\gamma},\qquad D_0=r^2 f'(\alpha)+\frac{C_0r^3H'(\alpha)}A,
 \qquad E_0=\frac{r\alpha+C_0r^2s/A}{\gamma}.
\]
All three are positive, since \(f'(\alpha)=t^2/2>0\) and \(H'(\alpha)>0\).

Consider the leading expressions in (9) on variations whose support differences from 1 sum to zero and whose angle differences from \(\alpha\) also sum to zero. If all those expressions are nonnegative, their sum forces every consecutive support difference to vanish. The vanishing support sum then forces each support variation to be zero. The remaining expressions are \(D_0\) times the angle variations, so all of those vanish too. On the compact unit sphere of this subspace for the maximum norm, the minimum of the expressions is therefore bounded above by a strictly negative constant. By (6), replacing the support variations by their zero-sum parts changes (9) by \(O(\epsilon^2)\). Thus whenever \(\epsilon>0\) is sufficiently small, some balanced cap has area strictly less than \(fr^2\). If \(\epsilon=0\), the side normals and support distances determine a regular polygon. This proves Theorem 2.

## The comparison for parallelograms

Put the parallelogram centroid at zero and normalize its shorter support distance to 1. Choose consecutive normals \(n_1,n_2\) across a corner with \(0<\alpha\le\pi/2\), with support distances \(\lambda\ge1\) and 1 respectively. A reflection can place the larger distance first. The area is \(A=4\lambda/s\). The hypothesis of four stable equilibria implies \(\lambda c<1\), since the foot \(\lambda n_1\) lies inside its side. As above set \(f=t-\alpha/2\) and \(H=t(1-c)/6\). Let \(B\in(1,21/20)\) solve \(A(B-1)=HB^3\), using \(0<H/A\le1/24\). The ratio on the left of the defining equation \((B-1)/B^3=H/A\) is strictly increasing on this interval, so \(B\le r_4\).

If \(\lambda>1\), for each \(b\in[1,B]\) solve \(A(a-\lambda)=I_1(a,b)\) on \(a\ge b\). Use the zero extension of the cap through \(a c\ge b\) when necessary. The left side minus the right is strictly increasing in \(a\) by (1). At \(a=b\) it is negative because \(A(b-1)\le Hb^3\) and \(\lambda>1\). It tends to infinity by \(I_1(a,b)\le Hb^3\). The solution \(a(b)>b\) is continuous by strict monotonicity and continuity of the equation. At \(b=1\) the cap for \(a(1)\) is positive, since if it vanished then \(a(1)=\lambda\), and \(\lambda c<1\). Thus \(A(b-1)-I_2(a(b),b)\) is negative at 1. It is nonnegative at \(B\), since \(I_2(a(B),B)\le H B^3\) by (1). The intermediate value theorem gives simultaneous balance. The cap there is positive, since a zero cap would force the uncut distances \((\lambda,1)\). The determinant of the Jacobian in (4) is
\[
 (A-(I_1)_a)(A-(I_2)_b)-(I_1)_b(I_2)_a>0
\]
by (1) and (2), and \((I_2)_b=bL\le b^2t<A\). If \(\lambda=1\), use the symmetric solution \(a=b=B\), with \(A-3HB^2>0\).

We check that the cap is within the parallelogram and the side feet are interior at balance. Write \(e_1=a-\lambda\) and \(e_2=b-1\). Each is in \([0,B-1]\) by \(0\le I_j(a,b)\le H b^3\). The center is interior, with opposite support distances \(a'=\lambda-e_1\), \(b'=1-e_2\). The sector at the chosen corner has nonnegative projections on both chosen normals, so neither of the opposite sides intersects the sector. The two feet at this corner are in their side interiors, since \(b>ac\) and \(a>bc\). The cap mass satisfies
\[
 W/A\le fb^2/A\le (1-\pi/4)(21/20)^2/4<3/50.
\]
The remaining constraints for the feet are \(b'>ca'\) and \(a'>cb'\), since the pairs of normals at the other two corners have nonpositive scalar product. For the first constraint set \(\Delta=b-ca=sa z>0\). Throughout the cap the height in the \((n_1,(0,1))\) coordinates is at most \(a\sin\theta\), since both side segments and the intervening arc stay below the height of the arc endpoint. Also
\[
 z=\sin\theta\bigl(1-(c/s)\tan(\theta/2)\bigr)\ge\frac{\sin\theta}{1+c},
\]
since \(\theta\le\alpha\) and \(t=s/(1+c)\). Therefore \(I_2-cI_1\le (1+c) W\Delta\). It follows that
\[
 b'-ca'=\Delta-2(e_2-ce_1)\ge \Delta\bigl(1-2(1+c)W/A\bigr)>0.
\]
For the second constraint, every cap point \(y\) has \(n_2\cdot y\ge c n_1\cdot y\) and \(n_1\cdot y\le a\), so \((n_1-c n_2)\cdot y\le a s^2\le (1+c)(a-cb)\). The identical moment inequality yields \(a'-cb'>0\). This establishes all the side-foot conditions for the perturbations in Section 2.

The resulting admissible cuts prove
\[
 \rho(K)\le \frac{W}{A}\le\frac{f B^2}{A}
 \le\frac{(1-\pi/4)r_4^2}{4}.
\]
If the parallelogram is nonsquare, then \(A=4\lambda/s>4\), and the last bound is strict. Theorem 1 identifies equality at the square. This proves Theorem 3.

## Verification

Written proofs with independent AI mathematical review and exact rational checks of scalar inequalities. Human expert review and Lean formalization remain pending. Conjecture 1 remains open here for general convex bodies, including arbitrary four-stable quadrilaterals. The exact equilateral-triangle value and the three-dimensional Conjectures 3 and 4 also remain open in this work.

OpenAI Codex (GPT-6, serving variant unreported) developed the proofs, code and draft under human research direction on 9 December 2026. A separate Codex session reviewed the proofs and wrote an independent checker. Codex prepared the publication edition. The author takes responsibility for the content as published.

The proof of Theorem 1 in Domokos and Lángi supplies the alternating-radius argument. We apply it at the retained centroid and combine it with two projected moments. The same moment equations balance the cuts for the two comparison theorems. An earlier private calculation in this work dated 9 December 2026 obtained the exact square value and the rectangle comparison. Sections 3 and 5 give proofs that include them.

The rational replays use Python 3.14.4 and its standard library on an Intel Core i5-10400. The exact checks use a rational bracket for the parameter in the defining cubic and alternating-series bounds for pi. The square robustness lies strictly between 0.05891920564593581 and 0.05891920564593582. The three scalar derivative checks in Section 3 reduce to the positive rational margins \(83849/152460\), \(647/1210\) and \(1483/19440\). A separate checker uses Cartesian triangle and circular-segment formulas and a different arctangent identity. It independently encloses the square value and checks the same three bounds. Floating-point comparisons of cap moments, deformed polygons and parallelogram cuts are diagnostic. The proofs of the geometric claims are given in the text.

From the extracted replay archive, run the following commands. The manifest checks the scripts and their saved text outputs, and the archive digest and DOI appear in Data and code availability.

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -I -B code/verify_stage2.py
nice -n 10 python3 -I -B code/verify_square.py
nice -n 10 python3 -I -B independent/check.py
```

## References

- Gábor Domokos and Zsolt Lángi, *The robustness of equilibria on convex solids*, Mathematika 60 (2014), 237–256. [Definition 1](https://arxiv.org/pdf/1301.4031v1#page=4), [Proof of Theorem 1](https://arxiv.org/pdf/1301.4031v1#page=6), [Conjecture 1](https://arxiv.org/pdf/1301.4031v1#page=17).
- Zsolt Lángi and Péter L. Várkonyi, *Centroids and equilibrium points of convex bodies*, revised 2025. [§3.3](https://arxiv.org/html/2407.19177v2#S3.SS3).
