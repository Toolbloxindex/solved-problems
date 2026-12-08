## Result

Let $e_d(n)$ be the largest number of touching pairs among $n$ equal disks of diameter $d$ in the hyperbolic plane of curvature $-1$. Write $c(d)=\lim_{n\to\infty}e_d(n)/n$. Let $d(7)$ be the side length of the order-seven triangular tiling, and let $\bar d(6)$ be the diameter at which five equilateral triangles and a square fit around a vertex.

1. For every integer $n\ge1$, $e_{\bar d(6)}(n)\le(119/50)(n-1)$.
2. For every integer $n\ge1$ and every $d\in[0.621,0.662]$, $e_d(n)\le(23819/10000)(n-1)$.

Together with earlier work, these give $c(d)<c(d(7))=(7-\sqrt5)/2$ for every $d\ge0.621$ with $d\ne d(7)$.

## Source and scope

Ádám Sagmeister and Konrad J. Swanepoel asked whether the order-seven triangular tiling has strictly greater contact density than every other diameter. Their Theorem 2.7 proved strictness above $0.661138\ldots$ except possibly at $\bar d(6)=0.762173\ldots$. Their upper bound there was $2.39698265738619\ldots$. The new bounds settle that diameter and extend strictness down to $0.621$. The interval $0<d<0.621$ remains open here. [Conjecture 2.6 and Theorem 2.7](https://arxiv.org/pdf/2512.24832v1#page=4) · [Proposition 6.4 and Figure 1](https://arxiv.org/pdf/2512.24832v1)

## Proof

### Boundary area of an equilateral polygon

Use the upper half-plane with area form $dx\wedge dy/y^2$. For a positively oriented simple geodesic polygon $P$ of side length $d$, define
$$
 t=\tanh(d/2),\qquad L=2\arcsin t .
$$
For an oriented edge, let $f=\int dx/y$. Choose continuous lifts of its Euclidean tangent headings along the edge, and let $u$ be the average of the initial and final headings. Then its initial and final headings are $u+f/2$ and $u-f/2$, and
$$
 f=2\arcsin(t\cos u).
$$
Indeed, for a rightward edge use the parametrization $(a-R\sin s,R\cos s)$ at decreasing $s$ in $(-\pi/2,\pi/2)$. The tangent heading is $s$, with tangent vector proportional to $(\cos s,\sin s)$. Along the edge, $dx/y=-ds$. For the endpoint headings $u\pm f/2$, the Euclidean chord has length $2R\sin(f/2)$ and the product of the heights is $R^2(\cos^2u-\sin^2(f/2))$. Substitution in the upper half-plane distance formula gives $\sin(f/2)=t\cos u$. Reflection in a vertical line gives the leftward formula, with $f$ changing sign and $u$ replaced by $\pi-u$. A vertical edge has $f=0$.

Write $\delta=L-f$. Since the derivative of $\arcsin$ is at least one, $\delta\ge 2t(1-\cos u)\ge0$. At a corner of interior angle $\theta$, the outgoing initial heading minus the incoming final heading is $\pi-\theta$ modulo $2\pi$. For the adjacent edges with subscripts $-,+$, this yields
$$
 \pi-\theta-L\equiv u_+-u_- -(\delta_-+\delta_+)/2\pmod {2\pi}.
$$
Suppose the circular distance from $\pi-\theta-L$ to zero is at least $m$, with $0<\kappa<m<\pi$, and
$$
 4t\bigl(1-\cos((m-\kappa)/2)\bigr)>2\kappa .
$$
If $\delta_-+\delta_+<2\kappa$, the circular distance $h$ between $u_-$ and $u_+$ is bigger than $m-\kappa$. For representatives at distance $h\in[0,\pi]$, the addition formula gives $\cos u_-+\cos u_+\le 2\cos(h/2)$. The inequality for $\delta$ on each edge would then give $\delta_-+\delta_+>2\kappa$, a contradiction. Thus each such corner uses at least $2\kappa$ of the loss on its adjacent edges. Each edge occurs at most twice in this sum. Stokes' theorem gives $\operatorname{area}(P)=\sum f$, because $d(dx/y)=dx\wedge dy/y^2$. If $g$ corners satisfy the separation condition, then
$$
 \operatorname{area}(P)\le Lb-\kappa g
$$
for a polygon with $b$ sides. This argument also applies to reflex angles.

### Face counts and area

Draw the contact graph using geodesic segments between disk centers. Crossing interiors would force two centers to have distance less than $d$ by the strict triangle inequality applied to the nearer endpoint on each segment. Likewise an edge cannot contain a third vertex. It suffices to bound the number of edges in each 2-connected block by $x(n-1)$. A bridge also satisfies this inequality for $x>1$. The sum of $n_i-1$ over the blocks of each connected component equals the number of vertices of that component minus one.

For a 2-connected block of $n$ vertices with outer boundary of length $b$ edges, let $f_i$ count bounded $i$-gons, and put $N=n-1$ and $D=\sum_{i\ge4}(i-3)f_i$. Euler's formula gives $e=3N-b-D$. Write $I=n-b$, $\alpha$ for the angle of the equilateral triangle of side $d$, $\beta$ for the angle of the regular square of side $d$, and $A=\pi-3\alpha$. On our two diameter ranges, $6\alpha<2\pi<7\alpha$. Every interior vertex touches a nontriangular face. Of the boundary vertices, at most $\sum_{i\ge4}i f_i-I\le4D-I$ touch a bounded nontriangular face. Hence at least $n-4D$ boundary angles are sums of equilateral triangle angles, each of the form $j\alpha$ for $1\le j\le6$.

Charge one unit at each interior vertex. As in Sagmeister and Swanepoel's Claim 6.6, split the unit equally over incident faces of size at least five when any occur, and over quadrilaterals otherwise. A face of size $i\ge5$ receives at most $i\le3(i-3)$. A nonsquare quadrilateral receives at most three. To see the latter, the other two vertices are the two intersections of the circles of radius $d$ centered at the endpoints of either diagonal. Thus the quadrilateral is convex, the diagonals bisect its angles, and opposite angles are equal. Both diagonals lie inside the face and have length strictly greater than $d$. Every angle is greater than $\alpha$, by the cosine law and the strict diagonal distance inequality. Every half-angle is less than $\alpha$: it is a base angle of an isosceles triangle with legs $d$ and base a diagonal longer than $d$. For a base of length $z$, the cosine of the base angle is $\coth(d)\tanh(z/2)$, increasing in $z$. If a quadrilateral received more than three units, at least three vertices would give their full unit, since any fractional charge is at most one half. At each full-charge corner, all the other faces are triangles. Both angle values would therefore differ from $2\pi$ by integer multiples of $\alpha$. Their difference is less than $\alpha$, so they coincide and the quadrilateral is a square. Thus, if $Q$ is the number of bounded square faces,
$$
  I\le 4D,\qquad I\le3D+Q.
$$
On $[0.621,0.662]$, a square cannot receive a full unit. Indeed, there $4\alpha+\beta<2\pi<5\alpha+\beta$, so its other angles around that vertex cannot be a whole number of equilateral triangle angles. Hence on this interval $I\le3D$. Let $J$ count quadrilaterals with at least one full-charge corner. Every other quadrilateral receives at most two units, since a fractional corner charge is at most one half. Each face of size $i\ge5$ receives at most $i\le(5/2)(i-3)$. Thus $I\le(5/2)D+J/2$, or $J\ge2I-5D$. [Sagmeister and Swanepoel, Lemma 3.1 and Claim 6.6](https://arxiv.org/pdf/2512.24832v1)

By the hyperbolic Oler inequality in Sagmeister and Swanepoel's Lemma 3.3, a bounded $i$-gon has area at least $(i-2)A$. To apply it, triangulate the simple face using its own vertices. Every introduced diagonal has length at least $d$ by the disk packing condition, and the perimeter is $id$. Summation, using Euler's formula and counting incidences with edges, gives an area lower bound $(2N-b)A$. At $\bar d(6)$, set
$$
 S=2\pi-4\beta-2A=26\alpha-8\pi>0 .
$$
Each square contributes exactly $S$ more than its baseline $2A$, so the area there is at least $(2N-b)A+S(I-3D)$. The area lower bound is therefore $(2N-b)A+S(pI-rD)$ with $(p,r)=(1,3)$.

On $[0.621,0.662]$, a quadrilateral counted by $J$ has an angle $\gamma=2\pi-5\alpha$. Indeed, if the full-charge vertex has $j$ other faces, then $j\alpha+\gamma=2\pi$. The inequalities $\alpha<\gamma<2\alpha$ and $6\alpha<2\pi<7\alpha$ force $j=5$. The half-angle product in a right triangle formed by the diagonals gives $\tan(\gamma/2)\tan(\delta/2)=1/\cosh d$, where $\delta$ is the other angle. This follows by multiplying $\tan(\gamma/2)=\tanh a/\sinh b$ and $\tan(\delta/2)=\tanh b/\sinh a$ for the two legs $a,b$, since $\cosh a\cosh b=\cosh d$. The area excess is $6\alpha-2\gamma-2\delta$. The verification appendix of the paper checks that it is at least $S=0.038$ throughout the interval. We obtain the same area lower bound with $(p,r)=(2,5)$. [Sagmeister and Swanepoel, Lemmas 3.2 and 3.3](https://arxiv.org/pdf/2512.24832v1#page=5)

### Combining the inequalities

Use $m=0.45$ in both cases. The interval checks in the paper’s verification appendix give the corner separation and the strict inequality of Section 2 for $\kappa=0.015$ at $\bar d(6)$ and $\kappa=0.014$ on $[0.621,0.662]$. Set $q=4$ and $x=119/50$ in the first case, and $q=3$ and $x=23819/10000$ in the second. In both cases $I\le qD$.

Suppose $e>xN$. Put $u=b/N$, $v=D/N$. Then $v\le3-x-u$ and $1-u\le qv$, so
$$
 u\le u_* =\frac{3q-1-qx}{q-1}.
$$
The area bounds and $g\ge n-4D\ge N-4D$ imply
$$
 0\ge (2-u)A+(p(1-u)-rv)S-Lu+\kappa(1-4v).
$$
The right-hand side decreases in $v$, so substitute $v=3-x-u$. After substitution, its coefficient of $u$ is $-(A+L-(r-p)S-4\kappa)$, strictly negative by the interval checks. Substituting $u=u_*$ gives a positive lower bound, a contradiction. At $\bar d(6)$ the bound is greater than $0.00138$. On $[0.621,0.662]$ it is greater than $0.000021$. Both values of $x$ lie strictly below $(7-\sqrt5)/2$.

Finally Theorem 2.7 of Sagmeister and Swanepoel applies above $0.662$ except at $d(7)$ and $\bar d(6)$, with the latter covered by Theorem 1. [Sagmeister and Swanepoel, Theorem 2.7](https://arxiv.org/pdf/2512.24832v1#page=4)

## Verification

The fixed-point Python verifier checks the scalar inequalities on a bracket of the exceptional diameter and 400 closed intervals covering $[0.621,0.662]$. The certified margins are greater than 0.00138607 and 0.0000212743. An independent AI reviewer checked the geometric proof and reproduced the margins using different trigonometric reductions and 60-digit decimal intervals. Replay instructions and exact numerical inputs appear in the paper’s verification appendix and companion archive.

Claim status. Machine-reviewed written proof with independently reproduced interval checks. Human expert review and Lean verification are pending.

## References

- Ádám Sagmeister and Konrad J. Swanepoel, *Penny graphs in the hyperbolic plane*, Table 1, Conjecture 2.6, Theorems 2.1, 2.7 and 5.1, Lemmas 3.1–3.3, Proposition 6.4 and Claim 6.6. [Original arXiv paper](https://arxiv.org/abs/2512.24832v1)
- Lewis Bowen, *Circle packing in the hyperbolic plane*, 2000, paper 6, main theorem, pp. 2–3. [Original journal PDF](https://www.maia.ub.es/mpej/Vol/6/6.pdf#page=2)
- Károly Böröczky Jr., *Discrete point sets in the hyperbolic plane*, 2002, pp. 21–36. [Original article](https://doi.org/10.1556/SScMath.39.2002.1-2.2)

## Credits and license

Ádám Sagmeister and Konrad J. Swanepoel posed Conjecture 2.6. OpenAI Codex (GPT-6) developed and drafted the proof and wrote the checker. Gemini 4 Neon independently checked the argument and reproduced the numerical certificates. A further Codex session prepared the paper. Tomás Correia takes responsibility for the published content.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); Python code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
