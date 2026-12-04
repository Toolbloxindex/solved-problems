# No regular polygon with more than four sides can be inscribed in a regular polygon with a coprime side count

## Source and exact scope

The problem asks whether a regular $m$-gon with $m>4$ can be inscribed in a regular $n$-gon when $m$ and $n$ are coprime. It also asks whether inscriptions are possible beyond the listed cases $m\in\{3,4\}$ and $m\mid 2n$. The problem previously appeared as P220 of *The Playground* in *Math Horizons*, vol. 16, no. 1, September 2008. The catalogue credits Glen Whitney for the problem. [MathOverflow problem 467544](https://mathoverflow.net/questions/467544)

Statement from LeftToSolve's open-math-agents repository (commit 7f5e0bbdd1037c502ba75c1568f45719830447b6).

The plane is $\mathbb C$. For an integer $k\ge 3$, a center $c\in\mathbb C$, and $w\in\mathbb C\setminus\{0\}$, let $P_k(c,w)$ be the convex hull of the vertices $c+w\exp(2\pi i j/k)$ for $0\le j<k$. The factor $w$ sets the scale and rotation. The source requires containment and contact of every inner vertex with an outer edge, including its endpoints. Lean expresses edge contact by membership in the frontier of the outer hull, which is the union of its closed edges.

If a regular polygon with at least five sides fits inside a regular polygon with at least three sides and every inner vertex touches the outer boundary, the two side counts must share a divisor greater than one. This applies to every choice of centers, sizes, and rotations. It fully answers the first question. The second question still requires deciding whether any noncoprime pair with $m>4$ and $m\nmid 2n$ admits an inscription.

**Theorem.** For all $m,n\in\mathbb N$ with $m>4$, $n\ge 3$, and $\gcd(m,n)=1$, there do not exist $c,w,c',w'\in\mathbb C$ with $w\ne 0$ and $w'\ne 0$ such that
$$
P_m(c',w')\subseteq P_n(c,w)
\quad\text{and}\quad
\forall j\in\{0,\ldots,m-1\},\qquad
c'+w'\exp(2\pi i j/m)\in\partial P_n(c,w).
$$
Here $\partial$ denotes the topological frontier.

## Proof

### Normalize the outer polygon and choose supporting edges

Suppose such an inscription exists. The map $z\mapsto c+wz$ is an invertible real affine map and a homeomorphism, so it carries convex hulls to convex hulls and frontiers to frontiers. In its inverse coordinates, let
$$
s=\exp(2\pi i/n),\qquad t=\exp(2\pi i/m),\qquad
C=(c'-c)/w,\qquad W=w'/w.
$$
The normalized outer hull $Q$ has vertices $s^k$ for $0\le k<n$, and the inner vertices $p_j=C+Wt^j$ lie in $Q\cap\partial Q$. We have $W\ne 0$. The exponential roots $s,t$ have orders $n,m$, respectively, by the primitive-root formula for $\exp(2\pi i/k)$. In particular $p_j$ is periodic modulo $m$, so containment holds for every nonnegative index.

Put $a=\pi/n$ and $r=\cos a$. Since $n\ge 3$, we have $0<a<\pi/2$ and $r>0$. For $0\le k<n$, set $U_k=\exp(ia)s^k$ and $L_k(z)=\operatorname{Re}(\overline{U_k}z)$. At any vertex $s^j$, the projection is $\cos((2d-1)a)$, where $d$ is the residue of $j-k$ modulo $n$ in $\{0,\ldots,n-1\}$. For $d=0,1$ the projection is $r$. For $2\le d<n$ the angle lies strictly between $a$ and $2\pi-a$. Replacing any angle $x>\pi$ by $2\pi-x$ preserves the cosine. Strict decrease of cosine on $[0,\pi]$ now gives projection less than $r$ for those vertices. By real linearity, $L_k(z)\le r$ on $Q$.

Conversely, suppose $z$ satisfies all these inequalities. The origin belongs to $Q$ because it is the average of the vertices, whose sum is zero by the geometric series formula for $s\ne 1$ and $s^n=1$. Write $z=|z|\exp(ix)$ with $0\le x<2\pi$, choosing any such angle for $z=0$. Take $k=\lfloor x/(2a)\rfloor$, which lies between $0$ and $n-1$, and put $q=s^{-k}z$. The angle $y=x-2ak$ lies in $[0,2a]$. We have $\operatorname{Im}s=\sin(2a)>0$, $\operatorname{Im}q=|z|\sin y\ge 0$, and $\operatorname{Im}(\overline s q)=|z|\sin(y-2a)\le 0$. Write $q=\alpha+\beta s$ with real coefficients by taking $\beta=\operatorname{Im}q/\operatorname{Im}s$ and $\alpha=\operatorname{Re}q-\beta\operatorname{Re}s$. Then $\beta\ge 0$, and $\operatorname{Im}(\overline s q)=-\alpha\operatorname{Im}s$ gives $\alpha\ge 0$. The inequality for $k$ now reads $(\alpha+\beta)r\le r$. Thus $z$ is the convex combination of $0,s^k,s^{k+1}$ with weights $1-\alpha-\beta,\alpha,\beta$, and belongs to $Q$.

The convex hull of finitely many points is compact, so every frontier point of $Q$ lies in $Q$. If all the inequalities were strict at such a point, the intersection of the finitely many strict half-planes would give an open neighborhood contained in $Q$. Thus each frontier point satisfies $L_k(z)=r$ for some $k$. The intersection of $Q$ with that supporting line is the closed edge from $s^k$ to $s^{k+1}$, since a convex combination attaining equality can use only the two vertices whose projection is $r$. Each point $z$ of this edge is on the frontier, since $z+\varepsilon U_k$ has projection $r+\varepsilon$ and lies outside $Q$ for every $\varepsilon>0$. For each inner vertex $p_j$, choose an edge index $k_j$ with $L_{k_j}(p_j)=r$.

### Reverse the inner root in the contact equations

Write $u_j=U_{k_j}$ for the unit normal chosen at $p_j$. Doubling the real-part equation and multiplying by $u_j$ gives
$$
p_j+u_j^2\overline{p_j}=2ru_j.
$$
The definitions give $u_j^2=s^{2k_j+1}$ and $2ru_j=(1+s)s^{k_j}$, the latter from $2\cos a=\exp(ia)+\exp(-ia)$. Since $\overline t=t^{-1}$, the contact equations become
$$
C+t^jW+s^{2k_j+1}\overline C
  +s^{2k_j+1}(t^{-1})^j\overline W=(1+s)s^{k_j},
\qquad 0\le j<m.
$$

All coefficients and right-hand sides lie in $K=\mathbb Q(\zeta)$, with $\zeta=\exp(2\pi i/(mn))$, since $t=\zeta^n$ and $s=\zeta^m$. Coprimality gives, by the Chinese remainder theorem, a nonnegative integer $h$ with $h\equiv -1\pmod m$ and $h\equiv 1\pmod n$. These congruences make $h$ coprime to both $m$ and $n$, hence to $mn$. The cyclotomic automorphism theorem over $\mathbb Q$, using irreducibility of the $mn$-th cyclotomic polynomial, gives an automorphism $\sigma$ of $K$ raising its distinguished primitive $mn$-th root to the $h$-th power. Every $mn$-th root in $K$ is a power of that primitive root, so $\sigma(\zeta)=\zeta^h$. In particular, $\sigma(s)=s$ and $\sigma(t)=t^{-1}$.

Treat $C,W,\overline C,\overline W$ as four unknowns in a linear system. The inclusion of $K$ into $\mathbb C$ has a $K$-linear left inverse $L\colon\mathbb C\to K$. For example, extend $\{1\}$ to a $K$-basis of $\mathbb C$ and take the coefficient of $1$. Applying $L$ to the equations fixes the right-hand sides and takes each unknown to $K$ while preserving its coefficients. Applying $\sigma$ to the resulting equations gives a solution $E,G,H,J$ of the system with $t$ inverted. Using the normal identities again gives
$$
E+G(t^{-1})^j+u_j^2(H+Jt^j)=2ru_j
\qquad (0\le j<m).
$$
Multiply by $\overline{u_j}$ and take real parts. The term $u_j(H+Jt^j)$ has the same real part as its conjugate. Consequently, with $A=(E+\overline H)/2$ and $B=(G+\overline J)/2$, we obtain
$$
\operatorname{Re}\bigl(\overline{u_j}(A+B(t^{-1})^j)\bigr)=r
\qquad (0\le j<m).
$$

### Bound the deviation of each normal

Let $v=W/|W|$ and $e_j=\overline{u_j}vt^j$, so $|e_j|=1$. The vertices adjacent to $p_j$ can be indexed by $j+1$ and $j+m-1$, since $t^{m-1}=t^{-1}$. Their differences from $p_j$ are $Wt^j(t-1)$ and $Wt^j(t^{-1}-1)$. Both adjacent vertices lie in the supporting half-plane chosen at $p_j$, while $p_j$ lies on its line. Subtract the projection of $p_j$ and divide by $|W|>0$ to get
$$
\operatorname{Re}(e_j(t-1))\le 0,qquad
\operatorname{Re}(e_j(t^{-1}-1))\le 0.
$$
Set $b=\pi/m$ and write $e_j=x+iy$. Since $t=\exp(2ib)$ and $0<b<\pi/2$, the double-angle formulas let us divide these inequalities by $-2\sin b$ to get $x\sin b+y\cos b\ge 0$ and $x\sin b-y\cos b\ge 0$. Their sum gives $x\ge 0$. Their product is $x^2-\cos^2 b$ because $x^2+y^2=1$, so $x\ge\cos b$. As $m\ge 5$, cosine monotonicity on $[0,\pi]$ gives
$$
x\ge \cos(\pi/5)=\frac{1+\sqrt 5}{4}>\frac34.
$$
Mathlib supplies the cosine identity as `Real.cos_pi_div_five`, and $\sqrt 5>2$ because $5>4$. Thus $|e_j-1|^2=2-2x\le 1/2$.

### Sum the squared errors

Let $\tau=t^{-1}$, also of order $m$, and put
$$
z_j=(\overline v A)\tau^j+(\overline v B)(\tau^2)^j.
$$
Since $v\overline v=1$ and $t^j\tau^j=1$, we have $e_jz_j=\overline{u_j}(A+B\tau^j)$. The reversed contact equation therefore gives $\operatorname{Re}(e_j z_j)=r$. It follows that
$$
(r-\operatorname{Re}z_j)^2
=\bigl(\operatorname{Re}((e_j-1)z_j)\bigr)^2
\le |e_j-1|^2|z_j|^2
\le |z_j|^2/2.
$$
The first inequality uses the squared imaginary part of a complex number being nonnegative.

For each $\ell\in\{1,2,3,4\}$, the geometric sum $\sum_{j=0}^{m-1}(\tau^\ell)^j$ vanishes because $(\tau^\ell)^m=1$ and $\tau^\ell\ne 1$ by $0<\ell<m$. The sum of the $z_j$ vanishes using exponents $1,2$. On squaring $z_j$, the three terms have exponents $2,3,4$, so the sum of the $z_j^2$ vanishes as well. For each $j$ the identity
$$
(r-\operatorname{Re}z_j)^2-|z_j|^2/2
=r^2-2r\operatorname{Re}z_j+\tfrac12\operatorname{Re}(z_j^2)
$$
follows by expanding in real and imaginary parts. The left-hand side is nonpositive at each index, but the right-hand sides sum to $mr^2>0$. This contradiction proves the theorem.

Lean checks that each of the four exponents $1,2,3,4$ is nonzero and at most $4$, and verifies $1\ne 0$ for the vertex average. For the sector index $k$ chosen in the half-plane argument, Lean checks the three indices $0,1,2$ of the convex combination. The respective weights $1-\alpha-\beta,\alpha,\beta$ are nonnegative and the respective points $0,s^k,s^{k+1}$ belong to $Q$.

## Lean statements

- `OMA.S_mo_467544.vertex` defines the exponential vertex formula. `OMA.S_mo_467544.polygon` takes the real convex hull of those vertices. `OMA.S_mo_467544.main` states the nonexistence theorem for the given bounds and coprimality hypothesis. [Lean statement](statement.lean)
- `MO467544.normalized` transports vertex containment and frontier membership to the unit outer hull. `MO467544.hull_le_normal` and `MO467544.hull_of_le_normals` give the two directions of its half-plane characterization. `MO467544.frontier_normal` supplies an active supporting line.
- `MO467544.normal_relations`, `MO467544.reflect_equation`, and `MO467544.unreflect_equation` give the normal identities and the conversions between real contact equations and complex linear equations. `MO467544.reverse_system` gives a solution with the inner root inverted and the outer coefficients fixed.
- `MO467544.norm_cone` bounds the real part of a unit direction from the two adjacent-side inequalities. `MO467544.close_normal` uses that estimate to bound the squared deviation by $1/2$. The private lemmas `mo467_sum_pow` and `mo467_fourier` give the geometric-sum vanishing and the final two-frequency contradiction.
- `OMA.solution` proves the type of `OMA.S_mo_467544.main`. [Lean proof](proof.lean)
