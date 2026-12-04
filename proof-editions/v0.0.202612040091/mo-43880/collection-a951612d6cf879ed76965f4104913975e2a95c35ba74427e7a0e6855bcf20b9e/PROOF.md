# A counterexample to bounded convex biholomorphic realization of unbounded Kobayashi-hyperbolic convex domains in complex dimension two

## Source and exact scope

Speedy’s 2010 MathOverflow problem asks whether, in complex dimension greater than one, every unbounded Kobayashi-hyperbolic convex domain is biholomorphic to a bounded convex domain. The question cites the Riemann mapping theorem for dimension one. [MathOverflow problem](https://mathoverflow.net/questions/43880)

Andrew Zimmer had already answered the problem in the negative. Corollary 1.2 of *Kobayashi hyperbolic convex domains not biholomorphic to bounded convex domains* gives counterexamples using tubes over bounded strongly convex real domains. [Zimmer’s paper](https://arxiv.org/abs/2006.07939)

Statement credited to @DanielSiwecki in the upstream repository at commit `f1ed72bf6de0ad647955bde740bfd5f03774a60e`.

The tube over the open real unit disk gives a counterexample in complex dimension two. It is open and convex, and it extends without bound along the imaginary plane. The tube contains no complex affine line and admits no biholomorphism onto a bounded convex domain in the same dimension. This one domain answers the source’s universal question in the negative.

Lean takes a convex domain to be a nonempty open set that is convex over the real scalars. It expresses Kobayashi hyperbolicity by the absence of a complex affine line, an equivalent condition for convex domains by Barth’s theorem (*Convex domains and Kobayashi hyperbolicity*, 1980). Lean represents a biholomorphism by two ambient functions with holomorphicity, range and inverse conditions imposed on their respective domains.

**Counterexample.** There exist a natural number $n>1$ and a nonempty open real-convex set $D\subset\mathbb C^n$ that is unbounded and satisfies

$$
\forall a,v\in\mathbb C^n,\qquad
\bigl(a+\lambda v\in D\text{ for every }\lambda\in\mathbb C\bigr)
\ \Longrightarrow\ v=0.
$$

For every nonempty bounded open real-convex set $E\subset\mathbb C^n$, there are no holomorphic maps $F\colon D\to E$ and $G\colon E\to D$ with $G\circ F=\mathrm{id}_D$ and $F\circ G=\mathrm{id}_E$. The proof takes $n=2$ and uses the tube

$$
D=\{z=(z_0,z_1)\in\mathbb C^2:(\operatorname{Re}z_0)^2+(\operatorname{Re}z_1)^2<1\}.
$$

## Proof

### The tube and its strip sections

The defining inequality holds at zero, and continuity of its left side gives openness. For nonnegative real weights $\alpha,\beta$ with $\alpha+\beta=1$, apply the following identity to each real coordinate of a convex combination.

$$
(\alpha u+\beta v)^2=\alpha u^2+\beta v^2-\alpha\beta(u-v)^2
$$

Summing the coordinate inequalities bounds the squared length of the real part by a weighted average that is strictly less than $1$ when both points lie in $D$. Convexity also gives path connectedness. Every purely imaginary vector belongs to $D$. Use the maximum of the two coordinate norms on $\mathbb C^2$. If $R$ bounded this norm on $D$, the vector $(i(R+1),i(R+1))$ would have norm $|R+1|>R$, a contradiction.

Each real coordinate of a point in $D$ has square less than $1$, so in particular it is less than $1$. Suppose $a+\lambda v\in D$ for every complex $\lambda$. For any coordinate $j$ and complex $\eta$, if $\operatorname{Re}(\eta v_j)\ne0$, taking

$$
\lambda=\eta\frac{2-\operatorname{Re}a_j}{\operatorname{Re}(\eta v_j)}
$$

makes the real part of coordinate $j$ equal to $2$. Thus $\operatorname{Re}(\eta v_j)=0$ for all $\eta$. The choices $1$ and $i$ give $v_j=0$.

Write $S=\{\zeta\in\mathbb C:|\operatorname{Re}\zeta|<1\}$ and $c=\pi/2$. For a real unit vector $u=(a,b)$ let $P_u(z)=az_0+bz_1$. This complex-linear map sends $D$ into $S$, because for real $r,s$,

$$
(ar+bs)^2+(as-br)^2=r^2+s^2.
$$

For every $X=(x,y)\in\mathbb R^2$, the complex-affine map $\zeta\mapsto iX+\zeta u$ sends $S$ into $D$, since its real part has squared length $(\operatorname{Re}\zeta)^2$. Also $P_u(\zeta u)=\zeta$.

### A strip estimate from the Schwarz lemma

Let $f$ be holomorphic on $S$ with positive real part, and let $L\ge0$. We show that

$$
\operatorname{Re} f(iL)\le e^{cL}\operatorname{Re} f(0).
$$

For $|w|<1$, put $B(w)=(1+w)/(1-w)$ and $\phi(w)=(i/c)\log B(w)$, using the principal complex logarithm. The denominator is nonzero and

$$
\operatorname{Re}B(w)=\frac{1-|w|^2}{|1-w|^2}>0.
$$

Thus the logarithm is holomorphic at $B(w)$, and $|\arg B(w)|<\pi/2$ gives $|\operatorname{Re}\phi(w)|<1$. Also $\phi(0)=0$. With $A=e^{cL}$ and $r=(A-1)/(A+1)$, one has $0\le r<1$, $B(r)=A$, and $\phi(r)=iL$.

Set $a_0=\operatorname{Re} f(0)>0$ and $g(w)=f(\phi(w))-i\operatorname{Im} f(0)$. Then $g$ is holomorphic on the unit disk with positive real part and $g(0)=a_0$. For any $z$ with positive real part, $z+a_0\ne0$ and

$$
|z+a_0|^2-|z-a_0|^2=4a_0\operatorname{Re}z>0.
$$

Consequently $k(w)=(g(w)-a_0)/(g(w)+a_0)$ is a holomorphic map of the disk into itself fixing zero. The Schwarz lemma bounds $|k(r)|$ by $r$. Writing $g(r)=s+iv$ with $s>0$ and squaring gives

$$
(s-a_0)^2+(1-r^2)v^2\le r^2(s+a_0)^2.
$$

Since $1-r^2\ge0$ and $r(s+a_0)\ge0$, we get $s-a_0\le r(s+a_0)$. Substituting $r$ yields $s\le A a_0$, the asserted estimate.

### A left inverse on a strip determines the imaginary plane

First let $H$ be holomorphic on $D$ with positive real part and assume $H(itu)=e^{ct}$ for every real $t$, where $u=(a,b)$ is a real unit vector. For $X=(x,y)\in\mathbb R^2$ set $d=ax+by$. We claim that $\operatorname{Re}H(iX)\ge e^{cd}$. Otherwise $b_0=c^{-1}\log(\operatorname{Re}H(iX))<d$. Choose a real number $t$ greater than $b_0$, $d$, and

$$
\frac{x^2+y^2-b_0^2}{2(d-b_0)}.
$$

The vector $tu-X$ is nonzero because its dot product with $u$ is $t-d>0$. Let $L=|tu-X|$ be its Euclidean length. The holomorphic strip section $\zeta\mapsto iX+\zeta(tu-X)/L$ joins $iX$ at $0$ to $itu$ at $iL$. Composing with $H$ gives a function with positive real part on $S$, so the strip estimate gives $e^{ct}\le e^{cL+cb_0}$ and hence $t-b_0\le L$. Squaring is valid since $t>b_0$. Using $L^2=t^2-2td+x^2+y^2$ gives $2t(d-b_0)\le x^2+y^2-b_0^2$, contrary to the choice of $t$.

Now suppose $h\colon D\to S$ is holomorphic and $h(\zeta u)=\zeta$ for all $\zeta\in S$. Both $e^{-ich}$ and $e^{ich}$ have positive real part, since $|c\operatorname{Re}h|<\pi/2$. The former has values $e^{ct}$ at $itu$, and the latter has values $e^{ct}$ at $it(-u)$. Apply the preceding bound in directions $u$ and $-u$, respectively. With $w=h(iX)$ this gives

$$
e^{cd}\le e^{c\operatorname{Im}w}\cos(c\operatorname{Re}w),
\qquad
e^{-cd}\le e^{-c\operatorname{Im}w}\cos(c\operatorname{Re}w).
$$

Using $\cos\le1$ and monotonicity of the exponential in both inequalities yields $\operatorname{Im}w=d$. The first inequality then forces $\cos(c\operatorname{Re}w)=1$. Cosine is even and strictly decreasing on $[0,\pi]$, and $|c\operatorname{Re}w|<\pi/2$. Thus $\operatorname{Re}w=0$ and $h(iX)=i\,d$.

### Convexity forces a linear condition on chords

Suppose $F\colon D\to E$ and $G\colon E\to D$ are inverse holomorphic maps with $E$ open, bounded and real-convex. For $p\in D$ let $L_p=DG(F(p))$ and $M_p=DF(p)$. Openness gives derivatives at the points in question, and the chain rule on the two inverse identities gives $L_pM_p=M_pL_p=\mathrm{id}$.

Fix a real unit vector $u$ and put $s(z)=P_u(z)u$. The strip properties show $s(D)\subset D$ and $s(\zeta u)=\zeta u$ for $\zeta\in S$. For real $t\in[0,1]$ set

$$
m_t(z)=(1-t)F(s(z))+tF(z).
$$

This map is holomorphic in $z$ and takes values in $E$ by convexity. Thus $h_t=P_u\circ G\circ m_t$ is holomorphic with values in $S$. On the strip section $\zeta u$ one has $m_t(\zeta u)=F(\zeta u)$, so $h_t(\zeta u)=\zeta$. By the left-inverse result, $h_t(iX)=i\,d$ where $d=u\cdot X$.

Put $q=iX$ and $p=i\,d\,u=s(q)$. The preceding identity now says that
$P_u(G(F(p)+t(F(q)-F(p))))=i\,d$ for every $t\in[0,1]$.
Its right derivative at zero is zero. Since $F(p)\in E$ and $E$ is open, the curve is differentiable near zero and the chain rule, applied along the real parameter, gives

$$
P_u L_p(F(q)-F(p))=0. \tag{1}
$$

### The radial factor is affine

Define $N(X)=-i L_0(F(iX)-F(0))$. Then

$$
i M_0N(X)=F(iX)-F(0).
$$

In particular $N(X)\ne0$ for $X\ne0$ by injectivity of $F$. For such $X=(x,y)$ take $u=(y,-x)/\sqrt{x^2+y^2}$ in (1). Here $d=0$ and $p=0$, so $P_u N(X)=0$. In coordinates this is $yN_0(X)=xN_1(X)$. If $x\ne0$ then $N_0(X)\ne0$, and multiplying $N(X)$ by $x/N_0(X)$ gives $X$. If $x=0$ then $y\ne0$, $N_0(X)=0$ and $N_1(X)\ne0$, so the multiplier is $y/N_1(X)$. In either case denote it by $K(X)$, so that $K(X)N(X)=X$.

Fix a line $u\cdot X=d$ in the real plane with $|u|=1$ and $d\ne0$. Taking $p=i\,d\,u$, define the complex-linear functional $T=P_u L_p(iM_0\,\cdot)$ and the constant $C_0=P_u L_p(F(p)-F(0))$. By (1) and the formula for $iM_0N(X)$, we have $T(N(X))=C_0$ all along the line. If $C_0=0$, the relation $K(X)N(X)=X$ forces $T(X)=0$ there. But the points $d u$ and $d u+(-b,a)$ on the line span $\mathbb C^2$ over $\mathbb C$, since $d\ne0$ and $(a,b),(-b,a)$ have determinant $1$. And $T$ is nonzero, since $iM_0$ and $L_p$ are invertible and $P_u(u)=1$. Hence $C_0\ne0$ and $K(X)=T(X)/C_0$ on the line.

In particular, $K$ is affine on every vertical line $x\ne0$ and horizontal line $y\ne0$. Write its horizontal formulas at $y=1,-1$ as $K(x,1)=U_++V_+x$ and $K(x,-1)=U_-+V_-x$. For $x\ne0$, interpolation in $y$ gives

$$
K(x,y)=\frac{K(x,1)+K(x,-1)}2
       +y\frac{K(x,1)-K(x,-1)}2
       =A+Bx+Cy+Jxy
$$

for complex coefficients $A,B,C,J$. The line $x+y=1$ also has nonzero offset from the origin, with unit normal $(1,1)/\sqrt2$. Since $3(1,0)=(-1,2)+2(2,-1)$ and the coefficients on the right sum to $3$, affinity gives $3K(1,0)-K(-1,2)-2K(2,-1)=0$. The polynomial formula at these three points gives $6J$ for that combination, so $J=0$. On a horizontal line with $y\ne0$, averaging the values at $x=1$ and $x=-1$ gives $K(0,y)=A+Cy$. Thus, with $Q(X)=A+Bx+Cy$, we have $Q(X)N(X)=X$ everywhere, including at the origin where $N(0)=0$.

### Boundedness gives the contradiction

Continuity of $F$ at zero and of $L_0$ gives continuity of $x\mapsto N_0(x,0)$ there. If $A=0$, the first coordinate of $Q(x,0)N(x,0)=(x,0)$ gives $B N_0(x,0)=1$ for every $x\ne0$. This contradicts continuity and $N_0(0,0)=0$, so $A\ne0$.

Since $F(D)\subset E$ and $E$ is bounded, choose $R\ge0$ bounding the norm of every point in $E$. The operator norm gives

$$
\|N(X)\|\le \|L_0\|(R+\|F(0)\|)=M.
$$

It follows that both $|x|$ and $|y|$ are at most $M|Q(x,y)|$. If $Bu+Cv=0$ for real $u,v$, then $Q(tu,tv)=A$ for every real $t$. Both $|tu|$ and $|tv|$ are therefore bounded by $M|A|$ for all $t$, forcing $u=v=0$. Thus the real-linear map $(x,y)\mapsto Bx+Cy$ has zero kernel. Its real determinant is $\Delta=\operatorname{Re}B\operatorname{Im}C-\operatorname{Im}B\operatorname{Re}C$. If $B=0$, then $(1,0)$ is a nonzero kernel vector. If $B\ne0$ and $\Delta=0$, at least one of $(\operatorname{Re}C,-\operatorname{Re}B)$ and $(\operatorname{Im}C,-\operatorname{Im}B)$ is nonzero, and both are in the kernel by taking real and imaginary parts. Thus $\Delta\ne0$. Solving $Bx+Cy=-A$ gives

$$
x=\frac{\operatorname{Im}A\operatorname{Re}C-\operatorname{Re}A\operatorname{Im}C}{\Delta},
\qquad
y=\frac{\operatorname{Re}A\operatorname{Im}B-\operatorname{Im}A\operatorname{Re}B}{\Delta}.
$$

At this point $Q(x,y)=0$, so the coordinate bounds imply $x=y=0$, contradicting $A\ne0$. This excludes every bounded convex realization of $D$.

Lean computes that the closed inequality $1<2$ over the natural numbers holds. For the coordinate case splits, Lean verifies that the index set $\operatorname{Fin}(2)$ consists exactly of $0$ and $1$.

## Lean statements

- `OMA.S_mo_43880.main` states the existential counterexample. In the same namespace, `convexDomain` specifies nonemptiness, openness and real convexity, `noComplexLine` specifies the affine-line condition, and `biholomorphic` specifies holomorphic maps with the two range and inverse conditions. [Lean statement](statement.lean)
- In `OMA.Mo43880`, `tube` defines the witness, and `tube_convexDomain`, `tube_unbounded` and `tube_noComplexLine` establish its domain properties.
- In the same namespace, `halfplane_harnack` gives the strip estimate using Mathlib’s Schwarz bound `Complex.dist_le_dist_of_mapsTo_ball`. The declarations `log_harnack_from_ray` and `strip_left_inverse` give the bound from an imaginary ray and the resulting identity on the imaginary plane.
- In `OMA.Mo43880.Realization`, `proj_fiber` gives the chord identity (1), `radial` supplies the scalar factor, `K_affine_on` and `K_affine` establish its linewise and global formulas, and `realization_impossible` derives the contradiction using boundedness.
- `OMA.Mo43880.tube_no_bounded_convex` rules out a bounded convex target for the witness. `OMA.solution` proves the upstream existential statement with the dimension-two witness. [Lean proof](proof.lean)
