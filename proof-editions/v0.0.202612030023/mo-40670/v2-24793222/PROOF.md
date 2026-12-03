# A counterexample to smooth solvability of the Dolbeault wedge equation on a compact complex torus

## Source and exact scope

Vamsi's 2010 MathOverflow problem asks whether a given smooth real function $\sigma$ on a compact complex surface $X$ always admits a smooth real function $\rho$ satisfying

$$
\bar\partial\partial\rho\wedge\bar\partial\partial\rho
+\bar\partial\partial\rho\wedge\bar\partial\partial\sigma
+\bar\partial\partial\sigma\wedge\bar\partial\partial\sigma=0.
$$

The Lean statement credited to @Toolbloxindex formulates this universal solvability question. The counterexample resolves the question on compact complex surfaces. The source also discusses real-analytic data on $\mathbb C^2$, linearization, and Chern character forms. [MathOverflow problem](https://mathoverflow.net/questions/40670)

The formal statement uses nonempty compact Hausdorff complex manifolds of complex dimension two, with charts into open subsets of $\mathbb C^2$. Disconnected surfaces are allowed. Smoothness of real-valued functions means $C^\infty$ in the underlying real coordinates of the same charts. At each point $p$ the equation is evaluated in its preferred chart $e=\operatorname{chartAt}(p)$ at $e(p)$, using the real Fréchet Hessians of the coordinate functions $\rho\circ e^{-1}$ and $\sigma\circ e^{-1}$.

Write $z_j=x_j+iy_j$ for $j=0,1$, and let $X_j,Y_j$ be the constant coordinate vectors in the $x_j,y_j$ directions. For a real function $f$ in coordinates let $H_f(z)(v,w)$ be its real Hessian, with the derivative in direction $v$ applied to the function $z\mapsto Df(z)w$. Lean uses the mixed-derivative matrix

$$
M_f(z)_{ij}=H_f(z)(X_j,X_i)+H_f(z)(Y_j,Y_i)
+i\bigl(H_f(z)(Y_j,X_i)-H_f(z)(X_j,Y_i)\bigr).
$$

This is the coefficient of $d\bar z_j\wedge dz_i$ for the unscaled Wirtinger operators $\partial_{x_j}+i\partial_{y_j}$ and $\partial_{x_i}-i\partial_{y_i}$. Using a factor of $1/2$ in each operator multiplies all three wedge terms by the same factor $1/16$, so the zero equation is equivalent. In the volume basis $d\bar z_0\wedge dz_0\wedge d\bar z_1\wedge dz_1$, the coefficient of the wedge of forms with matrices $A,B$ is

$$
W(A,B)=A_{00}B_{11}+A_{11}B_{00}-A_{01}B_{10}-A_{10}B_{01}.
$$

The first two terms come from the two orders of the diagonal factors, and the crossed factors each have the opposite orientation.

Under a holomorphic change of coordinates, the chain rule for the mixed derivative uses the holomorphic Jacobian and its complex conjugate. The barred derivative of each holomorphic Jacobian entry vanishes, so the coefficients transform as those of a mixed form. Since the displayed volume form is a basis at each point, vanishing of the wedge coefficient in the preferred chart is equivalent to the source PDE.

**Counterexample.** Let $X=(\mathbb C/(2\pi\mathbb Z+2\pi i\mathbb Z))^2$ and take the smooth real function $\sigma$ whose lift to $\mathbb C^2$ is $\cos x_0\sin x_1+\sin x_0\sin y_1$. There is no smooth real function $\rho$ on $X$ for which $W(A,A)+W(A,B)+W(B,B)=0$ at every $p\in X$, where $e=\operatorname{chartAt}(p)$, $A=M_{\rho\circ e^{-1}}(e(p))$, and $B=M_{\sigma\circ e^{-1}}(e(p))$. Thus the assertion that every smooth real $\sigma$ on every nonempty compact Hausdorff complex surface as above admits such a $\rho$ is false. Lean proves this negation at every universe level.

## Proof

### The surface and the lifted equation

Put $T=\mathbb R/(2\pi\mathbb Z)$ and $C=T\times T$, so the surface is $X=C\times C$. The angle circle $T$ is compact and Hausdorff by the topology of the additive circle of positive period $2\pi$. Products preserve these properties, and $X$ contains the origin. Let

$$
q\colon\mathbb C^2\longrightarrow X,\qquad
q(z)=\bigl(([x_0],[y_0]),([x_1],[y_1])\bigr),
$$

where brackets denote classes modulo $2\pi$. Quotient addition makes $q$ additive, and taking real representatives for all four angles shows that $q$ is surjective.

For an angle with chosen real representative $r$, the quotient map restricts to a homeomorphism from $(r-\pi,r+\pi)$ onto its open image. The interval has width one period, so the restriction is injective, and the quotient map is open since the inverse image of the projection of an open set is a union of its period translates. The interval contains $r$ because $\pi>0$. Lean takes the inverse of this homeomorphism as the chart for the angle. Taking products of four such charts and grouping pairs of real coordinates into complex coordinates gives the preferred chart $e_p$ on $X$. Its inverse on the chart target is $q$, and the total inverse function used in Lean is also $q$.

To check the complex atlas, take a transition at a point $z$ in its domain and let $w$ be the image of $q(z)$ in the second chart. Then $q(w)=q(z)$. For $t$ sufficiently close to $z$, the point $w+(t-z)$ belongs to the second chart's open target. Additivity gives $q(w+(t-z))=q(t)$, so the transition there is $t\mapsto w+(t-z)$. Translations are complex analytic, so the transitions in both directions give a complex analytic manifold without boundary. These local inverses of $q$ give the quotient complex structure of $(\mathbb C/(2\pi\mathbb Z+2\pi i\mathbb Z))^2$.

Sine and cosine descend to continuous functions on $T$ by their $2\pi$-periodicity. Thus $\sigma$ is continuous on $X$, and its expression in each chart is the restriction of the smooth function

$$
S(z)=\cos x_0\sin x_1+\sin x_0\sin y_1.
$$

This gives the required real smoothness of $\sigma$.

Suppose $\rho$ is a smooth solution, and put $u=\rho\circ q$. For any $z\in\mathbb C^2$, set $p=q(z)$ and $w=e_p(p)$. Then $c=w-z$ belongs to the kernel of $q$. Every lift $f\circ q$ is invariant under translation by $c$, since $q(t+c)=q(t)$ for all $t$. In particular, chart smoothness of $\rho$ gives smoothness of $u$ at $w$. The model is the whole coordinate space, so the chart smoothness condition at $w$ is ordinary smoothness there. Composing with the translation $t\mapsto t+c$ gives smoothness of $u$ at $z$. Hence $u$ is smooth on all of $\mathbb C^2$.

The second Fréchet derivative of a function composed with a translation is the original second derivative at the translated point, evaluated on the same vectors. This is the translation rule for iterated Fréchet derivatives used in Lean at order two. Since $u$ and $S=\sigma\circ q$ are translation invariant for $c\in\ker q$, their Hessians and hence their matrices at $w$ equal those at $z$. The equation at the preferred chart point $w$ therefore implies

$$
W(M_u(z),M_u(z))+W(M_u(z),M_S(z))+W(M_S(z),M_S(z))=0
\qquad(z\in\mathbb C^2).
$$

### The matrix obstruction on the slice

A smooth real function has a symmetric real Hessian by the symmetry theorem for second Fréchet derivatives, which applies because the function is $C^\infty$ over $\mathbb R$. In the formula for $M_f$, this symmetry makes the diagonal real and gives $(M_f)_{10}=\overline{(M_f)_{01}}$. In particular,

$$
(M_f)_{00}=H_f(X_0,X_0)+H_f(Y_0,Y_0),
$$

with both Hessian evaluations taken at the point in question.

Consider matrices $A,B$ with conjugate off-diagonal entries in each matrix, with $A_{00}=a$ real, and with $B_{00}=0$. Put $d=\operatorname{Re}A_{11}$, $e=\operatorname{Re}B_{11}$, $A_{01}=x+iy$, and $B_{01}=s+it$. If the sum of the three wedge coefficients vanishes, its real part gives

$$
2ad-2(x^2+y^2)+ae-2(xs+yt)-2(s^2+t^2)=0.
$$

If $a=0$, the left-hand side is

$$
-\tfrac12\bigl((2x+s)^2+(2y+t)^2+3(s^2+t^2)\bigr).
$$

This is strictly negative when $B_{01}\ne0$, because then $s^2+t^2>0$. Thus $A_{00}\ne0$ whenever $B_{00}=0$ and $B_{01}\ne0$ under these hypotheses.

Let $L=\{z\in\mathbb C^2:z_1=0\}$. To apply the obstruction, differentiate $S$ by the product and chain rules. The two first derivatives in the zeroth complex coordinate are

$$
D S(z)X_0=-\sin x_0\sin x_1+\cos x_0\sin y_1,
\qquad D S(z)Y_0=0.
$$

Differentiating these formulas in a fixed direction $v$ gives, on $L$,

$$
H_S(z)(v,X_0)=-\sin x_0\,dx_1(v)+\cos x_0\,dy_1(v),
\qquad H_S(z)(v,Y_0)=0.
$$

Here $dx_1$ and $dy_1$ take the real and imaginary parts of the second complex component of $v$. Terms in the second differentiation involving $\sin x_1$ or $\sin y_1$ vanish on $L$, and $\cos x_1=\cos y_1=1$ there. Substitution gives

$$
(M_S(z))_{00}=0,\qquad (M_S(z))_{01}=-\sin x_0+i\cos x_0
\qquad(z\in L).
$$

The off-diagonal entry has squared modulus $\sin^2 x_0+\cos^2 x_0=1$, so it is nonzero at every point of the slice.

Lean evaluates the projections $dx_0,dx_1,dy_1$ on $X_0$ and $Y_0$ to obtain the triples $(1,0,0)$ and $(0,0,0)$ in the first-derivative formulas. For the off-diagonal entry it evaluates $dx_1,dy_1$ on $X_1$ and $Y_1$, giving $(1,0)$ and $(0,1)$. Assuming that entry is zero forces both $\sin x_0=0$ and $\cos x_0=0$. Substitution in $\sin^2 x_0+\cos^2 x_0=1$ reduces the contradiction to $0=1$, which Lean closes by numerical normalization.

It follows from the lifted equation and the matrix obstruction that

$$
D(z)=\operatorname{Re}(M_u(z))_{00}
=H_u(z)(X_0,X_0)+H_u(z)(Y_0,Y_0)
$$

is nonzero on $L$. This real function is continuous, since the second Fréchet derivative of the smooth $u$ is continuous and evaluation on fixed directions is continuous.

### Extrema on the compact factor force a zero

The function $a\mapsto\rho(a,0)$ is continuous on the nonempty compact space $C$. The extreme value theorem gives a maximizer $a_+$ and a minimizer $a_-$. Choose lifts $z_+,z_-\in L$ of $(a_+,0),(a_-,0)$ by taking real representatives for the two angles in each first factor and taking the second complex component to be zero. Every point of $L$ projects into $C\times\{0\}$. Consequently, for every $v\in L$, the function $g(t)=u(z_++tv)$ has a global maximum at $t=0$, and $t\mapsto u(z_-+tv)$ has a global minimum there.

For a smooth function $u$ and an affine line, the chain rule gives the first derivative $Du(z+tv)v$. Differentiating this evaluation in the same direction gives the second derivative $H_u(z+tv)(v,v)$, which is continuous in $t$. If it were positive at $t=0$ on the line through $z_+$, it would be positive throughout some interval $(-\varepsilon,\varepsilon)$ with $\varepsilon>0$. Lean uses the one-variable strict convexity criterion for a continuous function with positive second derivative on an open convex interval. The line restriction is smooth, so the derivatives exist there, and the interval is open and convex. Strict convexity at the distinct interior points $-\varepsilon/2$ and $\varepsilon/2$ gives

$$
g(0)<\tfrac12g(-\varepsilon/2)+\tfrac12g(\varepsilon/2)\le g(0),
$$

a contradiction. The midpoint weights are both $1/2$. Lean machine-checks their positivity and their sum $1$ by numerical normalization. Thus the directional Hessian is nonpositive at $z_+$. Applying the same argument to $-u$ at $z_-$ makes the directional Hessian of $u$ nonnegative there.

Both $X_0$ and $Y_0$ lie in $L$, so $D(z_+)\le0\le D(z_-)$. The slice $L$ is the kernel of a real-linear projection, hence is convex and preconnected. The intermediate value theorem for a continuous real function on a preconnected set now gives $z\in L$ with $D(z)=0$. This contradicts the matrix obstruction and rules out the supposed solution.

For the universe-polymorphic negation, Lean uses the same surface transported by the homeomorphism from its universe lift. The lifted charts are the original charts composed with the projection back to $X$, so compactness, the complex atlas, smoothness of the transported $\sigma$, and the chart equation are preserved. A solution on that copy would pull back to a smooth solution on $X$ with the same coordinate equation. The contradiction therefore applies at each universe level of the universal assertion.

## Lean statements

- `OMA.S_mo_40670.dolbeaultMatrix` and `OMA.S_mo_40670.wedgeCoefficient` define $M_f$ and $W$. `OMA.S_mo_40670.main` is the universal solvability assertion whose type is negated.
- In the namespace `OMA.Mo40670`, `surfaceCharted` supplies the product angle charts, `surfaceTransition` proves that their transitions are complex analytic, and `surfaceManifold` gives the complex manifold structure. `surfaceChart_symm` identifies the inverse chart function with $q$.
- `sigma` defines the datum on the surface, `sigma_cover` identifies its lift, and `sigma_smooth` establishes its manifold smoothness. `sigmaLift_diag` and `sigmaLift_offdiag` give the zero diagonal entry and the nonzero off-diagonal entry on the slice. `dolbeault_diag_re`, `dolbeault_diag_im`, and `dolbeault_offdiag` give the Hessian trace formula and the matrix symmetry properties used in the proof.
- `trace_ne_zero` is the real square-completion obstruction, and `matrix_obstruction` applies it to the real part of the wedge equation. `lift_smooth` and `equation_on_cover` give smoothness and the wedge equation on the covering space, using the period identities `lift_period` and `dolbeault_period`.
- `deriv2_line` identifies the second derivative on a line with a directional Hessian. `hess_nonpos_of_line_max` and `hess_nonneg_of_line_min` give the signs at line extrema. `no_solution_on_torus` combines these signs with the intermediate value theorem and the matrix obstruction to rule out a solution on the explicit surface.
- `largeManifold` and `largeCompact` give the required structure on the universe lift. `large_sigma_smooth` and `small_smooth` transport smoothness to and from that copy. `OMA.disproof` proves the negation of the type of `OMA.S_mo_40670.main` by applying `no_solution_on_torus`.

[Lean statement](statement.lean) · [Lean proof](proof.lean)
