# An analytic ellipse of strictly larger area than the open unit disk gives a counterexample to quadratic-form subcriticality monotonicity at a positive real wave number on real compactly supported planar $C^1$ tests

## Source and exact scope

In *On the transmission eigenvalues for scattering by a clamped planar region*, Isaac Harris, Heejin Lee, and Andreas Kleefeld ask whether transmission eigenvalues are monotone with respect to the area of the scatterer. The upstream statement’s comments focus on the first positive real transmission eigenvalue. The Lean statement comes from the upstream repository at commit `ae27933512517071023c18255fd9dbc80e5a1c98` (statement credited to @marcusbuffett). [Source problem](https://arxiv.org/abs/2502.01466)

The formalization uses the following conventions. An analytic region is an open, bounded, connected set $D\subseteq\mathbb R^2$ such that at every boundary point $p$ there is an open neighborhood $U$ of $p$ and a function $g$ analytic on a neighborhood of each point of $U$, with $dg_p\ne 0$ and $D\cap U=\{q\in U:g(q)<0\}$. Area is two-dimensional Lebesgue measure. For a real wave number $k$ and a real compactly supported $C^1$ function $f$ on the plane, set
$$
Q_{D,k}(f)=\int_{\mathbb R^2}\bigl((\partial_x f)^2+(\partial_y f)^2\bigr)
+k^2\left(\int_{\mathbb R^2} f^2-2\int_D f^2\right).
$$
A region is subcritical at $k$ if this form is nonnegative for every such $f$.

At one positive real wave number, an analytic ellipse of strictly greater area than the open unit disk passes the nonnegativity test for all real compactly supported $C^1$ functions on the plane, and the disk fails it for at least one. This is a supporting result for the source problem. Relating it to transmission eigenvalues requires the variational identification discussed in the upstream statement’s comments.

**Counterexample.** There exist analytic regions $D_1,D_2\subseteq\mathbb R^2$ with $\operatorname{area}(D_1)<\operatorname{area}(D_2)$ and a real $k>0$ such that $Q_{D_2,k}(f)\ge 0$ for every real compactly supported $C^1$ function $f$ on $\mathbb R^2$, while $Q_{D_1,k}(w)<0$ for some real compactly supported $C^1$ function $w$ on $\mathbb R^2$. One can take $D_1$ to be the open unit disk and $D_2$ to be an ellipse.

## Proof

### Analytic regions and their areas

For $a,b>0$, write
$$
\mathcal E(a,b)=\{(x,y):(ax)^2+(by)^2<1\}.
$$
Each summand is nonnegative, so membership implies $|ax|<1$ and $|by|<1$. In particular the ellipse is bounded. It is the strict negative set of the continuous polynomial $g(x,y)=(ax)^2+(by)^2-1$, so it is open. It is convex because, for $s,t\ge 0$ with $s+t=1$,
$$
su^2+tv^2-(su+tv)^2=st(u-v)^2\ge 0.
$$
Apply this to each scaled coordinate of two points in the ellipse. The sum of squares at their convex combination is bounded by the weighted average of the two sums, which is strictly below $1$. The ellipse contains the origin and is therefore a nonempty convex set, hence connected.

By continuity, $g\le 0$ on the closure of the ellipse. Since the ellipse is open, a boundary point $p$ belongs to the closure and lies outside the ellipse, so $g(p)=0$. The derivative of the polynomial at $p$ evaluated on the vector $p$ is $2((ap_x)^2+(bp_y)^2)=2$. Thus the derivative is nonzero, and the same polynomial gives the required analytic defining function on the whole plane.

Take $D_1=\mathcal E(1,1)$, the open unit disk, and for a parameter $b>0$ take $D_2=\mathcal E(b/16,1/b)$. The coordinate bounds put $D_1$ inside the square $[-1,1]^2$ of area $4$. The rectangle $[0,8/b]\times[-b/2,b/2]$ lies inside $D_2$, because on it each scaled coordinate has absolute value at most $1/2$ and the sum of their squares is at most $1/2$. Its area is $(8/b)b=8$. Here the rectangle areas use the product of the interval lengths for planar Lebesgue measure. By monotonicity of area, $\operatorname{area}(D_1)\le 4<8\le\operatorname{area}(D_2)$. The coordinate bounds also put $D_2$ inside the strip $S_b=\mathbb R\times[-b,b]$.

### Subcriticality in a thin strip

Let $f$ be any real compactly supported $C^1$ function on the plane. Its coordinate derivatives are continuous and vanish off its compact support, since there $f$ vanishes on a neighborhood. Thus $f^2$, $(\partial_x f)^2$ and $(\partial_y f)^2$ are continuous with compact support and are integrable. Denote their respective plane integrals by $M$, $X$ and $Y$.

Let $\ell$ be a lower bound for the vertical projection of the compact support. For fixed $x,y$, take $z=\min(y,\ell-1)$, so $z\le y$ and $f(x,z)=0$. The chain rule gives the derivative $2f(x,t)\partial_y f(x,t)$ for the squared function on that vertical line. The fundamental theorem of calculus applies because this derivative is continuous. Using $2uv\le u^2+v^2$, which follows from $(u-v)^2\ge 0$, gives
$$
f(x,y)^2=\int_z^y 2f(x,t)\partial_y f(x,t)\,dt
\le \int_{\mathbb R}\bigl(f(x,t)^2+(\partial_y f(x,t))^2\bigr)\,dt.
$$
The last bound extends the integral of a nonnegative function from $(z,y]$ to the whole line. The checked argument uses this inequality on the almost-everywhere integrable slices supplied by Fubini's theorem. Planar Lebesgue measure is the product of the two line measures, and restricting it to $S_b$ amounts to restricting the second measure to $[-b,b]$. The plane integrands and their strip restrictions are integrable by the preceding compact-support argument. Integrating first in $y$ over $[-b,b]$ multiplies the right-hand side by $2b$, and integrating in $x$ gives
$$
\int_{S_b} f^2\le 2b(M+Y).
$$
For any $D\subseteq S_b$, monotonicity under restriction of measure gives the same upper bound for $\int_D f^2$. Splitting the gradient integral into $X+Y$ and substituting the upper bound for the interior mass gives
$$
Q_{D,k}(f)\ge X+(1-4k^2b)Y+(k^2-4k^2b)M.
$$
By nonnegativity of the three integrals, this proves subcriticality whenever $4k^2b\le 1$ and $4k^2b\le k^2$.

### A wave number and the counterexample

Use Mathlib's smooth bump centered at the origin with inner radius $1/4$ and outer radius $1/2$ in the product maximum norm. Its bump-function properties give a compactly supported smooth real function $w$ that is $1$ on the closed inner ball and has nonzero set equal to the open outer ball. In the outer ball both coordinates have absolute value less than $1/2$, so the sum of their squares is less than $1/2$. Thus $w$ vanishes outside $D_1$.

Let $M_w=\int_{\mathbb R^2}w^2$ and $E_w=\int_{\mathbb R^2}((\partial_x w)^2+(\partial_y w)^2)$. Both are finite by compact support and smoothness. We have $E_w\ge 0$ and $M_w>0$. For the latter, the positivity theorem for integrals of continuous, compactly supported nonnegative functions applies because $w(0)^2=1$. Indeed, continuity gives a neighborhood of the origin on which $w^2$ is bounded below by a positive constant, and such a neighborhood has positive Lebesgue measure. Since $D_1$ is open and $w$ vanishes outside it, $\int_{D_1}w^2=M_w$. Set
$$
k=E_w/M_w+1.
$$
Then $k\ge 1$ and $k^2 M_w\ge kM_w=E_w+M_w>E_w$, so $Q_{D_1,k}(w)=E_w-k^2 M_w<0$.

For this same $k$, choose $b=1/(4(k^2+1))>0$. Now
$$
4k^2b=\frac{k^2}{k^2+1}\le 1,
\qquad
\frac{k^2}{k^2+1}\le k^2.
$$
Both inequalities follow from $k^2\ge 0$ and $k^2+1\ge 1$. The strip bound applied to $D_2=\mathcal E(b/16,1/b)$ proves its subcriticality. Together with the strict area inequality and the negative test on $D_1$, this supplies all the witnesses.

## Lean statements

- `OMA.S_arxiv_2502_01466.AnalyticRegion`, `OMA.S_arxiv_2502_01466.energyDensity`, `OMA.S_arxiv_2502_01466.quadraticForm` and `OMA.S_arxiv_2502_01466.IsSubcritical` define the region hypotheses, the sum of the squared coordinate derivatives, the form and its nonnegativity on the prescribed tests. `OMA.S_arxiv_2502_01466.main` is the proposed universal implication. [Lean statement](statement.lean)
- `ClampedPlane.ellipse`, `ClampedPlane.ellipse_abs` and `ClampedPlane.ellipse_region` define the ellipse, bound its scaled coordinates and prove that it is an analytic region for positive parameters. `ClampedPlane.small_ellipse_area` gives the strict area comparison for every $b>0$.
- `ClampedPlane.direction` evaluates the derivative in a specified direction. `ClampedPlane.square_support`, `ClampedPlane.mass_integrable`, `ClampedPlane.dir_cont` and `ClampedPlane.dir_integrable` supply the support, continuity and integrability facts. `ClampedPlane.slice_bound` bounds the square of a test function by a vertical-line integral, and `ClampedPlane.strip_bound` integrates that bound over the strip.
- `ClampedPlane.subcritical_of_strip` gives subcriticality under the two coefficient inequalities. `ClampedPlane.disk_supercritical` supplies the positive wave number and failure of subcriticality for the disk. `OMA.disproof` applies the proposed universal implication to these witnesses and derives a contradiction with the disk’s negative test. It proves the negation of the type of `OMA.S_arxiv_2502_01466.main`. [Lean proof](proof.lean)

## References

[Source problem](<https://arxiv.org/abs/2502.01466>) — Isaac Harris, Heejin Lee, Andreas Kleefeld  
Formal statement — credited to @marcusbuffett
