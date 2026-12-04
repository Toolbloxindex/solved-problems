# An optimal probability measure with at most $k+1$ atoms for feasible integral minimization on a compact metric Borel space with fixed continuous real-valued integrands and $k$ nonpositive moment constraints

## Source and exact scope

Arash's 2015 MathOverflow problem asks for systematic methods for optimization over probability measures and for solvable cases. Both displayed formulations minimize an objective integral subject to $k$ moment inequalities. Arash's update identifies the fixed-integrand formulation as a semi-infinite linear program and already states the $k+1$-point bound for an optimizer. [MathOverflow problem](https://mathoverflow.net/questions/221017)

The Lean theorem formalizes the special case with fixed continuous real-valued integrands on a compact metric space equipped with its Borel $\sigma$-algebra. In a comment dated 16 October 2015, Arash clarifies that the broader problem also allows the objective integrand to depend on the choice of probability measure, as in the differential entropy example. [Source comment](https://mathoverflow.net/questions/221017#comment545363_221017)

Upstream repository commit `f18332733d68e6aff314fd32ea723c3275f06fbf` records the statement credited to @DanielSiwecki.

On a compact metric space with its Borel sets, fix a continuous real-valued cost function and $k$ continuous real-valued constraint functions before choosing a probability law. Whenever some law gives each constraint function an average of zero or less, a law concentrated on at most $k+1$ points achieves the least possible average cost among such laws. With zero constraints, this gives a minimizer concentrated at a single point.

**Theorem.** Let $X$ be a compact metric space with its Borel $\sigma$-algebra. Fix $k\in\mathbb N$, including $k=0$, and continuous functions $f,g_1,\ldots,g_k\colon X\to\mathbb R$. Call a Borel probability measure $\mu$ on $X$ feasible if $\int_X g_i\,d\mu\le 0$ for every $1\le i\le k$. If a feasible measure exists, there are points $x_1,\ldots,x_{k+1}\in X$ and nonnegative real weights $w_1,\ldots,w_{k+1}$ such that

$$
\sum_{j=1}^{k+1}w_j=1,
\qquad
\sum_{j=1}^{k+1}w_jg_i(x_j)\le 0\quad (1\le i\le k).
$$

For every feasible measure $\nu$, the same points and weights satisfy

$$
\sum_{j=1}^{k+1}w_j f(x_j)\le \int_X f\,d\nu.
$$

The points may repeat and the weights may vanish.

## Proof

### Compactness of the moment hull

A feasible probability measure has total mass one, so $X$ is nonempty. Put $E=\mathbb R^k\times\mathbb R$ and define

$$
v(x)=\bigl((g_i(x))_{i=1}^k,f(x)\bigr),
\qquad C=\operatorname{conv}(v(X)).
$$

The map $v$ is continuous because each coordinate is continuous. The ambient space $E$ has dimension $k+1$.

Carathéodory's theorem gives a representation of each point of a convex hull as a combination of finitely many affinely independent points of the generating set, with strictly positive weights summing to one. For $m$ such points $z_1,\ldots,z_m$, the $m-1$ differences $z_j-z_1$ with $j>1$ are linearly independent and span the vector space of differences of their affine span. Thus $m-1\le\dim E$ when the points lie in $E$. Applying this result to $v(X)$, each point of $C$ is a convex combination of at most $k+2$ points $v(x_j)$. Whenever a representation uses fewer slots than required, choose an arbitrary point of $X$ for each spare slot and set its weight to zero. This preserves both the sum of weights and the weighted vector sum.

Let $\Delta$ be the standard simplex of $k+2$ nonnegative weights summing to one. The map

$$
\Delta\times X^{k+2}\longrightarrow E,\qquad
(w,x)\longmapsto\sum_{j=1}^{k+2}w_jv(x_j)
$$

has image $C$. Inclusion in $C$ follows from convexity, and the reverse inclusion follows from the preceding representation and padding. The map is continuous by continuity of $v$, scalar multiplication, and finite addition. The simplex is closed and bounded in finite-dimensional Euclidean space and hence compact. The other factor is a finite product of compact spaces. Their product is compact, so its continuous image $C$ is compact and therefore closed in $E$.

### Minimization in moment space

Write a point of $E$ as $(a,t)$, with constraint coordinates $a$ and objective coordinate $t$. The set

$$
S=C\cap\{(a,t)\in E : a_i\le 0\text{ for every }1\le i\le k\}
$$

is compact because the coordinate inequalities define closed half-spaces.

For any feasible probability measure $\nu$, the vector map $v$ is Bochner integrable, by the integrability theorem for continuous functions of compact support against a finite measure. Here $v$ is continuous into the finite-dimensional space $E$, its support is compact since $X$ is compact, the measurable structure on $X$ is Borel, and $\nu$ has total mass one. The Bochner integral of an integrable function against a probability measure lies in any closed convex set containing its values almost everywhere. Since $C$ is closed and convex and $v(x)\in C$ for every $x$, the vector $y_\nu=\int_X v\,d\nu$ belongs to $C$. The coordinate projections are continuous linear maps and commute with the Bochner integral, so

$$
y_\nu=\left(\left(\int_X g_i\,d\nu\right)_{i=1}^k,\int_X f\,d\nu\right).
$$

Feasibility gives $y_\nu\in S$. In particular, the assumed feasible measure makes $S$ nonempty.

The continuous objective coordinate $t$ attains a minimum on the nonempty compact set $S$, say at $p=(a,t)$. If $p$ were interior to $C$, some open ball about $p$ of radius $\varepsilon>0$ would lie in $C$. In the product metric, the point $(a,t-\varepsilon/2)$ has distance $\varepsilon/2$ from $p$ because only its real coordinate changes. It lies in $C$ and has the same constraint coordinates, so it lies in $S$. Its objective coordinate is strictly smaller, contradicting minimality. Thus $p$ is outside the interior of $C$.

### Reducing the number of atoms

Apply the same form of Carathéodory's theorem at $p\in C$. Write $p$ as a convex combination of $m\le k+2$ affinely independent points $z_j\in v(X)$ with strictly positive coefficients. If $m=k+2$, the $k+1$ independent differences from $z_1$ span all of $E$. Hence the $z_j$ form an affine basis of $E$.

For such a basis every point $q\in E$ has unique affine coordinates $b_j(q)$ that sum to one and satisfy $q=\sum_j b_j(q)z_j$. Each coordinate is continuous, since the coordinates are obtained by expressing $q-z_1$ in the linear basis of differences and taking the remaining coefficient to make the sum one. At $p$, these coordinates are the strictly positive coefficients of its representation. The set on which all the coordinates are positive is therefore an open neighborhood of $p$. Each point in that neighborhood is a convex combination of the $z_j$, so the neighborhood is contained in $C$. This contradicts the preceding interior argument, proving $m\le k+1$.

Choose $x_j\in X$ with $v(x_j)=z_j$ and pad the representation to $k+1$ slots as above. The resulting nonnegative weights sum to one and satisfy $\sum_jw_jv(x_j)=p$. Projecting this equality onto each constraint coordinate gives $\sum_jw_j g_i(x_j)=a_i\le 0$, since $p\in S$. Projecting onto the objective coordinate gives $\sum_jw_j f(x_j)=t$. For any feasible $\nu$, the point $y_\nu\in S$ has objective coordinate $\int_X f\,d\nu$. Minimality of $p$ gives $t\le\int_X f\,d\nu$, as required.

These points and weights determine a Borel probability measure $\sum_{j=1}^{k+1}w_j\delta_{x_j}$, where $\delta_x$ is unit mass at $x$. The measure has total mass one and is concentrated on at most $k+1$ points. Each moment and the objective integral equal the corresponding weighted sum by integration against point masses, so the measure is feasible and attains the minimum.

## Lean statements

- `OMA.S_mo_221017.feasible` requires a probability measure and a nonpositive integral for each constraint function.
- `OMA.S_mo_221017.main` states the existence of the $k+1$ indexed points and nonnegative weights with total weight one, feasible weighted moments, and objective value at most that of every feasible probability measure.
- `OMA.Mo221017.pad_weights` pads a finite weighted sum to a prescribed number of slots while preserving nonnegativity, the total weight, and the weighted vector sum.
- `OMA.Mo221017.isCompact_momentHull` gives compactness of the convex hull of the image of a continuous map from a nonempty compact space into $\mathbb R^k\times\mathbb R$.
- `OMA.Mo221017.minimizer_notMem_interior` places any minimum of the last coordinate under the indicated coordinate inequalities outside the interior of the original set.
- `OMA.Mo221017.boundary_representation` represents each point of the moment hull outside its interior by $k+1$ indexed points with nonnegative weights summing to one.
- `OMA.solution` proves the type of `OMA.S_mo_221017.main` by applying these lemmas to the moment map.

[Lean statement](statement.lean) · [Lean proof](proof.lean)
