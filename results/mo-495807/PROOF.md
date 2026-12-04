# An immersed sphere has a bounded complementary component in ambient dimension at least two

## Source and exact scope

The MathOverflow problem credited to Dorian asks whether the complement of an immersed sphere has a bounded connected component when the immersion fails to be an embedding. It starts from the Jordan–Brouwer separation theorem for embeddings. [MathOverflow problem](https://mathoverflow.net/questions/495807)

Statement from LeftToSolve's open-math-agents repository (commit e61e86bef86176b0eb2b0ba4987c83a481f344eb). In real Euclidean space of dimension at least two, take the image of the unit sphere under a continuously differentiable map of the ambient space to itself. If the derivative sends distinct tangent vectors at each sphere point to distinct vectors, the complement of the image has at least one bounded connected component. This includes embeddings and immersions with self-intersections.

This answers the problem for $n\ge 2$. Every $C^1$ immersion $g$ of the sphere in $\mathbb R^n$ has an ambient extension of the required kind. For $z\ne 0$, set $f(z)=\chi(\|z\|)g(z/\|z\|)$, where $\chi$ is smooth, equals $1$ near radius $1$, and vanishes near $0$. Set $f(0)=0$. This map is $C^1$ away from the origin by composition and near the origin because it is identically zero there. Its restriction to the sphere is $g$, so its derivative on each sphere tangent space agrees with that of $g$.

The problem gives no explicit lower bound on $n$. In dimension one, the constant map $g\colon\mathbb S^0=\{-1,1\}\to\mathbb R$ with value $0$ sends the two distinct points to the same point, so it fails to be an embedding. It is an immersion because both tangent spaces are zero and the derivative on a zero vector space is injective. The complement of its image $\{0\}$ has exactly the two components $(-\infty,0)$ and $(0,\infty)$. Each interval is connected, and a connected subset meeting both would have to contain $0$. Both components are unbounded.

**Theorem.** For every natural number $n\ge 2$ and every $C^1$ map $f\colon\mathbb R^n\to\mathbb R^n$, put $S=\{x\in\mathbb R^n:\|x\|=1\}$. Assume that for each $x\in S$ and each $v\in\mathbb R^n$,
$$
\langle x,v\rangle=0\quad\text{and}\quad Df(x)v=0
\quad\Longrightarrow\quad v=0.
$$
Then there exists $y\in\mathbb R^n\setminus f(S)$ whose connected component in the subspace $\mathbb R^n\setminus f(S)$ is bounded in the Euclidean metric.

## Proof

### Local sheets and their defining functions

Write $E=\mathbb R^n$, $K=f(S)$, and $D=E\setminus K$. For $x\in S$, let $A=Df(x)$ and $T=x^\perp$. The tangent injectivity hypothesis makes $A|_T$ injective. Since $T$ has dimension $n-1$, choose $u\in E\setminus A(T)$ and put $a=(u-Ax)/2$. The map
$$
g(z)=f(z)+(\|z\|^2-1)a
$$
agrees with $f$ on $S$. Its derivative $L$ at $x$ sends $w+sx$, for $w\in T$, to $Aw+su$. If this is zero, $u\notin A(T)$ forces $s=0$, and tangent injectivity forces $w=0$. Hence $L$ is an isomorphism by finite dimensionality. The inverse function theorem applies to the $C^1$ map $g$ and gives a homeomorphism $e$ between open neighborhoods of $x$ and $f(x)$. We can restrict the source so that every derivative of $g$ there is invertible. In fact, by continuity of the derivative we may impose $\|Dg(z)-L\|<(\|L^{-1}\|+1)^{-1}$. A nonzero vector $v$ in the kernel of $Dg(z)$ would then satisfy $\|v\|\le\|L^{-1}\|\|Lv\|<\|v\|$. On the restricted target the inverse has strict derivative $(Dg(e^{-1}(w)))^{-1}$ by the inverse derivative theorem. Here strict differentiability gives a first-order estimate for differences between two nearby points. It holds for $C^1$ maps.

For $y\in E$ write $F_y=\{x\in S:f(x)=y\}$. This fiber is compact because $S$ is compact and $f$ is continuous. Each $x\in F_y$ has an open neighborhood meeting $F_y$ only at $x$, since $f$ agrees with the injective map $e$ on the sphere there. A finite subcover by these neighborhoods makes $F_y$ finite.

For a fixed $y$, choose one chart $e_i$ at each $i\in F_y$. Let $P_i$ be the open set of points strictly closer to $i$ than to any other point of $F_y$. The sets $P_i$ are pairwise disjoint. Let $W$ be the union of the chart sources intersected with their respective $P_i$. This open set contains $F_y$, so $f(S\setminus W)$ is compact and misses $y$. To obtain $U$, intersect the complement of $f(S\setminus W)$ with the parts of each chart target on which $e_i^{-1}(w)\in P_i$. Each part is open by continuity and contains $y$. Every preimage on $S$ of a point $w\in U$ now belongs to $W$. In the chart $e_i$ whose restricted source contains it, that preimage equals $e_i^{-1}(w)$. Conversely, if $e_i^{-1}(w)$ lies on $S$, it is a preimage under $f$. Disjointness gives a bijection between $F_w$ and the indices $i\in F_y$ for which
$$
h_i(w)=\|e_i^{-1}(w)\|^2-1=0.
$$
These heights are continuous on $U$. At any zero $w$ of $h_i$, the chain rule gives the strict derivative $v\mapsto 2\langle e_i^{-1}(w),D(e_i^{-1})(w)v\rangle$. Writing $q=e_i^{-1}(w)$ and $d=D(e_i^{-1})(w)$, its value on $d^{-1}q$ is $2\|q\|^2=2$.

### Orienting and comparing the local counts

A finite family of nonzero real linear functionals on $E$ has a common direction on which each has nonzero value. Indeed, the complement of each kernel is open and dense, since a point in the kernel can be moved by an arbitrarily small step along a vector on which the functional is nonzero. A finite intersection of open dense sets is dense. At $y$, use this fact for the height derivatives and multiply each height by a sign so that the resulting function increases along the chosen direction. More precisely, if $b$ is a strict derivative at $y$ with $b(v)>0$, then for sufficiently nearby $u,w$ with $w-u=tv$ and $t>0$, the strict derivative estimate gives
$$
|g(w)-g(u)-t b(v)|\le \frac{b(v)}{2\|v\|}\|w-u\|=\frac{t b(v)}2
$$
for the function $g$ with derivative $b$. Thus $g(w)>g(u)$. Finiteness lets us impose this estimate for all signed heights on a common open ball $U_y$ centered at $y$. For an empty family the requirements on a direction and signs are vacuous.

Let $N_y(w)$ count the positive signed heights on $U_y$. Off $K$ all heights are nonzero by the fiber bijection, so continuity and finiteness make $N_y$ locally constant there. All heights at $y$ are zero. Small positive and negative steps from $y$ along the chosen direction give points in $D$ with counts $|F_y|$ and $0$, respectively, and the steps can be taken in any prescribed neighborhood of $y$. This also proves that $D$ is dense. It is open since $K$ is compact.

Choose $p=2^k$, where $k$ is the minimum, over nonempty fibers $F_w$, of the exponent of $2$ in the prime factorization of $|F_w|$. Such cardinalities exist since $S$ is nonempty. The prime-power divisibility criterion gives $p\mid |F_w|$ for every $w$, including empty fibers, and $2p\nmid|F_x|$ for some $x$. We show that on the overlap of two balls the difference of the counts modulo $2p$ is constant on the part of $D$ near each overlap point.

Fix an overlap point $z$. In each family the sheets with nonzero height at $z$ retain their signs near $z$, contributing a constant to the count. The remaining sheets in each family are indexed by the same set $F_z$, by the fiber bijection. Denote the two sets of signed heights with these indices by $A_i$ and $B_i$. After shrinking to a ball about $z$, the two functions for each $i$ have the same zero set. Indeed, their inverse charts both take $z$ to $i$. Near $z$, each inverse point stays in the source of the other chart by continuity. If one inverse point belongs to $S$, both charts send it to the same point under $f$, so the other inverse is the same sphere point. Intersect these neighborhoods for the finitely many sheets. Also, the number of zeros among the $A_i$ at each point of this ball equals the whole fiber cardinality because the discarded heights stay nonzero. In particular, that number is divisible by $p$.

Choose a direction $v$ on which the strict derivatives at $z$ of all $A_i$ and $B_i$ are nonzero. Multiply each function temporarily by $+1$ or $-1$ so all the resulting functions increase strictly along $v$ on a common smaller ball, as above. Write $\alpha_i,\beta_i\in\{1,-1\}$ for these multipliers. There is an $r>0$ and an open neighborhood $V$ of $z$ such that for every $w\in V$ each of the temporarily signed functions has a unique zero on $w+tv$, $-r\le t\le r$. To see this, take $r$ small enough that the segment at $z$ lies in the ball of monotonicity. The values at its endpoints are strictly negative and positive because the functions vanish at $z$. For $w$ sufficiently near $z$, the translated segments stay in that ball and the endpoint inequalities persist for the whole finite family. The intermediate value theorem and strict increase give the unique roots in $(-r,r)$. The roots depend continuously on $w$. For any given root, parameters just below and above it have strict opposite signs, which persist for nearby $w$ and trap the nearby root between those parameters. The pair $A_i,B_i$ has a common root parameter $R_i(w)$ by the equality of their zero sets.

There is a dense set in $V$ on which every equality $R_i(w)=R_j(w)$ persists on a neighborhood of $w$. For each pair, the equality set is closed in $V$ by continuity, and its boundary has empty interior since an open subset contained in the closed set belongs to its interior. Intersect the open dense complements of these boundaries over all pairs. At a point $w$ of this dense set, group the indices by their common parameter $t=R_i(w)$. Every group has size divisible by $p$, since it consists exactly of the $A_i$ that vanish at $w+tv$.

The temporary multipliers $\alpha_i$ agree within each group. To see this, move the base point from $w$ a small positive distance along the original direction of the $A$ family. Take the step small enough to stay in the neighborhood where the roots of the group agree. The translated segments lie in the ball where the original directional inequalities for $A_i$ and $B_i$ hold. At parameter $t$ all original $A_i$ in that group become positive by strict increase along the original direction, since they had been zero at $w+tv$. The temporary signed functions all have the same sign there because their common new root is either below or above $t$. Positivity of the original functions forces their multipliers to agree. Using the original direction of the $B$ family proves the same assertion for the $\beta_i$.

Now take $w$ off $K$ in this dense set. None of the parameters $R_i(w)$ is zero. At parameter zero, the signs of $A_i(w)$ and $B_i(w)$ are equal if $\alpha_i=\beta_i$ and opposite if $\alpha_i\ne\beta_i$. Put $M=\#\{i:\alpha_i\ne\beta_i\}$ and $Q(w)=\#\{i:\alpha_i\ne\beta_i,\ A_i(w)>0\}$. Each index contributes $0$ to the difference of the positive counts if the multipliers agree. If they differ, the contribution is $+1$ when $A_i(w)>0$ and $-1$ when $A_i(w)<0$. Summing over the finite set $F_z$ gives $Q(w)-(M-Q(w))=2Q(w)-M$. The set counted by $Q(w)$ is a union of whole root groups because the root and both multipliers agree within each group. Hence $p\mid Q(w)$, and the difference is $-M$ modulo $2p$. At every point of $V\cap D$, all the signs persist on an open neighborhood. Such a neighborhood contains a point of the dense set, so the same difference holds throughout $V\cap D$. Adding back the constant contributions from the sheets discarded at $z$ proves the overlap assertion.

### Gluing the counts and finding a bounded component

Let $\ell_i=N_i\bmod 2p$ for the ball $U_i$ centered at each $i\in E$, and let $H=\mathbb Z/(2p)\mathbb Z$ with the discrete topology. For $s\in U_i\cap U_j$, let $t_{ij}(s)\in H$ be the constant value of $\ell_i-\ell_j$ on $D$ near $s$. Any two neighborhoods used to define this value meet $D$ in their intersection, so they give the same value. On a neighborhood where the difference has that value on $D$, every overlap point therefore has the same value of $t_{ij}$. On triple overlaps, intersect the neighborhoods for all three differences and evaluate at a point of $D$ to obtain $t_{ij}+t_{jk}=t_{ik}$.

Use these transitions to make a covering of $E$. On the set $E\times H$, give the part over $U_i$ the product coordinates
$$
(s,a)\longmapsto (s,a-t_{i s}(s)).
$$
The second index $s$ here refers to the ball centered at $s$, which contains $s$. On an overlap, the second coordinate in chart $j$ is the second coordinate in chart $i$ plus $t_{ij}(s)$. These changes of coordinates are homeomorphisms since $t_{ij}$ is locally constant. The product charts thus define a topology in which projection to $E$ is a covering map, with each $U_i$ evenly covered by the copies indexed by $H$.

Euclidean space is simply connected and locally path connected, as follows from contraction along straight lines and the convexity of balls. The covering-space lifting theorem lifts the identity of $E$ to a continuous section after choosing a point in the fiber over a base point. Write the section as $s\mapsto(s,a(s))$. Its second coordinate $c_i(s)=a(s)-t_{i s}(s)$ in the chart over $U_i$ is continuous as a map to $H$. On $D$ set $L(s)=a(s)+\ell_s(s)$. Since $t_{i s}(s)=\ell_i(s)-\ell_s(s)$ there, we have $L=\ell_i+c_i$ on $U_i\cap D$. This makes $L$ locally constant on $D$, and each $c_i$ is constant on its whole ball because the ball is connected.

At the center $x$ chosen with $2p\nmid |F_x|$, small steps in the two directions along the chart line give two points of $D\cap U_x$ with counts $|F_x|$ and $0$. Their labels under $L$ differ, since the correction $c_x$ is constant. A continuous map to a discrete space is constant on a preconnected set, so $D$ is disconnected.

Finally, choose a closed ball centered at $0$ of radius $R\ge0$ containing $K$, using compactness of $K$. Its exterior is connected. The unit sphere is connected in dimension at least two, and the exterior is the continuous image of $S\times(R,\infty)$ under $(u,t)\mapsto tu$. Indeed, a point $w$ in the exterior has $\|w\|>R\ge0$ and comes from $(w/\|w\|,\|w\|)$. The exterior is nonempty and lies in a single connected component of $D$. Since $D$ is disconnected, choose a point in a different component. Its component misses the exterior, hence is contained in the closed ball and is bounded.

## Lean statements

- `OMA.S_mo_495807.main` states the bounded-component conclusion for an ambient $C^1$ map on real Euclidean $n$-space with $n\ge2$ and derivative injective on every sphere tangent space. `OMA.solution` proves that exact statement. [Lean statement](statement.lean) · [Lean proof](proof.lean)
- In `OMA.ImmersedSeparation`, `sphere_sheet` constructs the local ambient homeomorphism with strictly differentiable inverse, `fiber_finite` gives finite sphere fibers, and `exists_sheet_family` and `SheetFamily.zero_fiber` give the simultaneous charts and the bijection between zero heights and the fiber.
- `exists_oriented` gives the local monotone signed heights and `OrientedFamily.crossing` supplies the two extreme counts. `exists_line_data` gives the continuous crossing parameters, `generic_roots` and `orientation_agrees` control groups with equal crossing parameters, `count_difference` sums the sign contributions, and `active_transition` and `OrientedFamily.transition` give the locally constant differences modulo twice a common divisor of the fiber sizes.
- `exists_multiplicity_scale` chooses the common power of two and a fiber whose size is indivisible by twice that power. `global_labels` produces the corrected labels by a covering-space lift, and `immersed_disconnected` uses them to separate the complement. `exterior_connected` and `bounded_component_of_disconnected` yield the bounded component.
