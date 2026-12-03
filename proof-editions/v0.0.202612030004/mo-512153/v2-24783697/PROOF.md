# A compact-open continuous one-parameter group of diffeomorphisms on a compact smooth manifold is a smooth flow

## Source and exact scope

Mauro Patrão asked whether every continuous homomorphism from $\mathbb R$ to the smooth diffeomorphisms of a compact smooth manifold is the flow of a smooth vector field. The checked statement uses compact, Hausdorff, second-countable real manifolds without boundary and the compact-open topology on the forward maps. [MathOverflow 512153 (2026)](https://mathoverflow.net/questions/512153).

**Theorem.** Let $M$ be such a smooth manifold of some finite dimension $n\ge0$. Suppose $A_t$ are smooth diffeomorphisms with $A_0=\mathrm{id}$, $A_{s+t}=A_s\circ A_t$, and $t\mapsto A_t$ continuous into the continuous self-maps with the compact-open topology. There exists a smooth tangent vector field $V$ such that for every $x\in M$, $t\mapsto A_t(x)$ is a global integral curve of $V$.

## Proof

### Joint continuity for tangent maps

Evaluation is continuous for the compact-open topology on maps from the locally compact manifold, so $(t,x)\mapsto A_t(x)$ is continuous. We first show that the induced maps $TA_t$ have continuous orbits in time. Fix a tangent vector $v$ at $x$. In a target chart near $x$ use a smooth bump equal to one on a smaller neighborhood to extend the coordinate map to a global smooth function $f$ with values in Euclidean space. For times in the nonempty open set where $A_t(x)$ belongs to that smaller chart, the coordinate components of $TA_t(v)$ consist of the base point in coordinates and $D(f\circ A_t)_x v$. The latter is a pointwise limit of continuous functions of $t$: take spatial difference quotients at the two fixed source points obtained from a chart at $x$ with increments $v/(j+1)$ in coordinates. Each quotient is continuous in time by continuity of the two orbits.

A pointwise limit $g$ of continuous functions $g_j$ into a metric space has a continuity point on this Baire time domain. To see it, for each $\delta=1/(k+1)$ take the closed sets of times where all $g_l$, $l\ge j$, are within $\delta$ of $g_j$. They cover the domain by pointwise convergence, so the union of their interiors is dense by the Baire category theorem. Choose a point in the intersection of these open dense unions for all $k$. Near that point the limit is within $\delta$ of one continuous $g_j$ for each $k$, which proves continuity there by the triangle inequality. Hence the tangent orbit has a continuity point. The group law for $TA_t$, from the chain rule, transports continuity there to every time by time translation and composition with a fixed smooth tangent map.

For joint continuity use the following second Baire argument for a separately continuous real action $B$ on a metrizable space. At a fixed $v$, for each $\delta=1/(k+1)$ take the closed sets of times for which all points within $1/(j+1)$ of $v$ have images within $\delta$ of $B_t(v)$. The sets are closed by time continuity and cover $\mathbb R$ by spatial continuity. For each $k$ the union of their interiors is open dense. At a time lying in all these unions, the uniform spatial bounds and continuity of $B_t(v)$ give joint continuity at $v$ by the triangle inequality. The action law transfers this to every time at $v$. Apply this to $TA_t$. The tangent bundle is again a finite-dimensional Hausdorff second-countable manifold and is metrizable, so this argument also applies on successive tangent bundles.

### Averaging and differentiating the orbits

For a smooth Euclidean-valued observable $f$ and a smooth map $g$ from an open coordinate domain into $M$, the average $\int_a^b f(A_t(g(y)))\,dt$ is smooth in $y$. For the first derivative, the chain rule expresses the derivative in a direction $v$ as the fiber component of $Tf(TA_t(Tg(y,v)))$. This is jointly continuous because the tangent action is jointly continuous. Evaluating at a fixed basis of directions gives joint continuity of the full spatial derivative. On a small closed coordinate ball times the compact integration interval it is bounded, so differentiation under the integral follows from dominated differentiation. The average itself is continuous by joint continuity on the compact time interval. To get all higher derivatives, induct on the required order, applying the same assertion about averages to the action $TA_t$ on the tangent bundle, the smooth observable given by the fiber component of $Tf$, and the smooth map $y\mapsto Tg(y,v)$. The resulting directional derivatives for a basis prove the next order.

Fix $x$ and take $f$ equal near $x$ to a coordinate map, extended smoothly using a bump as above. For $\epsilon>0$ put
$$
P(y)=\frac{1}{\epsilon}\int_0^\epsilon f(A_s(y))\,ds.
$$
The average is smooth. In coordinates at $x$, its derivative is the average of the spatial derivatives of $f\circ A_s$, which tends as $\epsilon\downarrow0$ to the derivative at $s=0$, the identity. Choose $\epsilon$ small enough for invertibility, and use the smooth inverse function theorem to obtain a local inverse $J$ to $P$.

For $y$ in this neighborhood, the action law writes $P(A_t(y))$ as the average of $f(A_s(y))$ over $[t,t+\epsilon]$. The integrand is continuous in time. The fundamental theorem of calculus gives its derivative at zero as $(f(A_\epsilon(y))-f(y))/\epsilon$. For $t$ near zero the orbit stays in the inverse neighborhood, so applying $J$ and the chain rule gives the velocity at zero,
$$
V(y)=DJ_{P(y)}\left(\frac{f(A_\epsilon(y))-f(y)}{\epsilon}\right).
$$
This is a smooth section there by smoothness of $J,P,f,A_\epsilon$. Such local sections agree on overlaps because they compute the derivative of the same orbit at zero. They define a smooth global field. Using $A_{t+h}(x)=A_h(A_t(x))$, the velocity along each orbit at time $t$ is $V(A_t(x))$, as required.

## Lean statements

`OMA.S_mo_512153.main` states the flow conclusion and `OMA.solution` constructs the field. `ActionAverage.tangent_joint` proves joint continuity on the tangent bundle, `ActionAverage.smooth_average_order` establishes smoothness of averages order by order, and `ActionAverage.generator_at` obtains their local generator. `Sprint.integral_of_zero` transfers the velocity formula to every time. [Audited statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030012/results/mo-512153/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030012/results/mo-512153/proof.lean).
