# Convexity cannot return inside a nonconvex enclosing orbit

Consider the complex vector field
$$
R(z)=i\alpha z+\sum_j\frac{c_j}{z-r_j},
$$
where the parameters are real. Combine summands at a common pole and omit zero residues. Among regular simple closed trajectories that enclose every zero and every pole, a convex trajectory cannot lie strictly inside a nonconvex one. Convexity refers to the bounded interior.

## The turning rate

The velocity of an enclosing trajectory is nonzero everywhere. Along a parametrization $z(t)$ with $z'=R(z)$, differentiate once more to obtain
$$
\frac{d}{dt}\arg z'(t)=\operatorname{Im}\frac{z''(t)}{z'(t)}
=\operatorname{Im}R'(z(t)).
$$
The tangent direction of a smooth convex Jordan boundary turns with constant weak sign. One direct way to see the sign is to fix an interior point. At each boundary point the tangent line supports the convex body, so the interior point lies strictly on one side of the directed tangent. That side is constant by continuity. The second derivative projected onto the inward normal is nonnegative, by the local minimum of the corresponding linear functional, giving the asserted sign of the turning rate.

## Propagating the sign to the exterior

Let $K$ be the convex inner interior and choose the sign $\sigma\in\{1,-1\}$ so that $\sigma\operatorname{Im}R'\ge0$ on its boundary. All poles of $R'$ belong to $K$. For any $p\in K$, the coordinate $u=1/(z-p)$ turns the exterior of $K$, with infinity included, into a bounded region. The function $R'(p+1/u)$ is holomorphic there and extends holomorphically to $u=0$ with value $i\alpha$. The minimum principle for the harmonic function $\sigma\operatorname{Im}R'$ extends the sign throughout the exterior. In particular it holds along the outer trajectory.

## Constant turning sign forces convexity

For a regular simple closed planar curve, the total tangent turning is $2\pi$ or $-2\pi$. Orient the outer trajectory so that its tangent angle is nondecreasing. Over a full period beginning at any point, its angle increases by $2\pi$. Project the displacement from that point onto the left normal to its tangent. The derivative of the projection is speed times the sine of the tangent-angle increment. It is nonnegative during the first half turn and nonpositive during the second. Since the projection starts and ends at zero, it is nonnegative throughout the period. Every tangent line is therefore a supporting line for the trace.

Each corresponding open supporting half-plane contains the whole bounded interior. To see the strict containment, minimize the supporting linear functional on the closed interior. Its minimum cannot lie at an interior point, and the trace gives the boundary minimum. For any two interior points, their joining segment stays strictly in every such half-plane and cannot meet the trace, because each boundary point lies on its own supporting line. The segment belongs to the bounded component, proving convexity of the outer interior.

[Source problem](https://mathoverflow.net/questions/390620)
