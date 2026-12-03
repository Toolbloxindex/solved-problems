# A real-line counterexample to the proposed additive quotients of homeomorphism groups

## Source and exact scope

[AB_IM's MathOverflow problem (2019)](https://mathoverflow.net/questions/346482) asks for a continuous surjective group homomorphism from $\operatorname{Homeo}(\mathbb R^d)$ to either $C(\mathbb R^d,\mathbb R^d)$ or $L^p(\mathbb R^d;\mathbb R^d)$ for some $1\le p<\infty$. Homeomorphisms are composed, continuous maps and homeomorphisms carry the compact-open topology on the maps themselves, and the targets use addition. The $L^p$ spaces are for Lebesgue measure with their norm topology. The audited proposition asserts the disjunction for every natural dimension, including zero. The checked proof uses dimension one.

**Counterexample.** At $d=1$, neither alternative holds. Thus it is false that for every natural $d$ there is either a continuous surjective homomorphism to some $L^p(\mathbb R^d;\mathbb R^d)$ with $1\le p<\infty$ or a continuous surjective homomorphism to $C(\mathbb R^d,\mathbb R^d)$.

## Proof

Let $\Phi$ be a continuous homomorphism from $\operatorname{Homeo}(\mathbb R)$ to either of the additive targets. Suppose first that $g$ has bounded displacement, so $|g(x)-x|\le b$ for all $x$. For $a>0$, write $s_a(x)=ax$. The conjugate $s_a^{-1}gs_a$ has displacement bounded by $b/a$ everywhere. As $a\to\infty$ these conjugates converge to the identity uniformly on compact sets, hence in the compact-open topology. Their images under $\Phi$ all equal $\Phi(g)$ because the target is abelian. Continuity and uniqueness of limits in the Hausdorff target give $\Phi(g)=0$.

For an arbitrary increasing homeomorphism $g$ and $c\ge0$, set
$$
g_c(x)=\max\{x-c,\min\{x+c,g(x)\}\}.
$$
The minimum and maximum of two strictly increasing functions are strictly increasing, so $g_c$ is strictly increasing and continuous. It lies between $x-c$ and $x+c$. For any $y$ these bounds give $g_c(y-c)\le y\le g_c(y+c)$. The intermediate value theorem gives surjectivity, and a continuous strictly increasing bijection of the line is a homeomorphism. Its displacement is bounded by $c$, so $\Phi(g_c)=0$. On a compact set $K$, the continuous function $|g(x)-x|$ is bounded, so for all sufficiently large $c$ the map $g_c$ equals $g$ there. Thus $g_c\to g$ in the compact-open topology and $\Phi(g)=0$.

An injective continuous real map is strictly increasing or strictly decreasing. For the reflection $r(x)=-x$, the relation $r^2=\operatorname{id}$ gives $2\Phi(r)=0$. The targets are real vector spaces, so $\Phi(r)=0$. If $g$ is decreasing then $g\circ r$ is increasing, which gives $0=\Phi(g\circ r)=\Phi(g)$. Consequently every such homomorphism has zero image. Conjugation by the coordinate isomorphism between $\mathbb R$ and the one-coordinate Euclidean space preserves composition and is continuous for the compact-open topologies, since precomposition and postcomposition by this homeomorphism are continuous there. Thus the same result holds in the audited model.

Both targets are nonzero. A nonzero constant gives a continuous map, and that constant multiplied by the indicator of the open unit ball gives a nonzero $L^p$ class because the ball has finite positive Lebesgue measure. Zero image is therefore incompatible with surjectivity in either alternative.

## Lean statements

`OMA.S_mo_346482.main` states the disjunction in each dimension. `mo346482Bounded` and `mo346482Increasing` prove vanishing first for bounded displacement and then for increasing maps. `mo346482Real` treats the reflection, and `OMA.disproof` applies the real-line argument to both nonzero targets in dimension one. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030016/results/mo-346482/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030016/results/mo-346482/proof.lean)
