# The variation of a jump-free BV derivative vanishes on each level set

Let $u$ be a real-valued BV function on $\mathbb R^n$ with finite distributional derivative $Du$ and zero jump part. Use a representative agreeing with the approximate limit wherever that limit exists. Then for each $p\in\mathbb R$,

$$
|Du|(\{x:u(x)=p\})=0.
$$

## Proof

The diffuse part of the derivative of a BV function is carried by points where the approximate limit exists. Since the jump part vanishes, this holds for $|Du|$. Thus the level set can be read using the approximate-limit representative, and any exceptional assignments on its complement occur in a $|Du|$-null set.

Fix $p$. Take continuous cutoffs $\eta_\epsilon$ with $0\le\eta_\epsilon\le1$, equal to zero at $p$ and equal to one outside $(p-\epsilon,p+\epsilon)$. Set $F_\epsilon(t)=\int_0^t\eta_\epsilon(s)\,ds$. Then $F_\epsilon(0)=0$, $|F_\epsilon(t)|\le|t|$, and $F_\epsilon(t)\to t$. Dominated convergence gives $F_\epsilon(u)\to u$ in $L^1$, so $D(F_\epsilon(u))\to Du$ as distributions.

The BV chain rule gives $D(F_\epsilon(u))=\eta_\epsilon(u)\,Du$. Here the absolutely continuous and Cantor terms both use the approximate-limit representative, and the jump term vanishes by hypothesis. This diffuse chain rule can also be read on coordinate slices: on almost every slice the one-dimensional Stieltjes derivative satisfies the ordinary chain rule away from jumps, and the slice derivatives integrate to the coordinate measures of $Du$.

By dominated convergence against the finite measure $|Du|$, the right side converges to $1_{\{u\ne p\}}\,Du$ as a vector measure. Uniqueness of the distributional limit yields $Du=1_{\{u\ne p\}}\,Du$. Its restriction to the level set is zero as a vector measure, hence its total variation on that set is zero.

[Source problem on MathOverflow](https://mathoverflow.net/questions/389436)
