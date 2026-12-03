# The variation of a jump-free BV derivative vanishes on each level set

## Source and exact scope

[MathOverflow problem](https://mathoverflow.net/questions/389436) (2021).

**Theorem.** Let $n\ge1$ and let $u\in L^1(\mathbb R^n;\mathbb R)$ have a finite vector measure $Du$ as its distributional derivative. Assume $|Du|$ gives measure zero to the approximate jump set. Use a representative agreeing with the approximate limit wherever that limit exists. Then for each $p\in\mathbb R$,

$$
|Du|(\{x:u(x)=p\})=0.
$$

## Proof

The diffuse part of the derivative of a BV function is carried by points where the approximate limit exists. Since the jump part vanishes, this holds for $|Du|$. Use a Borel representative of the approximate limits for the measure calculation. It agrees with the prescribed representative outside a $|Du|$-null set.

Fix $p$. Take continuous cutoffs $\eta_\epsilon$ with $0\le\eta_\epsilon\le1$, equal to zero at $p$ and equal to one outside $(p-\epsilon,p+\epsilon)$. Set $F_\epsilon(t)=\int_0^t\eta_\epsilon(s)\,ds$. Then $F_\epsilon(0)=0$, $|F_\epsilon(t)|\le|t|$, and $F_\epsilon(t)\to t$. Dominated convergence gives $F_\epsilon(u)\to u$ in $L^1$, so $D(F_\epsilon(u))\to Du$ as distributions.

The BV chain rule gives $D(F_\epsilon(u))=\eta_\epsilon(u)\,Du$. Here the absolutely continuous and Cantor terms both use the approximate-limit representative, and the jump term vanishes by hypothesis. This diffuse chain rule can also be read on coordinate slices: on almost every slice the one-dimensional Stieltjes derivative satisfies the ordinary chain rule away from jumps, and the slice derivatives integrate to the coordinate measures of $Du$.

By dominated convergence against the finite measure $|Du|$, the right side converges to $1_{\{u\ne p\}}\,Du$ as a vector measure. Uniqueness of the distributional limit yields $Du=1_{\{u\ne p\}}\,Du$. Its restriction to the Borel representative’s level set is zero as a vector measure, hence its total variation there is zero. The level set of the prescribed representative differs only within a $|Du|$-null set, so it has zero outer variation as well.

The checked argument disintegrates each coordinate derivative into one-dimensional slice derivatives. It shows a jump on almost every slice would give a full approximate jump at that point. With such jumps excluded for the slice derivative measures, one-dimensional locality gives zero variation on the slice level sets. Taking common measurable null envelopes for the coordinate variations gives the stated outer-measure conclusion.

## Lean statements

- `OMA.S_mo_389436.main` states the integrability, finite weak derivative, jump and representative hypotheses. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030008/results/mo-389436/statement.lean).
- `OMA.solution` proves zero variation by coordinate slicing and null envelopes. [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030008/results/mo-389436/proof.lean).
