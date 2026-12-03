# A counterexample to inferring paracompactness from vector-bundle metrics

## Source and exact scope

[MathOverflow problem](https://mathoverflow.net/questions/149138) (2013).

**Counterexample.** There is a Hausdorff nonparacompact space on which every real vector bundle of any fixed finite rank admits a continuous positive definite inner product on its fibers. The written construction gives a global frame for each of these bundles.

## Proof

### The base space

Take countably infinitely many disjoint copies of the ordinal interval $[0,\omega_1]$ in its order topology, and add a point $p$. Each column is open, with its given topology. A neighborhood of $p$ must contain all points below $\omega_1$ in each sufficiently late column. These rules describe a Hausdorff topology, since each single column is clopen, its complement contains a neighborhood of $p$, and the ordinal topology is Hausdorff.

The set of column tips is closed. No open neighborhood of $p$ can be disjoint from an open neighborhood of all tips. In any sufficiently late column the first contains all points below the tip, and the second contains a tail approaching the tip. Thus the base is not normal, so it cannot be paracompact Hausdorff.

### A property of the ordinal interval

Any continuous map from an ordinal tail below $\omega_1$ into a metric space is eventually constant. If every tail contained a pair of images at distance at least some fixed $\varepsilon>0$, choose such pairs successively, with each pair above the previous one. The two sequences then approach the same countable supremum below $\omega_1$, contradicting continuity there. Consequently for every positive integer $k$ a tail has image diameter at most $1/k$. The supremum of these countably many tail bounds is still countable, and its tail has constant image.

### A frame on the entire base

For a fixed bundle, choose a trivialization near $p$. It trivializes every sufficiently late punctured column. In such a column choose another trivialization near its tip. The transition from the tip coordinates to the coordinates near $p$ is a continuous map from a punctured ordinal tail into the invertible real matrices. It is eventually constant by the preceding property, with an invertible value. Using that constant matrix to modify the tip coordinates extends the frame from the punctured column continuously over the tip. These extensions leave the whole frame unchanged on an open neighborhood of $p$.

On each of the finitely many earlier columns, local trivializations have a finite disjoint clopen refinement. Indeed the ordinal interval is compact with a clopen basis, so first take a finite clopen subcover and then subtract the earlier members of the cover from each member. Choosing one frame on each resulting piece trivializes that column.

The frames on the early columns, the late columns, and the neighborhood of $p$ now give a continuous global trivialization. Transporting the Euclidean inner product through it gives the required bundle metric.

## Lean statements

- `OMA.S_mo_149138.main` states the proposed implication from bundle metrics to paracompactness. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030014/results/mo-149138/statement.lean).
- `OMA.disproof` constructs the Hausdorff space and supplies the metrics. [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030014/results/mo-149138/proof.lean).
