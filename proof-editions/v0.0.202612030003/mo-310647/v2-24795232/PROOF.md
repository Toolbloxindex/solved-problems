# A counterexample with a finer Polish topology on a compact-open function group

## Source and exact scope

[MathOverflow problem](https://mathoverflow.net/questions/310647) (2018).

**Counterexample.** There is a Tychonoff space $X$ for which $C_k(X)$, the additive group of continuous real functions with compact-open topology, is not Polish. The same additive group admits a finer topology that is Polish and makes addition and inversion continuous.

## Proof

### The space and its compact sets

Let $X$ consist of a point $*$ and disjoint finite blocks $B_n$ of size $n+1$. Points in the blocks are isolated. A set containing $*$ is a neighborhood of $*$ if its complement meets the blocks in proportions tending to zero. These neighborhoods are closed as well as open, and separate $*$ from any other point. Thus $X$ is zero-dimensional and Tychonoff.

Every compact subset of $X$ is finite. If it met infinitely many blocks, choose one of its points from each of infinitely many blocks. This chosen set is closed in $X$, because at most one point per block was removed from its complement, and it is an infinite discrete subset. If the original set were compact, this closed subspace would be compact, which is impossible. It follows that the compact-open topology on $C(X,\mathbb R)$ is the pointwise topology.

### The finer topology

For any functions $f,g$ on $X$ let $d_n(f,g)$ be the average on $B_n$ of $\min(1,|f-g|)$. Continuity of $f$ is exactly $d_n(f,f(*))\to0$. One implication follows by bounding the average on the exceptional points by their proportion and bounding the remaining terms by an arbitrarily small threshold. The other follows since the proportion of points with $|f-f(*)|\ge\epsilon$ is at most $d_n(f,f(*))/\min(1,\epsilon)$.

On the group of continuous functions use the translation-invariant metric

$$
d(f,g)=\max\bigl(|f(*)-g(*)|,\sup_n d_n(f,g)\bigr).
$$

The metric controls every coordinate and therefore gives a finer topology. The truncated distance obeys the triangle inequality, so the translation-invariant metric makes addition and inversion continuous. A Cauchy sequence converges coordinatewise, since each block is finite. Passing the common Cauchy bound to each block of the coordinatewise limit proves convergence in $d$. The limit is continuous, since the deviations from its value at $*$ have arbitrarily small tail bounds inherited from the sequence. Rational-valued functions taking one fixed rational value off finitely many blocks, including at $*$, form a countable dense family by the vanishing average condition. When approximating $f$, choose the common rational value close to $f(*)$ and approximate each of the finitely many remaining coordinates by a rational. The vanishing block averages control the rest uniformly. Hence the metric is complete and separable.

### The compact-open topology is not Polish

For each $N$, take the set of continuous functions satisfying $d_n(f,f(*))\le1/2$ for all $n\ge N$. It is closed in the pointwise topology and has empty interior. Given any finite collection of pointwise constraints, a block beyond $N$ can be chosen disjoint from the constrained coordinates. Change the function on that whole block to $f(*)+1$, preserving continuity and the constraints, and violate the bound on that block. The closed sets cover all continuous functions by the vanishing average condition. The nonempty compact-open space is therefore meager in itself, so it cannot be Polish.

## Lean statements

- `OMA.S_mo_310647.main` states the proposed implication for a Tychonoff space with a finer Polish additive group topology. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030012/results/mo-310647/statement.lean).
- `OMA.disproof` constructs the space and finer metric and proves meagerness in the compact-open topology. [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030012/results/mo-310647/proof.lean).
