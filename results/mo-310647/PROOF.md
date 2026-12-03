# A non-Polish compact-open function space with a finer Polish group topology

There is a Tychonoff space $X$ for which $C_k(X)$, the additive group of continuous real functions with compact-open topology, is not Polish. The same group admits a finer Polish group topology.

## The space and its compact sets

Let $X$ consist of a point $*$ and disjoint finite blocks $B_n$ of size $n+1$. Points in the blocks are isolated. A set containing $*$ is a neighborhood of $*$ if its complement meets the blocks in proportions tending to zero. These neighborhoods are closed as well as open, and separate $*$ from any other point. Thus $X$ is zero-dimensional and Tychonoff.

Every compact subset of $X$ is finite. If it met infinitely many blocks, choose one of its points from each of infinitely many blocks. This chosen set is closed in $X$, because at most one point per block was removed from its complement, and it is an infinite discrete subset. If the original set were compact, this closed subspace would be compact, which is impossible. It follows that the compact-open topology on $C(X,\mathbb R)$ is the pointwise topology.

## The finer topology

For any functions $f,g$ on $X$ let $d_n(f,g)$ be the average on $B_n$ of $\min(1,|f-g|)$. Continuity of $f$ is exactly $d_n(f,f(*))\to0$. One implication follows by bounding the average on the exceptional points by their proportion and bounding the remaining terms by an arbitrarily small threshold. The other follows since the proportion of points with $|f-f(*)|\ge\epsilon$ is at most $d_n(f,f(*))/\min(1,\epsilon)$.

On the group of continuous functions use the translation-invariant metric

$$
d(f,g)=\max\bigl(|f(*)-g(*)|,\sup_n d_n(f,g)\bigr).
$$

The metric controls every coordinate and therefore gives a finer group topology. A Cauchy sequence converges coordinatewise, since each block is finite. Passing the common Cauchy bound to each block of the coordinatewise limit proves convergence in $d$. The limit is continuous, since the deviations from its value at $*$ have arbitrarily small tail bounds inherited from the sequence. Rational-valued functions taking one fixed rational value off finitely many blocks, including at $*$, form a countable dense family by the vanishing average condition. Hence this metric is complete and separable.

## The compact-open topology is not Polish

For each $N$, take the set of continuous functions satisfying $d_n(f,f(*))\le1/2$ for all $n\ge N$. It is closed in the pointwise topology and has empty interior. Given any finite collection of pointwise constraints, a block beyond $N$ can be chosen disjoint from the constrained coordinates. Change the function on that whole block to $f(*)+1$, preserving continuity and the constraints, and violate the bound on that block. The closed sets cover all continuous functions by the vanishing average condition. The nonempty compact-open space is therefore meager in itself, so it cannot be Polish.

[Source problem on MathOverflow](https://mathoverflow.net/questions/310647)
