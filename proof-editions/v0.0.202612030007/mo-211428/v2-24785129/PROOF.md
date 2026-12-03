# An injective real $L^\infty$ space with no Banach predual

## Source and exact scope

[MathOverflow problem](https://mathoverflow.net/questions/211428) (2015).

**Theorem.** There is a measure space whose real $L^\infty$ space has the following two properties. Every norm-one bounded real-linear map from a subspace of a real Banach space into this $L^\infty$ extends to the whole Banach space with norm one. The space admits no bounded real-linear isomorphism with bounded inverse to the continuous dual of a real Banach space.

## Proof

### A measure from Baire category

Use the space of sequences $x=(x_n)_{n\ge0}$ of finite subsets of the natural numbers with $|x_n|\le n+1$. Basic neighborhoods fix a finite initial segment and require the coordinates after that segment to contain the values of a finite list of prescribed functions $\mathbb N\to\mathbb N$. Starting the tail sufficiently far out makes room for those requirements. The space is Baire: when meeting a sequence of dense opens, successively extend the fixed segment and retain all previously imposed tail requirements. The resulting infinite sequence satisfies each chosen basic neighborhood. On sets with the Baire property take the measure assigning zero to meager sets and infinity to all others. Countable additivity follows from the countable-union property of meager sets.

Every uncountable family of positive-measure sets has positive intersections of arbitrarily large finite subfamilies. Indeed each such set agrees up to a meager set with a nonempty open set. For a prescribed finite size $M$, choose basic neighborhoods inside the opens and extend each fixed segment so the tail can carry $M$ times its list size. Countably many possibilities for the finite segment and list size allow $M$ choices with the same segment and size. Their requirements can then be imposed together. Their intersection contains a nonempty open set, so remains nonmeager after discarding the finitely many exceptional meager sets. In particular every disjoint family modulo null sets of positive sets is countable. By taking a maximal disjoint family of positive pieces of any family of measurable sets, one sees that a countable subfamily covers every member modulo null sets.

This last property gives essential suprema of uniformly bounded families of functions: use rational upper-level sets and their countable subfamilies. Given a family of closed balls with pairwise distance between centers at most the sum of their radii, take the essential supremum of their lower pointwise envelopes. One may truncate at constant bounds from a fixed ball. The result lies below every upper pointwise envelope and gives a common point of the balls. To extend a contraction from a subspace by one vector, place the value of the new vector in the balls centered at the existing values with radii the distances from the new vector to their corresponding inputs. The pairwise inequalities follow from contractivity. Iterating this extension by Zorn's lemma gives the norm-one extension property.

### No isomorphism to a dual space

For each coordinate $n$, at most $n+1$ of the sets $\{x:m\in x_n\}$ can contain a given point. If $\phi$ is a bounded linear functional on this $L^\infty$ space, the sum, over any finite set of $m$, of the norms of its restrictions to functions supported on these sets is at most $(n+1)\|\phi\|$. For each term choose a nearly norm-maximizing supported function with sign making its evaluation positive. Their sum has norm at most $n+1$. For any countable list of functionals, therefore choose $f(n)$ such that the sum of the first $n+1$ restricted norms at the set $\{x:f(n)\in x_n\}$ is at most $1/(n+1)$. The nonempty open set requiring $f(n)\in x_n$ at every $n$ annihilates each functional on its supported functions, by taking arbitrarily large $n$.

Suppose $T:L^\infty\to E^*$ is an isomorphism. Recursively along the first uncountable ordinal, choose positive sets $A_i$ whose supported functions annihilate all earlier evaluations through $T$. Choose a unit test vector $e_i\in E$ for which $|T(1_{A_i})(e_i)|$ exceeds a fixed positive constant, possible because $\|1_{A_i}\|=1$ and $T^{-1}$ is bounded. The earlier evaluations at each stage form a countable list, so the preceding construction applies.

In any finite subfamily, replace $A_i$ by the part outside all later sets in that subfamily. These parts are disjoint. The portion removed from $A_i$ is a finite union of pieces supported on later sets, and each later set annihilates evaluation at $e_i$. Thus that evaluation is unchanged. For each finite family their images under $T$ are bounded in $E^*$, and all signed sums are bounded by $\|T\|$. Compactness of products of weak-star compact balls extends these finite choices to a family satisfying every evaluation and signed-sum constraint: each constraint is weak-star closed and every finite set of constraints is attained by such disjointification. Pulling back gives an uncountable family in $L^\infty$ with norms uniformly bounded below and with all finite signed sums uniformly bounded. This is impossible. The sets where the functions exceed half the lower bound in absolute value have positive intersections of arbitrarily large finite size. On a positive part of each intersection all the signs can be fixed simultaneously, forcing one signed sum to exceed the uniform bound. This proves that $T$ cannot exist.

## Lean statements

- `OMA.S_mo_211428.main` states real injectivity and the absence of a real Banach predual up to isomorphism. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030014/results/mo-211428/statement.lean).
- `OMA.solution` constructs the measure and proves both properties. [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030014/results/mo-211428/proof.lean).
