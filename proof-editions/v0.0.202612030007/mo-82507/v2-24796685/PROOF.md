# A counterexample to exponentiability of Serre fibrations over compactly generated spaces

## Source and exact scope

The [2011 MathOverflow problem](https://mathoverflow.net/questions/82507) asks whether a Serre fibration $f:C\to A$ between compactly generated spaces is exponentiable over $A$. Here compact generation means that maps from compact Hausdorff test spaces detect open sets, with no separation axiom imposed on the spaces tested. The Serre lifting property is against the maps $[0,1]^n\to[0,1]^n\times[0,1]$ given by inclusion at time zero, for every $n\ge0$. Exponentiability means that the categorical product with $C\to A$ in the slice has a right adjoint.

**Counterexample.** There is a Serre fibration between compactly generated spaces that is not exponentiable in this sense.

## Proof

Let $C=\mathbb N\cup\{\infty\}$ with the topology of a convergent sequence. Form a topological sum $Q$ of a main copy of $C$ and one branch copy of $C$ for each $n\in\mathbb N$. Its quotient $q:Q\to A$ sends the main copy to the distinct points $a_n,a_\infty$, sends the limit of branch $n$ to $a_n$, and identifies the copies of the $k$th isolated point in all branches to one point $b_k$. Each copy of $C$ is compact Hausdorff. The sum is compactly generated because the inclusions of the copies detect opens. The quotient is compactly generated because composing the compact test maps into $Q$ with $q$ tests whether the preimage of a subset of $A$ is open.

Each $\{b_k\}$ is open and closed, as its inverse image is open and closed in every copy. The subspace of the $a$ points has precisely the topology of the main copy. Its inclusion from the main copy is continuous, and any open subset of that copy extends to an open in $A$ by including all the $b_k$. Hence every continuous path in $A$ is constant. A path meeting a clopen singleton $\{b_k\}$ stays there by connectedness of the interval. Any other path lies in the totally disconnected subspace of the $a$ points.

Define $f:C\to A$ by $f(k)=b_k$ and $f(\infty)=a_\infty$. To check continuity at $\infty$, an open neighborhood of $a_\infty$ contains some $a_n$ by continuity on the main copy. Its preimage in branch $n$ then contains a tail, so the neighborhood contains a tail of the $b_k$. In any cube homotopy in $A$, the path at each cube point is constant. Extending an initial lift constantly in time therefore gives a continuous lift. This proves that $f$ is a Serre fibration.

In the slice over $A$, regard $q$ as a map from the object $Q\to A$ to the terminal object $A\to A$. It is a coequalizer of the two projections from the equivalence relation of pairs with equal $q$-image, equipped with the discrete topology and mapped to $A$ by their common image. A continuous map from $Q$ that equalizes the projections is constant on the fibers of $q$ and therefore descends uniquely and continuously by the quotient topology. This also proves the slice universal property, since the descended map is over $A$ by surjectivity.

Suppose a product functor $P$ with $f$ had a right adjoint. For an object $V\to A$, let the projections of $P(V)$ go to $V$ and $C$. Define $h:P(Q)\to A\sqcup A$ over $A$ by taking the base point in copy zero if the $Q$-projection is on the main copy, and in copy one otherwise. The label on $Q$ is continuous because the copies are open, so $h$ is continuous. Its label depends only on the $C$-projection: it is zero for $\infty$ and one for any finite index. Indeed these are respectively the types of all $q$-preimages of $a_\infty$ and $b_k$. Naturality of the projection to $C$ shows that $h$ equalizes the two maps from the product of the relation with $C$.

A functor with a right adjoint preserves coequalizers, so $h$ descends along $P(q)$ to a continuous map $m:P(A)\to A\sqcup A$. The object $P(A)$ is isomorphic to $C$ in the slice by the product universal property with a terminal object. To check the label on each point under this isomorphism, choose any $q$-preimage of its image in $A$. The compatible pair of points gives a point of $P(Q)$ by the product universal property evaluated on a one-point space over that base point. The factorization through $m$ therefore gives label zero at $\infty$ and one at every finite index. Reading the copy of the disjoint sum is continuous, but this label function on $C$ is discontinuous at $\infty$. This contradicts the assumed right adjoint.

## Lean statements

OMA.S_mo_82507.main states the proposed exponentiability for every Serre fibration in the specified category. OMA.disproof proves its negation. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030007/results/mo-82507/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030007/results/mo-82507/proof.lean)
