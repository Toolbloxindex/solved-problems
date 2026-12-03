# A Serre fibration that is not exponentiable over its base

In the category of compactly generated spaces defined using compact Hausdorff test spaces, a Serre fibration need not be exponentiable in the slice over its base. The base in this construction is allowed by that category's definition without an additional separation axiom.

## The fibration

Let $C=\mathbb N\cup\{\infty\}$ be the convergent sequence with its limit. Form a quotient $q:Q\to A$ of the topological sum of a main copy of $C$ and one branch copy of $C$ for each $n\in\mathbb N$. Denote the points from the main copy by $a_0,a_1,\ldots,a_\infty$. Identify the limit point of branch $n$ with $a_n$. Identify all copies of the $k$th isolated point in the branches to one point $b_k$. Give $A$ the quotient topology. The domain is compactly generated, and so is the quotient.

Each $b_k$ is open and closed, as can be checked in all copies of the sequence before taking the quotient. The subspace consisting of the $a$ points has precisely the topology of $C$: an open subset in the main sequence extends to an open in $A$ by including all the $b_k$. Consequently every path in $A$ is constant. A path either meets some open and closed singleton $\{b_k\}$, in which case it remains there, or is a path in the totally disconnected $a$ subspace.

Define $f:C\to A$ by $f(k)=b_k$ and $f(\infty)=a_\infty$. This is continuous. A neighborhood of $a_\infty$ contains all sufficiently late $a_n$. If it contains any $a_n$, its inverse image on branch $n$ contains a tail, hence the neighborhood contains a tail of the $b_k$. The map $f$ is a Serre fibration: in a cube homotopy every time path in $A$ is constant, so the initial lift extended constantly in time lifts the whole homotopy.

## Failure to preserve a coequalizer

In the slice over $A$, the map $q$ from $Q$ to the terminal object $A$ is a coequalizer of the two projections from the equivalence relation of pairs with the same $q$-image, given the discrete topology. Quotient topology proves the universal property. Label a point of $Q$ by zero if it belongs to the main copy and one if it belongs to a branch. This is continuous as a map to the discrete two-point space.

On the slice product $Q\times_A C$, the label of the first factor depends only on the second factor $c$. It is zero at $c=\infty$ and one at every finite $c$. Thus the label equalizes the two maps from the product of the relation with $C$. More precisely, it defines a map over $A$ to $A\sqcup A$ by selecting the indicated copy of the base point.

If product with $C$ preserved the coequalizer, this map would descend continuously to $A\times_A C\cong C$. Every $c$ has a preimage in $Q\times_A C$ because $q$ is surjective, so the descended map would yield the label that is zero at $\infty$ and always one on $\mathbb N$. This is discontinuous. Therefore product with $C$ does not preserve this coequalizer and cannot have a right adjoint.

[Source problem on MathOverflow](https://mathoverflow.net/questions/82507)
