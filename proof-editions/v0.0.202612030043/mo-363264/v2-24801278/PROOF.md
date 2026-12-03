# A counterexample to the successor-cardinal criterion for full-support product distributivity

## Source and exact scope

The source problem asks whether the full-support product of the positive-indexed posets in a sequence is $|P_0|$-distributive whenever each successor factor $P_{n+1}$ is $|P_n|^+$-distributive. The catalogue credits skew for the source problem. [MathOverflow problem 363264](https://mathoverflow.net/questions/363264)

The Lean statement comes from the upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6` (statement credited to @futurum-dev).

In the forcing order, $q\le p$ means that $q$ is stronger than $p$. A subset $D$ of a poset $P$ is dense if for every $p\in P$ there is some $q\le p$ in $D$. It is open if it is downward closed. For a cardinal $\kappa$, the statement uses the convention that $P$ is $\kappa$-distributive if every family of dense open subsets indexed by a set $I$ with $|I|<\kappa$ has dense intersection. The notation $\lambda^+$ denotes the successor cardinal of $\lambda$. The product has a coordinate at every positive integer and uses the coordinatewise order.

Each poset after the first can meet the distributivity requirement set by the size of its predecessor, yet the product of those later posets can fail distributivity at the size of the first poset. Lean proves this for posets and families of dense open sets indexed by types in its lowest type universe. The sequence gives a full negative answer to the source problem.

**Counterexample.** There exists a sequence $(P_n)_{n\in\mathbb N}$ of posets in Lean's lowest type universe such that for every $n\in\mathbb N$, the poset $P_{n+1}$ is $|P_n|^+$-distributive, but the full-support product $\prod_{n>0} P_n$ is not $|P_0|$-distributive.

## Proof

### The factors

Let $A$ be a set of cardinality $\aleph_0^+$, the successor of $\aleph_0$. Such a set is uncountable, since a countable set has cardinality at most $\aleph_0$. Let $E$ be the natural numbers with the equality order. For any set $B$, let $C(B)$ be the set of countable partial functions from $B$ to the two Boolean values $\{\mathrm{false},\mathrm{true}\}$. A condition is represented by its countable, single-valued graph in $B\times\{\mathrm{false},\mathrm{true}\}$. Order these graphs by reverse inclusion, so $q\le p$ means that $q$ extends $p$.

Take $P_0=\mathcal P(A)$ with the inclusion order, $P_1=E$, $P_2=C(A)$, and $P_n=E$ for every $n\ge 3$.

### Distributivity of the successor factors

The equality-ordered poset $E$ is $\kappa$-distributive for every cardinal $\kappa$. Indeed, if $D$ is dense, then for every $p\in E$ density gives $q\le p$ in $D$. The order forces $q=p$, so every point belongs to $D$. Any intersection of such sets is therefore all of $E$ and is dense.

We show that $C(B)$ is $\kappa$-distributive whenever $\kappa\le\aleph_0^+$. First, if $(p_m)_{m\in\mathbb N}$ is a decreasing sequence of conditions, its graphs are increasing under inclusion. Their union is countable by countability of a countable union of countable sets. If two graph entries with the same first coordinate occur at stages $m$ and $n$, they both occur at stage $\max(m,n)$. Single-valuedness at that stage makes their second coordinates equal. Thus the union is a condition and a lower bound of the sequence.

Now let $(D_j)_{j\in J}$ be a family of dense open subsets of $C(B)$ with $|J|<\kappa$, and let $p\in C(B)$ be arbitrary. Since $|J|<\aleph_0^+$, the defining property of the successor cardinal gives $|J|\le\aleph_0$. Fix an injection $e:J\to\mathbb N$. Starting at $p_0=p$, construct $p_{m+1}$ as follows. If $m=e(j)$ for some $j$, that $j$ is unique and density of $D_j$ gives a choice of $p_{m+1}\le p_m$ in $D_j$. Otherwise take $p_{m+1}=p_m$. The construction uses classical choice and produces a decreasing sequence. Its union $q$ is a condition below $p$. For each $j$ we have $q\le p_{e(j)+1}\in D_j$, so downward closure puts $q$ in $D_j$. This supplies a member of the intersection below every starting $p$, as required.

In the sequence of factors, only $P_2$ needs this second argument. The map from $E$ to $\mathbb N$ taking each element to its underlying natural number is injective, so $|P_1|\le\aleph_0$. By monotonicity of cardinal successor, $|P_1|^+\le\aleph_0^+$, and $P_2=C(A)$ is $|P_1|^+$-distributive. For $n=0$ and all $n\ge 2$, the factor $P_{n+1}$ is $E$, so its distributivity holds at the required cardinal $|P_n|^+$.

### Failure of distributivity in the product

Write $P=\prod_{n>0}P_n$. For each $a\in A$, define
$$
D_a=\{p\in P : a\text{ belongs to the domain of the }P_2\text{ coordinate of }p\}.
$$
Each $D_a$ is dense. Given $p\in P$, keep its $P_2$ coordinate if it already assigns a value at $a$. Otherwise adjoin the pair $(a,\mathrm{false})$ to its graph. Adding one pair preserves countability, and the absence of an old entry at $a$ preserves single-valuedness. Replacing just that coordinate by the resulting extension gives a product condition below $p$ in $D_a$. Also, every stronger product condition extends the graph at $P_2$, so it preserves an assignment at $a$. Thus $D_a$ is open.

Cantor's theorem gives $|A|<|\mathcal P(A)|=|P_0|$, so this family is small enough to test $|P_0|$-distributivity. If its intersection were dense, there would be a condition $q$ in the intersection below the product condition with the empty graph at $P_2$ and $0$ at every other coordinate. The graph at $P_2$ in $q$ would then have first-coordinate projection equal to $A$. This projection is countable as the image of a countable set, contradicting the uncountability of $A$. The sequence therefore satisfies every successor-factor hypothesis and fails the required product conclusion.

## Lean statements

- `OMA.S_mo_363264.forcingDense` defines density by the existence of a stronger condition in the set below each starting condition. `OMA.S_mo_363264.distributive` requires dense intersection for families of dense lower sets with index cardinality strictly below the given bound.
- `OMA.S_mo_363264.main` states the negation of the universal implication for sequences of posets. Its product is indexed by $n\in\mathbb N$ with factor $P_{n+1}$, so the proof's coordinate $1$ corresponds to $P_2$. `OMA.solution` takes the type of `OMA.S_mo_363264.main` and proves it using the sequence `factors`.
- The private declarations in `OMA.Mo363264` implement the witness. `DiscreteNat` is the equality-ordered copy of $\mathbb N$, `Conditions` is the poset of countable single-valued Boolean graphs, `Index` represents $\aleph_0^+$, and `factors` defines the sequence.
- `discrete_distributive` proves distributivity at every cardinal for `DiscreteNat`. `lower_bound` takes the union of a decreasing sequence in `Conditions`, and `conditions_distributive` uses that bound to meet the dense sets. `factors_distributive` verifies every successor-factor hypothesis.
- `extend` gives a stronger graph assigning a value at a specified point. `product_not_distributive` uses it to prove density of the coordinate requirements and derives the contradiction from a condition in their intersection.

[Lean statement](statement.lean) · [Lean proof](proof.lean)
