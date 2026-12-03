# Matrix identities for first-passage times on $K_3$

## Source and exact scope

Sandra Wollish’s MathOverflow problem asks for graphs and random graph models whose first-passage-time distributions have been computed analytically. It identifies complete graphs as elementary examples and asks about other models, including scale-free networks. [Source problem](https://mathoverflow.net/questions/218699)

The statement submitted by @Genbox appears in the upstream Lean repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`. The two identities are a supporting result for the problem, giving the matrix calculation behind first passage on the complete graph $K_3$ with one fixed target.

For the fixed real matrix below, both row sums of its $k$th power equal one half raised to the $k$th power. The drop in that common row sum from one power to the next equals the new row sum. Both assertions hold for every nonnegative integer $k$.

**Theorem.** Let $Q$ be the real matrix indexed by $\{0,1\}$ with $Q_{00}=Q_{11}=0$ and $Q_{01}=Q_{10}=1/2$. Let $\mathbf{1}$ be the column vector with both entries equal to $1$, and set $a=1/2\in\mathbb{R}$. Then for every $k\in\mathbb{N}$,

$$
Q^k\mathbf{1}=a^k\mathbf{1}
\qquad\text{and}\qquad
a^k-a^{k+1}=a^{k+1}.
$$

For the random-walk interpretation, let $T$ be the first time a simple random walk on $K_3$ hits the fixed target, starting at either of the other vertices. Each step before the hit chooses uniformly between the two neighbors. Indexing the two non-target vertices by $0$ and $1$, $Q$ records the transitions between them. The entry $(Q^k)_{ij}$ sums the probabilities of $k$-step paths from $i$ to $j$ that avoid the target. Its row sum is therefore $\Pr(T>k)=a^k$ for a walk started at $i$. The events $\{T>k+1\}$ and $\{T>k\}$ are nested, so their probabilities differ by $\Pr(T=k+1)=a^{k+1}$. Since $a^k$ tends to zero, these probabilities give the full distribution for either starting vertex.

## Proof

First compute $Q\mathbf{1}$ coordinatewise. At index $0$ the product is $0\cdot 1+a\cdot 1=a$, and at index $1$ it is $a\cdot 1+0\cdot 1=a$. Lean checks the equality $(Q\mathbf{1})_i=a$ for both $i\in\{0,1\}$ by expanding each dot product as a two-term sum and normalizing the arithmetic over $\mathbb{R}$. This gives $Q\mathbf{1}=a\mathbf{1}$.

We prove the matrix identity by induction on $k$. The zeroth matrix power is the identity matrix and $a^0=1$, so both sides are $\mathbf{1}$. Suppose $Q^k\mathbf{1}=a^k\mathbf{1}$. Write $Q^{k+1}=QQ^k$. Applying a matrix product to a vector is the same as applying the two matrices in succession, by associativity and distribution over the finite sums. A real scalar can be pulled out of a matrix-vector product by linearity in the vector. Thus

$$
Q^{k+1}\mathbf{1}
=Q(Q^k\mathbf{1})
=Q(a^k\mathbf{1})
=a^k(Q\mathbf{1})
=a^k(a\mathbf{1})
=a^{k+1}\mathbf{1}.
$$

For the scalar identity, let $k$ be any nonnegative integer. The successor-power rule gives $a^{k+1}=a^ka$, and $1-a=a$. Thus

$$
a^k-a^{k+1}
=a^k-a^ka
=a^k(1-a)
=a^ka
=a^{k+1}.
$$

Lean checks this algebra by ring normalization after expanding the successor power.

## Lean statements

- `OMA.S_mo_218699.main` states the matrix-vector identity and the scalar difference identity for all nonnegative integer powers. [Lean statement](statement.lean)
- `OMA.solution`, credited to @Toolbloxindex, proves the conjunction by the two-coordinate calculation, induction, and ring normalization. [Lean proof](proof.lean)
