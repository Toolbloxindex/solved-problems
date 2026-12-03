# The integer path embeds in the real line with unit edge lengths

## Source and exact scope

Anton Petrunin's problem asks whether a uniform polynomial bound on the sizes of graph-distance balls in a connected infinite graph guarantees a map into a Euclidean space with uniform positive separation of distinct vertices and Euclidean distance at most $1$ between adjacent vertices. [MathOverflow problem](https://mathoverflow.net/questions/440451)

The integer path has vertex set $\mathbb Z$ and undirected edges $\{a,a+1\}$ for $a\in\mathbb Z$. It is infinite, and stepping from any vertex $a$ toward any vertex $b$ gives a path of length $|a-b|$. Each edge changes the coordinate by one, so no shorter path can reach $b$ from $a$. Thus for every $R\ge 0$, the ball of radius $R$ about any vertex has $2\lfloor R\rfloor+1$ vertices, bounded by the polynomial $2R+1$.

The theorem gives an embedding for this special case in Euclidean dimension one. On the real line, distinct integer vertices are more than half a unit apart, and each pair of successive vertices is exactly one unit apart.

The Lean proof uses the statement submitted by @Genbox in the upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`.

**Theorem.** Let $\iota\colon\mathbb Z\to\mathbb R$ be the usual inclusion. For all $a,b\in\mathbb Z$ with $a\ne b$,
$$
\tfrac12<|\iota(a)-\iota(b)|.
$$
For every $a\in\mathbb Z$,
$$
|\iota(a+1)-\iota(a)|=1.
$$

## Proof

Fix distinct integers $a$ and $b$. By totality of the integer order, $b\le a$ or $a\le b$. In the first case, $a-b$ is nonnegative, and $a\ne b$ makes it nonzero. A positive integer is at least $1$, so $|a-b|=a-b\ge 1$. In the second case, $a-b$ is nonpositive, and $b-a$ is a positive integer by the same distinctness hypothesis. Thus $|a-b|=b-a\ge 1$. Lean's `omega` tactic verifies these integer inequalities after rewriting the absolute value according to the sign of $a-b$.

The inclusion of the integers into the reals preserves order, subtraction, absolute value and the constant $1$. Hence the integer inequality $1\le |a-b|$ gives $1\le |\iota(a)-\iota(b)|$. The closed numerical comparison $\tfrac12<1$ over the reals is machine-checked by `norm_num`. Transitivity gives the required strict separation.

For any integer $a$, the inclusion preserves addition, so $\iota(a+1)=\iota(a)+1$. Subtracting $\iota(a)$ leaves $1$, and the distance is $|1|$. After rewriting the cast and cancelling the common summand, Lean machine-checks the closed real equality $|1|=1$ by numerical normalization. The calculation applies to every integer $a$.

## Lean statements

- `OMA.S_mo_440451.main` states the strict separation bound for all distinct integers and the exact distance between each integer and its successor. [Lean statement](statement.lean)
- `mo_440451_integer_gap` proves the lower bound of $1$ on the real distance between any two distinct integers. [Lean proof](proof.lean)
- `OMA.solution` proves both assertions of `OMA.S_mo_440451.main`. [Lean proof](proof.lean)
