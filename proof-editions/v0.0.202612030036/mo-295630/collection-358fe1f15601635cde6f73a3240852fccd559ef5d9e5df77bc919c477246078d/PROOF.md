# The split ℤ-algebra ℤ × ℤ/2ℤ is nonflat, and idempotents annihilated by 2 are closed under addition and negation

## Source and exact scope

The problem posted by user404873 considers an exact sequence $0\to F\to G\to H\to 0$ of group schemes over a base scheme $S$, with exactness taken on the associated fppf sheaves. It asks whether surjectivity on fppf sheaves forces $G\to H$ to be faithfully flat and locally of finite presentation. [MathOverflow problem 295630](https://mathoverflow.net/questions/295630)

The checked result uses the statement from LeftToSolve's open-math-agents repository (commit 7f5e0bbdd1037c502ba75c1568f45719830447b6). Put $A=\mathbb Z\times(\mathbb Z/2\mathbb Z)$ with componentwise ring operations and structure map $\iota(z)=(z,\bar z)$, where $\bar z$ is reduction modulo $2$. Write $\pi_1$ for the first projection.

The first coordinate recovers the original integer under the structure map, and the product fails to be flat over the integers. In any commutative ring in Lean's lowest type universe, adding two idempotents killed by doubling or taking the additive inverse of one preserves both properties. These algebraic conclusions are a supporting result for the problem. The projection gives a section of the associated affine scheme morphism, and the ring identities give closure under the operations used in the group-scheme construction described in the statement file. [Lean statement](statement.lean)

**Theorem.** For every $z\in\mathbb Z$, $\pi_1(\iota(z))=z$. The module $A$ over $\mathbb Z$ is nonflat. For every commutative ring $R$ with carrier in Lean's `Type` and every $x,y\in R$ satisfying $2x=0$, $x^2=x$, $2y=0$, and $y^2=y$, we have

$$
2(x+y)=0,\qquad (x+y)^2=x+y,\qquad 2(-x)=0,\qquad (-x)^2=-x.
$$

Here $2$ in $R$ denotes $1_R+1_R$.

## Proof

The projection identity holds by definition of the first coordinate. Suppose $A$ is flat over $\mathbb Z$. The imported flatness instance makes $A$ torsion-free because $\mathbb Z$ is an integral domain. Thus if an integer scalar annihilates an element of $A$, the scalar or the element is zero.

Take $e=(0,\bar 1)\in A$. Lean's `decide` checks the single equality $2\cdot e=(0,\bar 0)$ in $\mathbb Z\times(\mathbb Z/2\mathbb Z)$. The first coordinate is $2\cdot 0=0$ in $\mathbb Z$. In the second coordinate, whose residue classes are $\bar 0$ and $\bar 1$, the computation is $\bar 2\,\bar 1=\bar 0$.

Torsion-freeness gives $2=0$ in $\mathbb Z$ or $e=0$ in $A$. Lean's `norm_num` rules out the integer equality. Taking second coordinates in $e=0$ gives $\bar 1=\bar 0$ in $\mathbb Z/2\mathbb Z$, which is impossible since those residue classes are distinct. This contradicts flatness.

Now let $R$ and $x,y$ satisfy the hypotheses. Associativity gives $2(xy)=(2x)y=0$, and distributivity gives $2(x+y)=2x+2y=0$. Expanding the square in the commutative ring gives

$$
(x+y)^2=x^2+y^2+2(xy)=x+y.
$$

The last equality uses the two idempotence hypotheses and $2(xy)=0$. Finally, $-x=x-2x=x$. Substituting $x$ for $-x$ gives $2(-x)=2x=0$ and $(-x)^2=x^2=x=-x$.

## Lean statements

- `OMA.S_mo_295630.main` states the projection identity, nonflatness, and the universally quantified ring identities. [Lean statement](statement.lean)
- `mo295630_not_flat` is the private lemma proving the nonflatness of $A$ using $(0,\bar 1)$.
- `OMA.solution` proves the type of `OMA.S_mo_295630.main`, using the private lemma for nonflatness and proving the projection and ring identities directly. [Lean proof](proof.lean)
