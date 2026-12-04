# The full bilateral shift commutant on $\ell^\infty(\mathbb Z;\mathbb C)$ admits norm-continuous unital representations on infinite-dimensional complex Banach spaces for both algebraic and topological irreducibility

## Source and exact scope

Yemon Choi en a marre asked in 2017 whether the algebra of all bounded operators on $\ell^\infty(\mathbb Z)$ that commute with the bilateral shift has an infinite-dimensional continuous representation that is algebraically irreducible, and whether it has one that is topologically irreducible. [MathOverflow problem](https://mathoverflow.net/questions/275144)

Let $E=\ell^\infty(\mathbb Z;\mathbb C)$ with the supremum norm, and let $S$ act by $(Sx)(n)=x(n-1)$. Write $\mathcal B(E)$ for the algebra of bounded complex-linear operators on $E$ and $B$ for the full commutant of $S$ in $\mathcal B(E)$, with the operator norm. As in the problem, commutation with $S$ is the only restriction on which bounded operators belong to $B$. Because $\mathbb Z$ is discrete, the bounded continuous functions in the Lean statement are exactly the bounded sequences in the problem. Statement credited to @dve22626-wq in the upstream repository at commit `41a9a3ec899b1e04980aa1474f1b8645a9b18524`.

Both questions have affirmative answers. In each case the representation preserves the identity, is continuous for the operator norms, and acts on an infinite-dimensional complex Banach space. Algebraic irreducibility rules out every proper nonzero invariant linear subspace. Topological irreducibility rules out every proper nonzero closed invariant linear subspace. The statements allow separate choices of space and representation.

**Theorem.** Each of the following assertions holds for some infinite-dimensional complex Banach space $X$ and some unital complex-algebra homomorphism $\pi\colon B\to\mathcal B(X)$ that is continuous in the operator norms.

1. If $V$ is a complex linear subspace of $X$ and $\pi(b)v\in V$ for every $b\in B$ and $v\in V$, then $V=\{0\}$ or $V=X$.
2. If $V$ is a closed complex linear subspace of $X$ and $\pi(b)v\in V$ for every $b\in B$ and $v\in V$, then $V=\{0\}$ or $V=X$.

## Proof

### Simultaneous binary patterns

We construct a family $(s_k)_{k\in\mathbb N}$ of binary sequences. For $i\in\mathbb N=\{0,1,2,\ldots\}$ let $c_i=i^2+i$ and use the integer block $[c_i-i,c_i+i]$. If $a<b$, then the last point of block $a$ is
$$
a^2+2a=(a+1)^2-1<b^2,
$$
where $b^2$ is the first point of block $b$. Thus every point belongs to at most one block.

Use the natural-number pairing and unpairing of Lean, together with its encoding and decoding of finite subsets of $\mathbb Z\times\mathbb N$. The pairing has the properties that unpairing the pair of $a,b$ returns $(a,b)$ and that the pair is at least $a$. Decoding the code of a finite set returns that set. To obtain the finite set $P_i$, decode the second component of the unpairing of $i$, using the empty set if decoding fails. Define $s_k(n)=1$ if there is a block $i$ containing $n$ with $(n-c_i,k)\in P_i$, and set $s_k(n)=0$ otherwise. These sequences belong to $E$ since their values lie in $\{0,1\}$.

Fix an arbitrary array $u_k(n)\in\{0,1\}$ indexed by $k\in\mathbb N$ and $n\in\mathbb Z$, and fix $N\in\mathbb N$. Let $P$ consist of the pairs $(n,k)$ with $-N\le n\le N$, $0\le k\le N$, and $u_k(n)=1$. Take $i$ to be the pair of $N$ and the code of $P$. Then $i\ge N$ and $P_i=P$. With $t=c_i$, each $n+t$ for $-N\le n\le N$ lies in block $i$ at offset $n$. If $u_k(n)=1$, membership in $P_i$ gives $s_k(n+t)=1$. If $u_k(n)=0$, block uniqueness rules out a witness from any other block and $(n,k)\notin P_i$, so $s_k(n+t)=0$. This gives
$$
s_k(n+t)=u_k(n)\qquad (0\le k\le N,\ -N\le n\le N).
$$
Taking $N=0$ and the all-ones array shows that $s_0$ takes the value $1$ somewhere.

### Realizing an entire array by one operator

Fix an ultrafilter $\mathcal U$ on $\mathbb N$ extending the tail filter, using the ultrafilter extension theorem. For any sequence of integers $(t_m)_{m\in\mathbb N}$ define
$$
(Lx)(n)=\lim_{m\to\mathcal U}x(n+t_m).
$$
For each $x\in E$ and $n\in\mathbb Z$, the values lie in the closed complex disk of radius $\|x\|_\infty$ centered at zero. This disk is compact, so the ultrafilter of values converges to a point of the disk. Its limit is unique because $\mathbb C$ is Hausdorff. The resulting sequence satisfies $\|Lx\|_\infty\le\|x\|_\infty$. Continuity of addition and scalar multiplication, together with uniqueness of the coordinate limits, shows that $L$ is complex linear. It is therefore a bounded operator of norm at most one. For each $m$ the identities of indices $(n+t_m)-1=(n-1)+t_m$ give the same values in the limits defining $(LSx)(n)$ and $(SLx)(n)$. Thus $L\in B$.

Given the binary array $u$, choose $t_m$ by the finite pattern construction with $N=m$. For each fixed $k,n$, one has $s_k(n+t_m)=u_k(n)$ for every $m\ge k+|n|$. This tail belongs to $\mathcal U$, so its constant value is the coordinate limit. Consequently a single operator $L\in B$ sends every $s_k$ to the prescribed sequence $u_k$.

### A quotient representation of infinite dimension

We first verify the quotient construction used in the proof. Let $A$ be a unital complex Banach algebra with submultiplicative norm, and let $J$ be a proper left ideal. Suppose that $p_i,q_i\in A$ for $i\in\mathbb N$ satisfy
$$
q_i p_i-1\in J\quad\text{for all }i,
\qquad
q_j p_i\in J\quad\text{for }i\ne j.
$$
By Zorn's lemma, $J$ is contained in a maximal proper left ideal $M$. Indeed, a nonempty chain of proper left ideals containing $J$ has a union of the same kind, since its union omits $1$, and the empty chain has $J$ as an upper bound.

The closure of $M$ is a left ideal by continuity of addition and left multiplication. If that closure were all of $A$, there would be a $b\in M$ with $\|1-b\|<1$. The Neumann series $\sum_{r=0}^\infty(1-b)^r$ converges in the complete algebra and is a two-sided inverse for $b$ by the geometric-sum identity. A left ideal containing an invertible element contains $1$. Hence the closure is proper, and maximality gives that $M$ is closed.

The quotient $X=A/M$ by this closed complex subspace is a complex Banach space with the quotient norm. Let $\pi(a)[b]=[ab]$, where brackets denote cosets modulo $M$. This action is well defined by the left ideal property. For every representative $c$ of $x\in X$, the quotient norm and submultiplicativity give $\|\pi(a)x\|\le\|ac\|\le\|a\|\|c\|$. Taking the infimum over representatives gives $\|\pi(a)x\|\le\|a\|\|x\|$. Left multiplication preserves addition and complex scalar multiplication in both variables, and associativity and the unit give $\pi(ab)=\pi(a)\pi(b)$ and $\pi(1)=I_X$. Thus $\pi$ is a continuous unital complex-algebra homomorphism.

If $V\subseteq X$ is a complex linear subspace invariant under every $\pi(a)$, its inverse image under the quotient map is a left ideal. It is a linear subspace containing $M$, and for each $b$ in the inverse image and $a\in A$ it contains $ab$ since $[ab]=\pi(a)[b]\in V$. By maximality it is either $M$ or $A$. Surjectivity of the quotient map then gives $V=\{0\}$ or $X$.

The vector $e=[1]$ is nonzero since $M$ is proper. With $v_i=[p_i]$, the hypotheses on $p_i,q_j$ and the inclusion $J\subseteq M$ give $\pi(q_j)v_j=e$ and $\pi(q_j)v_i=0$ if $i\ne j$. In any finite relation $\sum_{i\in F}\lambda_i v_i=0$, applying $\pi(q_j)$ for $j\in F$ gives $\lambda_j e=0$, hence $\lambda_j=0$. The family $(v_i)$ is therefore linearly independent, so $X$ is infinite-dimensional.

### Applying the quotient construction to the commutant

The space $E$ is Banach in the supremum norm, so $\mathcal B(E)$ is complete in the operator norm. The commutant $B$ is a unital subalgebra and the kernel of the continuous linear map $T\mapsto TS-ST$, so it is closed and is itself a Banach algebra. Let
$$
J=\{a\in B:a s_0=0\},
$$
where $a s_0$ denotes evaluation of the operator $a$ on $s_0$. This is a left ideal because evaluation is linear and $(ba)s_0=b(a s_0)$. It is proper since $s_0\ne 0$.

For each $i$, apply the array realization to the binary target array whose every row is $s_i$. It gives $p_i\in B$ with $p_i s_0=s_i$. For each $j$, apply it to the target array whose $j$-th row is $s_0$ and whose other rows are zero. It gives $q_j\in B$ with $q_j s_j=s_0$ and $q_j s_i=0$ for $i\ne j$. Thus $(q_i p_i-1)s_0=0$, and $(q_j p_i)s_0=0$ when $i\ne j$. These are exactly the two conditions on products modulo $J$. The quotient construction gives a continuous unital representation on an infinite-dimensional complex Banach space, irreducible among all invariant linear subspaces. Every closed invariant linear subspace is in particular an invariant linear subspace, so the same representation also meets the second condition.

## Lean statements

- `OMA.S_mo_275144.BoundedSequences`, `OMA.S_mo_275144.bilateralShift`, and `OMA.S_mo_275144.shiftCommutant` define the sequence space, the predecessor shift, and the full commutant. `OMA.S_mo_275144.hasIrreducibleRepresentation` states the existence of the representation with the chosen condition on invariant subspaces. `OMA.S_mo_275144.main` asserts existence for both conditions. [Lean statement](statement.lean)
- `MO275144.block_unique` proves that a point belongs to at most one block. `MO275144.sequence_binary` gives the binary range, `MO275144.realize` supplies the common translate on a finite window, and `MO275144.sequence_zero_ne` shows that the sequence indexed by zero is nonzero. [Lean proof](proof.lean)
- `MO275144.limit_exists` gives the bounded coordinate ultrafilter limit. `MO275144.limitOperator` assembles these limits into a bounded linear operator and `MO275144.limitMember` establishes commutation with the shift. `MO275144.realize_operator` gives a commutant operator realizing any binary target array on the constructed family. [Lean proof](proof.lean)
- `MO275144.maximal_closed` proves that maximal proper left ideals are closed in the complete normed algebra setting. `MO275144.quotientBoundedSMul` gives the quotient action bound, and `MO275144.quotientRepresentation` and `MO275144.quotientRepresentation_continuous` give the unital quotient representation and its continuity. `MO275144.quotient_irreducible` establishes algebraic irreducibility for a maximal proper left ideal, and `MO275144.quotient_witness` uses the product conditions to obtain an infinite-dimensional such representation. [Lean proof](proof.lean)
- `MO275144.commutantComplete` supplies completeness of the commutant, and `MO275144.annihilator` defines the left ideal of operators killing a fixed sequence. `MO275144.shift_irreducible` proves existence for either choice of irreducibility test. `OMA.solution` proves the conjunction stated by `OMA.S_mo_275144.main`. [Lean proof](proof.lean)
