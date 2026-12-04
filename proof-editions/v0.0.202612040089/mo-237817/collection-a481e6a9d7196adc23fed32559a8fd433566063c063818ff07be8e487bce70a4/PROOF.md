# The standard shift commutator on trace-zero $n\times n$ matrices for $n\ge 2$ has nilpotency index $2n-1$ over $\mathbb Q$ and zero $p$th iterate over $\mathbb F_p$ for primes $p\ge n$

## Source and exact scope

Jim Humphreys's 2016 MathOverflow problem asks for a classification-free explanation of the difference between the least vanishing powers of a regular nilpotent's adjoint in characteristic zero and in good prime characteristic, over algebraically closed fields. Humphreys recalls Kostant's characteristic-zero index $2h-1$ and Jantzen's vanishing bound $p$ for $p\ge h$, where $h$ is the Coxeter number. [MathOverflow problem](https://mathoverflow.net/questions/237817)

The May 5, 2016 answer already proves the $p$th-iterate vanishing bound for regular nilpotents in the source setting using the root-height grading and the restricted $p$-operation. Humphreys reiterates the question about the comparison across characteristics in his May 6 comment. [Answer](https://mathoverflow.net/a/238107) · [May 6 comment](https://mathoverflow.net/questions/237817#comment589319_238107)

Index rows and columns by $0,\ldots,n-1$. The standard shift $e=\sum_{a=0}^{n-2}E_{a,a+1}$ is the single Jordan block with ones immediately above the diagonal, the standard regular nilpotent in type $A_{n-1}$, where $h=n$. Here $E_{ab}$ is the matrix unit with a single $1$ in position $(a,b)$. Write $\operatorname{ad}e$ for the map $X\mapsto eX-Xe$, and interpret its powers as iterates. This map preserves trace zero by $\operatorname{tr}(eX)=\operatorname{tr}(Xe)$. The prime field $\mathbb F_p$ is represented by $\mathbb Z/p\mathbb Z$.

The checked theorem is a supporting result for the standard shift in this type-A matrix setting. For each size of at least two, the first iterate that kills every rational trace-zero matrix is one less than twice the size. Over a prime field with at least as many elements as the matrix size, iterating the commutator as many times as there are field elements kills every trace-zero matrix. The prime-field conclusion gives an upper bound on the nilpotency index.

The Lean statement comes from the upstream repository at commit `a2011633d724f6eefbb1d3e41ae2822ffe26b423`, with the statement credited to @zarnab222-dev.

**Theorem.** For every integer $n\ge 2$, let $e$ be the standard shift of size $n$ over the field in use. Over $\mathbb Q$, $(\operatorname{ad}e)^{2n-1}X=0$ for every $n\times n$ matrix $X$ of trace zero, and there is a trace-zero $n\times n$ matrix $X$ for which $(\operatorname{ad}e)^{2n-2}X\ne 0$. For every prime $p\ge n$, over $\mathbb F_p$ one has $(\operatorname{ad}e)^pX=0$ for every $n\times n$ matrix $X$ of trace zero.

## Proof

### Shift powers and the adjoint expansion

For any nonnegative integer $k$, the $(a,b)$ entry of $e^k$ is $1$ if $b=a+k$ and $0$ otherwise. This holds for $k=0$ by the identity matrix. For the induction step, a summand $(e^k)_{at}e_{tb}$ in $(e^{k+1})_{ab}$ can contribute only if $t=a+k$ and $b=t+1$. If $b=a+k+1$, this intermediate index is in range because $0\le a+k<b<n$, and its contribution is $1$. Otherwise every summand is zero. In particular, $e^k=0$ for $k\ge n$, since $a+k\ge n>b$ for every pair of indices.

On the matrix space over either field, let $L$ be left multiplication by $e$ and $D$ right multiplication by $-e$. These linear endomorphisms commute because $e(Y(-e))=(eY)(-e)$ by associativity, and $L+D=\operatorname{ad}e$. Powers of left and right multiplication act by multiplication on the corresponding side by the same power of the multiplier. This follows by induction from the identity endomorphism at exponent zero and associativity at each composition step. The binomial theorem for commuting endomorphisms therefore gives
$$
(\operatorname{ad}e)^kX
=\sum_{i=0}^k \binom{k}{i}(-1)^{k-i}\,e^i X e^{k-i}.
$$
Here the natural-number binomial coefficient acts as a scalar in the field. The sign comes from pulling the scalar $-1$ out of each of the $k-i$ factors of $-e$.

### The exact index over the rationals

With $k=2n-1$, either $i\ge n$ or $k-i\ge n$ for every $0\le i\le k$, since two exponents at most $n-1$ sum to at most $2n-2$. In either case one shift power vanishes, so the iterate vanishes on all matrices, including all those of trace zero.

For $k=2n-2$, a term can survive only if both exponents are at most $n-1$, which forces $i=k-i=n-1$. Take $X=E_{n-1,0}$. Its trace is zero since $n\ge 2$ makes its sole nonzero entry off the diagonal. Set $B=e^{n-1}$. In the $(0,n-1)$ entry of $(BX)B$, the right factor $B$ selects only the intermediate index $0$, with coefficient $1$. In the $(0,0)$ entry of $BX$, the left factor $B$ selects only the intermediate index $n-1$, again with coefficient $1$. Thus
$$
(BXB)_{0,n-1}=X_{n-1,0}=1,
$$
and the $(0,n-1)$ entry of $(\operatorname{ad}e)^{2n-2}X$ equals
$$
\binom{2n-2}{n-1}(-1)^{n-1}.
$$
The binomial coefficient is a positive integer because $0\le n-1\le 2n-2$, and its image in $\mathbb Q$ is nonzero. The sign is a power of $-1$, which the Lean proof verifies is nonzero in $\mathbb Q$ by normalization. This proves nonvanishing at exponent $2n-2$ and hence the exact index $2n-1$, since vanishing at any earlier exponent would force vanishing of every later iterate.

### Vanishing over the prime field

Set $k=p$ in the same expansion. The terms at $i=0$ and $i=p$ vanish because each contains the factor $e^p=0$, using $p\ge n$. For each integer $i$ with $0<i<p$, the prime $p$ divides $\binom{p}{i}$. Indeed,
$$
i\binom{p}{i}=p\binom{p-1}{i-1},
$$
and $p$ does not divide $i$. Thus the binomial coefficient maps to zero in $\mathbb Z/p\mathbb Z$, killing every interior term. The sum vanishes for all matrices over the prime field, in particular for those of trace zero.

## Lean statements

- `OMA.S_mo_237817.shift` defines the standard shift for any size and any coefficient type with zero and one. `OMA.S_mo_237817.ad` defines the commutator map over a ring.
- `OMA.S_mo_237817.main` states the two rational assertions for each $n\ge 2$ and the prime-field assertion for each $n\ge 2$ and prime $p\ge n$, with the trace-zero conditions above.
- `OMA.P_mo_237817.shift_pow_entry` gives the entry formula over a semiring, and `OMA.P_mo_237817.shift_pow_eq_zero` deduces vanishing for exponents at least the matrix size.
- `OMA.P_mo_237817.mulLeft_pow_apply` and `OMA.P_mo_237817.mulRight_pow_apply` compute powers of the multiplication endomorphisms in an algebra. `OMA.P_mo_237817.adjoint_iterate_sum` gives the resulting binomial expansion for matrices over a commutative ring.
- `OMA.P_mo_237817.rational_top` constructs the rational trace-zero witness for nonvanishing at exponent $2n-2$. `OMA.solution` has the type of the stated theorem and proves both vanishing assertions, using that witness for the nonvanishing assertion.

[Lean statement](statement.lean) · [Lean proof](proof.lean)
