# Exact distribution of the number of repeated ordered subset products of uniform random matrices

## Source and exact scope

RandomMatrices asks for the mean and variance of the number of repeated outputs of an ordered binary matrix product over a field of prime order. A matrix counts once if at least two different binary words produce it. [MathOverflow problem 420885](https://mathoverflow.net/questions/420885)

Statement credited to @strickvl in the upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`.

The problem leaves the sampling law implicit. The theorem answers both moment questions when each factor is drawn independently and uniformly from all square matrices of the given size, including singular matrices. It works over any finite field with decidable equality and allows both matrix size and word length to be zero. A finite recursion gives the probability of each possible repeated-output count and yields its mean and variance. The theorem also bounds the chance that some matrix is produced by fewer than two words and gives two-factor moment formulas, a recursion for the number of zero-product pairs, and a product formula for the number of invertible matrices. A supporting result gives the matching probability for any fixed pair of distinct words when the factors are drawn independently and uniformly from the invertible matrices.

**Theorem.** Let $F$ be a finite field with decidable equality and order $q$, and let $n,k\in\mathbb N$, including zero. Write $A=M_n(F)$, $I$ for its identity, and $M=|A|=q^{n^2}$. Draw the tuple $a=(a_1,\ldots,a_k)$ by sampling each factor independently and uniformly from $A$. For $w\in\{0,1\}^k$, let $P_a(w)$ be the product of the $a_i$ with $w_i=1$, taken in increasing index order with empty product $I$. Define

$$
m_a(z)=|\{w:P_a(w)=z\}|,\qquad H(a)=|\{z\in A:m_a(z)\ge 2\}|.
$$

A profile is a function $c:A\to\{0,1,2\}$. Let $c_0$ have value $1$ at $I$ and $0$ elsewhere, and set

$$
U_s(c)(z)=\min\!\left(2,c(z)+\sum_{b\in A:\,bs=z}c(b)\right),\qquad
h(c)=|\{z\in A:c(z)=2\}|.
$$

With $\mathbf 1_E$ denoting the indicator of a condition $E$, define the transition counts and weights by

$$
N(b,c)=|\{s\in A:U_s(b)=c\}|,\qquad
W_0(c)=\mathbf 1_{c=c_0},\qquad W_{t+1}(c)=\sum_b W_t(b)N(b,c),
$$

where sums over profiles range over all profiles. Then for every nonnegative integer $j$,

$$
\Pr(H=j)=\frac{\sum_{c:\,h(c)=j} W_k(c)}{M^k}.
$$

Writing $\mu_k=M^{-k}\sum_c W_k(c)h(c)$, the mean, variance and bound are

$$
\mathbb E H=\mu_k,\qquad
\operatorname{Var}(H)=\frac{\sum_c W_k(c)(h(c)-\mu_k)^2}{M^k},\qquad
\Pr(H<M)\le M(1-1/M)^k.
$$

Put

$$
T=|\{(a,b)\in A^2:ab=0\}|,\qquad D=|\{a\in A:a^2=a\}|,\qquad
J=|\{a\in A:a^2=I\}|,\qquad G=|A^\times|.
$$

For two independent uniform matrices the mean and variance of $H$ are

$$
\mu_2=\frac{3M+G+2T-2D-3}{M^2},\qquad
\operatorname{Var}(H)=\frac{7M+G+2J+2T-2D-9}{M^2}-\mu_2^2.
$$

For $g:\mathbb N\to\mathbb N$ define

$$
R_g(0,r)=g(r),\qquad
R_g(t+1,r)=q^r R_g(t,r)+(q^n-q^r) R_g(t,r+1),
$$

using natural-number subtraction in the recursion and in $g(r)=q^{n(n-r)}$. Then

$$
T=R_g(n,0)\quad\text{for }g(r)=q^{n(n-r)},\qquad
G=\prod_{j=0}^{n-1}(q^n-q^j).
$$

For every pair of distinct words $u,v\in\{0,1\}^k$, let $B(u,v)$ count the tuples $a\in(A^\times)^k$ with $P_a(u)=P_a(v)$. Then $B(u,v)G=G^k$. In particular, with independent uniform draws from $A^\times$, the match has probability $1/G$. The probability and moment formulas use rational arithmetic. Empty sums and products follow their usual conventions.

## Proof

### Distribution and moments from capped multiplicities

The $n^2$ entries can each be chosen in $q$ ways, so there are $M=q^{n^2}$ matrices and $M^k$ equally likely tuples. Appending a factor $s$ gives two types of words. Those ending in zero keep the prefix product, and those ending in one multiply it on the right by $s$. Thus the new multiplicity at $z$ is

$$
m_{(a,s)}(z)=m_a(z)+\sum_{b\in A:\,bs=z}m_a(b).
$$

For any finite list of nonnegative integers, capping each summand at two and then capping the sum at two gives the same result as capping the original sum. If any summand is at least two, both results are two. Otherwise every summand is unchanged by the first cap. Consequently the profile $c_a(z)=\min(2,m_a(z))$ advances exactly by $c_{(a,s)}=U_s(c_a)$, and $H(a)=h(c_a)$.

The unique empty tuple has one word, with product $I$, so its profile is $c_0$. Inductively, if $W_t(b)$ counts prefixes with profile $b$, each such prefix has precisely $N(b,c)$ extensions with profile $c$. Every extension has a unique prefix and last factor, so summing over $b$ gives exactly $W_{t+1}(c)$. Each update is a finite sum over the $3^M$ profiles, with transition counts found by testing each possible last factor. Grouping tuples by profile gives the weighted sums of $\mathbf 1_{h(c)=j}$, $h(c)$ and $(h(c)-\mu_k)^2$. Dividing them by $M^k$ gives the probability at $j$, the mean and the variance, respectively.

### Bound on incomplete coverage

Suppose every matrix occurs as a sampled factor. For any $z\in A$, select only a position containing $z$, and then toggle the bit at a position containing $I$. Toggling that bit preserves the ordered product and produces a distinct word. If the two positions coincide, the two words select $I$ and the empty product. Thus every $z$ has at least two preimages and $H=M$.

It follows that $H<M$ requires at least one matrix to be absent from the sample. For any specified $z$, there are $(M-1)^k$ tuples that omit $z$, because every coordinate can take any of the other $M-1$ values. The union over all $M$ choices of $z$ has cardinality at most $M(M-1)^k$. Dividing by $M^k$ gives the bound.

### Moments for two matrices

For the ordered pair $(a,b)$ the four words produce $I,a,b,d$, where $d=ab$. The product $d$ can contribute to the count of repeated outputs only if it equals one of the first three values. Counting each repeated value at its first occurrence gives

$$
H=\mathbf 1_{a=I\ \lor\ b=I\ \lor\ d=I}
+\mathbf 1_{a\ne I,\ (a=b\ \lor\ d=a)}
+\mathbf 1_{b\ne I,\ b\ne a,\ d=b}.
$$

In `mult_two`, Lean evaluates all four words in $\{0,1\}^2$ to express the multiplicity of any $z$ as the number of occurrences of $z$ in $I,a,b,d$. In `hits_two`, for arbitrary $a,b,z$ in any finite monoid with decidable equality, Lean splits on the sixteen truth assignments to $z=I$, $z=a$, $z=b$ and $z=d$. Every consistent assignment gives the same value for the threshold indicator and the first-occurrence count at $z$. Summing this identity over $z$ gives the displayed formula for $H$.

Define the expressions

$$
\begin{aligned}
L={}&\mathbf 1_{a=I}+\mathbf 1_{b=I}+\mathbf 1_{d=I}
+\mathbf 1_{a=b}+\mathbf 1_{d=a}+\mathbf 1_{d=b}\\
&-2\mathbf 1_{a=b,\ d=a}-3\mathbf 1_{a=I,\ b=I},\\
E={}&2(\mathbf 1_{a=I}+\mathbf 1_{b=I}+\mathbf 1_{a=b,\ d=I})
-6\mathbf 1_{a=I,\ b=I}.
\end{aligned}
$$

The following exhaustive cases give $H=L$ and $H^2=L+E$. When either factor is $I$, the product is the other factor, or $I$ when both are $I$. When $a=b\ne I$, the only possible additional equality is $d=I$ or $d=a$, and those are mutually exclusive. When $I,a,b$ are distinct, $d$ can equal at most one of them.

| Conditions | $H$ | $L$ | $E$ |
| --- | ---: | ---: | ---: |
| $a=b=I$ | 1 | 1 | 0 |
| $a=I$, $b\ne I$ | 2 | 2 | 2 |
| $a\ne I$, $b=I$ | 2 | 2 | 2 |
| $a=b\ne I$, $d=I$ | 2 | 2 | 2 |
| $a=b\ne I$, $d=a$ | 1 | 1 | 0 |
| $a=b\ne I$, $d\notin\{I,a\}$ | 1 | 1 | 0 |
| $I,a,b$ distinct, $d=I$ | 1 | 1 | 0 |
| $I,a,b$ distinct, $d=a$ | 1 | 1 | 0 |
| $I,a,b$ distinct, $d=b$ | 1 | 1 | 0 |
| $I,a,b$ distinct, $d\notin\{I,a,b\}$ | 0 | 0 | 0 |

In `pairMoment_formula`, Lean checks $H=L$ and $H^2=L+E$ for arbitrary pairs in any finite monoid with decidable equality. It uses the ten branches in the table and evaluates the rational expressions after substituting the equalities in each branch.

Summing an indicator over ordered matrix pairs counts the pairs satisfying its condition. Each of $a=I$, $b=I$ and $a=b$ gives $M$ pairs by choosing the free matrix, and $a=b=I$ gives one. For $ab=I$, left multiplication by $a$ on the finite monoid is surjective, since $a(bx)=x$ for every $x$. It is therefore injective, so from $a(ba)=aI$ we get $ba=I$. Thus $ab=I$ parametrizes exactly the units with their unique inverses, giving $G$ pairs.

The condition $ab=a$ is equivalent to $a(b-I)=0$, and translation of the second factor by $-I$ is a bijection to the zero-product pairs. Likewise $ab=b$ is equivalent to $(a-I)b=0$, with a bijection translating the first factor. Each condition therefore gives $T$ pairs. On the diagonal $a=b$, the conditions $d=a$ and $d=I$ give precisely the matrices counted by $D$ and $J$, respectively.

It follows that

$$
\begin{aligned}
\sum_{a,b} H(a,b) &= 3M+G+2T-2D-3,\\
\sum_{a,b} E &= 2(2M+J)-6,\\
\sum_{a,b} H(a,b)^2 &= 7M+G+2J+2T-2D-9.
\end{aligned}
$$

There are $M^2>0$ ordered pairs. Division by $M^2$ gives the mean and the uncentered second moment. Expanding $(H-\mu_2)^2$ and using $\mathbb E H=\mu_2$ subtracts $\mu_2^2$ from the uncentered second moment, giving the stated variance.

### Rank recursion and matrix counts

Given a subspace $S\subseteq F^n$ of dimension $r$, consider the sum of $g$ of the final span dimension over all ordered choices of $t$ further columns, starting from $S$. For $t=0$ the sum is $g(r)$. Each vector in $S$ has $r$ coordinates in a basis, with $q$ choices for each coordinate. There are therefore $q^r$ choices of the first column inside $S$, which leave its dimension at $r$, and $q^n-q^r$ choices outside $S$. In the latter case the column spans a line intersecting $S$ trivially, so the new dimension is $r+1$. Inducting on the number of columns yields $R_g(t,r)$. For an entire matrix we start at the zero subspace and take $n$ columns. Their span is the range of its linear map on $F^n$, so

$$
\sum_{a\in A} g(\operatorname{rank}a)=R_g(n,0).
$$

For a fixed matrix $a$ of rank $r$, the equation $ab=0$ says that each of the $n$ columns of $b$ belongs to the kernel of $a$. Rank–nullity for the linear map $F^n\to F^n$ gives kernel dimension $n-r$. Choosing its $n$ columns independently of one another gives $q^{n(n-r)}$ possible matrices $b$. Summing this weight over $a$ proves the formula for $T$.

To count $G$, take $g(r)=\mathbf 1_{r=n}$. The correspondence between square matrices and linear endomorphisms of $F^n$ preserves identity and multiplication, hence invertibility. In finite dimension an endomorphism is invertible exactly when it is surjective, which is equivalent to its range having dimension $n$. Thus this choice of $g$ counts the units. From a span of dimension $r$ with $t$ columns left, full rank is impossible if $r+t<n$, since each new column increases dimension by at most one. If $r+t=n$, every remaining column must increase dimension. In that case the inside-span term of the recursion contributes zero, and the successive outside-span factors are $q^n-q^r, q^n-q^{r+1},\ldots,q^n-q^{r+t-1}$. Starting from $r=0,t=n$ gives the stated product, including the empty product when $n=0$.

### Matching a fixed pair of words on the units

The argument works by induction on the word length in any finite group of size $G$, in particular the group $A^\times$. At length zero there are no distinct words. Suppose the length is $t+1$. If the last bits agree, the prefixes are distinct. A common last bit of zero leaves the prefix products unchanged. A common last bit of one appends the same factor on the right, which can be cancelled in a group. In either case equality is equivalent to equality of the prefix products, with $G$ arbitrary choices for the last factor. Multiplying the induction identity for the prefix count by $G$ gives the identity at length $t+1$.

If the last bits differ, fix any prefix tuple. The equation for the last factor $x$ is $l x=r$, with $l$ the prefix product of the word whose last bit is one and $r$ that of the other word. There is exactly one solution $x=l^{-1}r$. The matching count is then $G^t$, one for each prefix tuple. Multiplication by $G$ gives $G^{t+1}$, completing the proof.

## Lean statements

- `OMA.S_mo_420885.main` states the distribution, mean, variance, incomplete-coverage bound, two-factor moments, zero-product and unit counts, and the matching identity on units. `OMA.solution` proves that exact statement. [Lean statement](statement.lean) · [Lean proof](proof.lean)
- In `OMA.S_mo_420885.SubsetProductTransfer`, `wordProduct` and `multiplicity` define the products and fiber sizes. `hits` and `stateHits` count repeated outputs from tuples and profiles. `advance`, `transition`, `weight` and `transferMean` define the finite recursion and its mean.
- In `OMA.S_mo_420885.MatrixCollisionCounts`, `T`, `D`, `J` and `G` count zero-product pairs, idempotents, matrices squaring to the identity, and units. `rankRec` gives the column-span recursion. `OMA.S_mo_420885.SubsetGroup.pairMatches` counts tuples giving equal products for two fixed words.
- The private lemmas in `OMA.Mo420885` supply the proof steps. `profile_snoc` proves the update and `transfer_sum` gives weighted summation by profile. `hits_full` and `coupon_bound` give the coverage implication and probability bound. `pairMoment_formula` proves the pointwise identities for two factors and `pair_moments` gives the normalized moments. `matrix_rank_weight` applies the recursion to columns, `zero_pair_count` and `unit_count` give the two matrix counts, and `group_pair` proves the fixed-pair matching identity.
