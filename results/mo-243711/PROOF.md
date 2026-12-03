# A counterexample to approximation in countably decomposable von Neumann subalgebras

## Source and exact scope

Nik Weaver's MathOverflow problem asks whether a positive sequence increasing weak* to the identity in an arbitrary von Neumann algebra can be approximated term by term, with a prescribed uniform norm tolerance, inside a single countably decomposable subalgebra. It also asks for the case of the full operator algebra on a nonseparable Hilbert space as an alternative. [MathOverflow problem 243711](https://mathoverflow.net/questions/243711)

The affirmative formulation in the upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6` is the statement credited to @ssepic. It uses concrete von Neumann algebras on complex Hilbert spaces, subalgebras that share the ambient identity, and the operator order and norm. A projection is a self-adjoint idempotent. Countable decomposability means every family of pairwise orthogonal nonzero projections in the algebra is countable. Two projections are orthogonal when their product is zero.

The formulation expresses convergence to the identity through matrix coefficients. For a positive increasing sequence with this limit, $0\le x_n\le 1$ because for each vector $v$ the numbers $\langle x_n v,v\rangle$ increase to $\|v\|^2$. The operator-norm bound extends convergence against finite-rank operators to convergence against all trace-class operators by trace-norm approximation. This gives weak* convergence, including in the concrete von Neumann algebra. Conversely, weak* convergence gives matrix-coefficient convergence by testing against rank-one operators.

In the counterexample, a sequence of positive operators in a block-diagonal von Neumann algebra increases weak* to the identity. Any sequence taken from one countably decomposable von Neumann subalgebra of that algebra differs from it in operator norm by more than $1/100000$ at some term. This gives a negative answer to the general problem. The separate case where the ambient algebra is the full $B(H)$ is outside the scope of the counterexample.

If a candidate subalgebra has unit $e\ne 1$, choose a unit vector $v$ in the range of $1-e$. Every approximant $y_n$ in that subalgebra annihilates $v$, so $\|x_n-y_n\|\ge |\langle x_n v,v\rangle|$ for each $n$. The right-hand side tends to $1$, ruling out any uniform tolerance below $1$.

**Counterexample.** There exist a complex Hilbert space $H$, a von Neumann algebra $M\subseteq B(H)$, and a sequence $(x_n)_{n\ge 0}$ in $M$ with $0\le x_n\le x_{n+1}$ for every $n$ and
$$
\lim_{n\to\infty}\langle x_n v,w\rangle=\langle v,w\rangle
\qquad (v,w\in H),
$$
such that for $\varepsilon=1/100000$, every countably decomposable unital von Neumann subalgebra $N\subseteq M$ and every sequence $(y_n)_{n\ge 0}$ in $N$ have some $n$ with $\|x_n-y_n\|>\varepsilon$. Thus the universal affirmative statement is false.

## Proof

### The ambient algebra and the increasing sequence

Let $I=\mathcal P(\mathbb N)\times\mathbb Z$ and $H=\ell^2(I)$, with $\mathbb N$ beginning at zero. Write $e_{i,m}$ for the coordinate unit vector at $(i,m)$. For $i\subseteq\mathbb N$, let $B_i$ project onto the coordinates with first index $i$. For $m\in\mathbb Z$, let $L_m$ project onto the coordinates with second index $m$. Let
$$
M=\{T\in B(H): B_iT=TB_i\text{ for every }i\subseteq\mathbb N\}.
$$
Each coordinate projection keeps the indicated coordinates and zeros the rest. It is contractive by the sum-of-squares formula, idempotent by its coordinate action, and self-adjoint by the sum formula for the inner product. The commutant of the self-adjoint family $(B_i)$ is a von Neumann algebra, by the triple-commutant identity. Every coordinate projection belongs to $M$, since products of such projections keep the intersection of their coordinate sets. For distinct $i,j$, the rank-one operator sending $e_{i,0}$ to $e_{j,0}$ and annihilating the orthogonal complement of $e_{i,0}$ fails to commute with $B_i$. Thus $M$ is a proper subalgebra of $B(H)$.

Let $U$ act by $(Uv)(i,m)=v(i,m+1)$. Reindexing the sum of squares shows that $U$ is an isometry, and reindexing the inner product gives $(U^*v)(i,m)=v(i,m-1)$. In particular $U^*U=1$. The shift preserves the first index, so it commutes with every $B_i$. Let $D$ project onto the coordinates $(i,m)$ with $m^+\in i$, where $m^+=\max(m,0)$ is viewed as a natural number. Define
$$
S=(1+U)^*(1+U)+D,\qquad
\beta_{i,m}=2+\mathbf 1_{\{m^+\in i\}}.
$$
Both terms of $S$ are positive and in $M$. By submultiplicativity and the isometry of the adjoint, $\|S\|\le (1+\|U\|)^2+\|D\|\le 5$. Expanding the first term gives $2+U+U^*$, with $2$ denoting twice the identity. Consequently,
$$
L_m S e_{i,m}=\beta_{i,m}e_{i,m},
\qquad
L_{m+1} S e_{i,m}=e_{i,m+1}.
$$

Let $\nu:\mathbb Z\to\mathbb N$ be the enumeration bijection used in Lean, `Denumerable.eqv ℤ`. Let $F_n$ project onto the coordinates $(i,m)$ with $\nu(m)<n$. Define
$$
x_0=\tfrac1{16}S,\qquad
x_{n+1}=\tfrac12(1+F_n)\quad(n\ge 0).
$$
All $x_n$ belong to $M$ and are positive. Positivity is preserved by nonnegative scalar multiplication because the quadratic form scales by the same scalar. For a positive operator $T$ with $\|T\|\le c$, the positive-element norm bound in the $C^*$-algebra order gives $T\le c1$. Applying it with $T=x_0$ and $c=1/2$ is valid since $\|x_0\|\le 5/16<1/2$. Thus $x_0\le x_1$, using $F_0=0$. For every $n\ge 0$, the coordinate sets defining $F_n$ and $F_{n+1}$ differ by the single layer $m=\nu^{-1}(n)$. Hence
$$
2(x_{n+2}-x_{n+1})=F_{n+1}-F_n=L_{\nu^{-1}(n)},
$$
which proves the remaining monotonicity inequalities. The $x_n$ are bounded above by $1$ since $F_n\le 1$.

For any $v\in H$ and $\eta>0$, the $\ell^2$ expansion as a norm-convergent sum of coordinate vectors gives a finitely supported $w$ with $\|v-w\|<\eta/2$. Once $n$ exceeds the $\nu(m)$ values of the coordinates in that finite support, $F_nw=w$. Thus $\|F_nv-v\|\le \|F_n(v-w)\|+\|w-v\|<\eta$. The formula for $x_{n+1}$ now gives $\|x_{n+1}v-v\|\to 0$. Continuity of the inner product gives the matrix-coefficient limits, which hold for $(x_n)$ because a finite initial segment has no effect on convergence.

### Rounding an approximate projection

Suppose $A$ is self-adjoint in a unital von Neumann algebra $N$ and $P$ is a projection in $B(H)$ with $\|A-P\|\le 1/10000$. We show that $N$ contains a projection $Q$ with $\|Q-P\|\le 1/50$. Since $\|P\|\le 1$, we have $\|A\|\le 1+1/10000$. The identity
$$
A^2-A=(A-P)A+P(A-P)-(A-P)
$$
uses $P^2=P$ and gives $\|A^2-A\|\le (3+1/10000)/10000\le 1/1000$.

Start with $A_0=A$ and put $E_r=A_r^2-A_r$ and $A_{r+1}=A_r+(1-2A_r)E_r$. Every $A_r$ belongs to $N$ by algebra closure. The factors in each correction are commuting real polynomials in a self-adjoint operator, so induction gives self-adjointness. Polynomial expansion gives
$$
E_{r+1}=E_r^2(4E_r-3).
$$
Inductively,
$$
\|A_r-A\|\le \tfrac1{100}(1-2^{-r}),\qquad
\|E_r\|\le \tfrac1{1000}2^{-r}.
$$
The initial bounds were just proved. Under the induction bounds, $\|A_r\|\le 2$, so $\|1-2A_r\|\le 5$. Hence
$\|A_{r+1}-A_r\|\le (1/200)2^{-r}$. Adding this to the bound on $\|A_r-A\|$ gives the next bound. Also $\|4E_r-3\|\le 4/1000+3\le 4$, so $\|E_{r+1}\|\le 4\|E_r\|^2\le (4/1000)\|E_r\|\le \|E_r\|/2$.

The geometric bound on consecutive distances implies that $(A_r)$ is Cauchy, by summing the geometric tail. The operator space is complete and $N$, as a bicommutant, is norm closed because each commutation equation defines a norm-closed set. Thus the limit $Q$ lies in $N$. Continuity of multiplication and of the adjoint gives $Q^2=Q=Q^*$, and the distance bound passes to the limit to give
$\|Q-P\|\le 1/100+1/10000\le 1/50$.

### What the approximants preserve

Suppose a countably decomposable unital von Neumann subalgebra $N\subseteq M$ contains $y_n$ with $\|x_n-y_n\|\le\varepsilon$ for every $n$, at $\varepsilon=1/100000$. Set $a=16y_0\in N$, so $\|a-S\|\le 16\varepsilon\le 1/100$. For $m\in\mathbb Z$ and $n=\nu(m)$, put $b=2(y_{n+2}-y_{n+1})\in N$. The difference formula for $x_n$ gives $\|b-L_m\|\le 4\varepsilon\le 1/10000$. The self-adjoint part $(b+b^*)/2$ lies in $N$ and has the same error bound, by averaging $b-L_m$ and its adjoint and using equality of their norms. The rounding argument therefore supplies a projection $Q_m\in N$ for each $m$ with
$$
\|Q_m-L_m\|\le 1/50.
$$

Put $u_{i,m}=Q_m e_{i,m}$. As $L_m e_{i,m}=e_{i,m}$ and $Q_m$ is contractive,
$$
\|u_{i,m}-e_{i,m}\|\le 1/50,\qquad
49/50\le\|u_{i,m}\|\le 1.
$$
Its $(i,m)$ coordinate is nonzero, since its distance from $1$ is at most $1/50$. The vector is fixed by $Q_m$ by idempotence and by $B_i$ because $Q_m\in M$. It spans the common fixed space of $B_i$ and $Q_m$. Indeed, given a common fixed vector $v$, subtract the multiple of $u_{i,m}$ that cancels its $(i,m)$ coordinate. The resulting vector $z$ is still fixed by both projections. Since $z$ is supported in block $i$ and its $(i,m)$ coordinate is zero, $L_mz=0$. Then $\|z\|=\|(Q_m-L_m)z\|\le \|z\|/50$, so $z=0$.

For every $i$ and every $m,l\in\mathbb Z$, the vector $Q_l a u_{i,m}$ lies in the line spanned by $u_{i,l}$. It is fixed by $Q_l$, and both $a$ and $Q_l$ commute with $B_i$. To estimate the compression, first use $\|a-S\|\le 1/100$ and $\|S\|\le 5$ to get
$$
\|a u_{i,m}-S e_{i,m}\|
\le \|(a-S)u_{i,m}\|+\|S(u_{i,m}-e_{i,m})\|
\le 11/100.
$$
Adding and subtracting $Q_l S e_{i,m}$ and using $\|Q_l\|\le 1$ gives
$$
\|Q_l a u_{i,m}-L_l S e_{i,m}\|
\le 11/100 + (1/50)\cdot 5\le 1/4.
$$
With $l=m$, write $Q_m a u_{i,m}=c_{i,m}u_{i,m}$. The diagonal formula for $S$ gives
$$
|c_{i,m}-\beta_{i,m}|\,\|u_{i,m}\|
\le 1/4+3/50=31/100.
$$
The lower bound $49/50$ on the vector norm yields $|c_{i,m}-\beta_{i,m}|<1/3$. With $l=m+1$, the comparison vector is the unit vector $e_{i,m+1}$, so $Q_{m+1}a u_{i,m}$ is nonzero.

### The commutant forces uncountably many projections

Take $t\in N'$ and distinct subsets $i,j$ of $\mathbb N$. Put $C=B_j t$. The operator $C$ commutes with each $Q_m$ and with $a$. Indeed $t$ commutes with them by membership in $N'$, and $B_j$ commutes with them by membership of $Q_m,a$ in $M$. Thus $C u_{i,m}$ is fixed by $Q_m$ and supported in block $j$, so write $C u_{i,m}=d_m u_{j,m}$.

There is some $k\in\mathbb N$ where $i$ and $j$ differ in membership. Lean checks the coefficient comparison over the four pairs of truth values of $k\in i$ and $k\in j$. The difference $\beta_{i,k}-\beta_{j,k}$ is $0$ when both tests agree, $1$ when only the first test is true, and $-1$ when only the second is true. At the chosen layer the difference has modulus $1$. If $c_{i,k}=c_{j,k}$, the triangle inequality and the two error bounds of $1/3$ would give $|\beta_{i,k}-\beta_{j,k}|<2/3$. Thus the two diagonal compression coefficients are distinct. Commuting $C$ with $Q_k a$ on $u_{i,k}$ gives $d_k c_{j,k}u_{j,k}=c_{i,k}d_k u_{j,k}$. Since $u_{j,k}\ne 0$, this forces $d_k=0$.

For a natural number $m$ below $k$, if $C u_{i,m+1}=0$, then $C Q_{m+1}a u_{i,m}=0$, because $Q_{m+1}a u_{i,m}$ belongs to the line spanned by $u_{i,m+1}$. Commutation gives
$$
0=Q_{m+1}a C u_{i,m}=d_m Q_{m+1}a u_{j,m}.
$$
Since $Q_{m+1}a u_{j,m}\ne 0$, we have $d_m=0$. Descending from $k$ gives $B_j t u_{i,0}=0$ for every $j\ne i$.

For each $i$, let $P_i=B_iQ_0$. Since $B_i$ and $Q_0$ commute, their product is a self-adjoint idempotent with range equal to their common fixed space, the line spanned by $u_{i,0}$. It is nonzero and $P_iP_j=0$ for distinct $i,j$ because $B_iB_j=0$. To see that $P_i\in N$, take $t\in N'$. The vector $t u_{i,0}$ is fixed by $Q_0$ since $t$ commutes with $Q_0$, and its components in all other blocks vanish by the preceding argument. This puts $t u_{i,0}$ in the range of $P_i$. The same reasoning applies to $t^*\in N'$, since $N$ is closed under adjoints. Hence $P_i t P_i=tP_i$ and $P_i t^* P_i=t^*P_i$. Taking adjoints in the second identity gives $P_i t P_i=P_i t$, so $tP_i=P_i t$. The bicommutant identity $N''=N$ gives $P_i\in N$.

The projections $P_i$ are distinct, since equality of two orthogonal projections would make their common value zero. If $N$ were countably decomposable, the range of $i\mapsto P_i$ would therefore give an injection $g:\mathcal P(\mathbb N)\to\mathbb N$. Define
$$
J=\{n\in\mathbb N:\text{there is no }i\subseteq\mathbb N
       \text{ with }g(i)=n\text{ and }n\in i\}.
$$
At $n=g(J)$, injectivity makes $J$ the unique possible subset in this test, so $g(J)\in J$ holds exactly when $g(J)\notin J$. The contradiction rules out the approximating sequence in every such $N$.

## Lean statements

- `OMA.S_mo_243711.CountablyDecomposable` defines countable decomposability by countability of sets of pairwise orthogonal nonzero projections. `OMA.S_mo_243711.main` supplies the universal affirmative proposition that the disproof negates. [Lean statement](statement.lean)
- `OMA.Mo243711.ambient`, `OMA.Mo243711.signal` and `OMA.Mo243711.witness` define $M$, $S$ and $(x_n)$. The lemmas `OMA.Mo243711.witness_mem`, `OMA.Mo243711.witness_nonneg`, `OMA.Mo243711.witness_mono` and `OMA.Mo243711.witness_weak` verify membership, positivity, monotonicity and the matrix-coefficient limits. `OMA.Mo243711.witness_diff` recovers the layer projections from successive differences.
- `OMA.Mo243711.round_projection` gives a projection in the subalgebra near each approximately recovered layer. `OMA.Mo243711.span_qvec` identifies the common fixed lines. `OMA.Mo243711.diagonal_scalar` and `OMA.Mo243711.next_ne_zero` preserve the two coefficient tests, and `OMA.Mo243711.cross_zero` shows that operators in the commutant have zero cross-block components on those lines at layer zero.
- `OMA.Mo243711.no_approximation` derives a contradiction from a countably decomposable $N\subseteq M$ containing approximants at tolerance $1/100000$. `OMA.disproof` assumes the universal affirmative proposition, specializes it to the witness and that tolerance, and invokes the contradiction. [Lean proof](proof.lean)
