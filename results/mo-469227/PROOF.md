# Bounded complex displacements of countably infinite Cartwright zero sets enumerated without repetition yield Cartwright zero sets

## Source and exact scope

J. Swail’s MathOverflow problem, posted on 16 April 2024, asks whether moving the zeros of a Cartwright function by a bounded sequence of complex displacements yields the zero set of another Cartwright function. The thread’s only response is a comment from the same day pointing readers to Theorem 1 of a preprint. [MathOverflow problem](https://mathoverflow.net/questions/469227) · [Comment](https://mathoverflow.net/questions/469227#comment1218513_469227) · [Preprint cited in the comment](https://arxiv.org/pdf/math/0701808.pdf)

The theorem answers the countably infinite case for zero sets viewed as sets of distinct points. List all the original zeros once each, indexed by the natural numbers. Each zero may move by its own complex displacement subject to a common bound. Some Cartwright function then vanishes exactly at the resulting points, with coincident images counted once. Finite original zero sets and prescribed zero multiplicities are outside the claim’s scope.

The Lean statement comes from upstream repository commit `1fe02cfaddb20189f25889b49d420d807af438ed` (statement credited to @DanielSiwecki).

A Cartwright function here is a nonzero entire function $H$ with a global bound $|H(w)|\le C e^{A|w|}$ for some $C>0$ and $A\ge 0$, and with
$$
\int_{\mathbb R}\frac{\log^+|H(x)|}{1+x^2}\,dx<\infty .
$$
The integral is with respect to Lebesgue measure. For $t>0$ set $\log^+t=\max(\log t,0)$ and set $\log^+0=0$.

**Theorem.** Let $F$ be a Cartwright function and let $z,p\colon\mathbb N\to\mathbb C$. Suppose $z$ is injective, $\{z_n:n\in\mathbb N\}=\{w\in\mathbb C:F(w)=0\}$, and there is a real number $M$ such that $|p_n|\le M$ for every $n\in\mathbb N$. Then there exists a Cartwright function $G$ with
$$
\{z_n+p_n:n\in\mathbb N\}=\{w\in\mathbb C:G(w)=0\}.
$$

## Proof

### Counting the original zeros

Write $a_n=z_n$ and $b_n=a_n+p_n$, and take $C,A$ from the growth bound for $F$. The displacement bound gives $M\ge0$. Choose a real point $c$ outside the real parts of all the $a_n$ and $b_n$. Such a point exists because the excluded set is countable. Then $F(c)\ne0$ and $c\ne b_n$ for every $n$.

Let $m_n$ be the order of the zero of $F$ at $a_n$. An entire function is analytic, and on the connected plane an infinite order of vanishing would force it to vanish identically, contrary to $F(c)\ne0$. Thus $m_n$ is a positive integer and near $a_n$ we have $F(w)=(w-a_n)^{m_n}P_n(w)$ with $P_n$ analytic and $P_n(a_n)\ne0$. The divisor of $F$ on a closed disk records these orders, has no pole terms, and has finite support by the isolation of zeros and compactness. Since the $a_n$ are distinct, only finitely many indices lie in any bounded disk. In particular $|a_n|\to \infty$, and $|b_n|\to \infty$ follows from $|b_n-a_n|\le M$.

For $\rho>0$, Jensen’s formula on the disk of radius $2\rho$ centered at $c$ expresses the circle average of $\log|F|$ there, minus $\log|F(c)|$, as a sum over zeros $u$ in the closed disk. A zero of order $m$ contributes $m\log(2\rho/|u-c|)$. The center is zero-free, all terms are nonnegative, and boundary zeros contribute zero. The circle logarithm is integrable by the circle-integrability theorem for meromorphic functions, which applies since $F$ is entire. The value assigned to the logarithm at the finitely many zeros on the circle does not affect the average. Every zero with $|u-c|\le\rho$ contributes at least $m\log 2$. On the circle the growth bound gives the upper bound $\max(\log C,0)+A(2\rho+|c|)$ for the average, using the triangle inequality and monotonicity of the logarithm.

If $r\ge1$, take $\rho=r+|c|$. Every $a_n$ with $|a_n|\le r$ then lies within $\rho$ of $c$. The preceding bounds give
$$
(\log 2)\sum_{|a_n|\le r}m_n
\le 2Ar+\max(\log C,0)+3A|c|+\big|\log |F(c)|\big| .
$$
Since $r\ge1$, the constant terms can be absorbed into the coefficient of $r$. For example, take
$$
K=\frac{2A+\max(\log C,0)+3A|c|+\big|\log |F(c)|\big|+1}{\log 2}>0.
$$
Then $\sum_{|a_n|\le r}m_n\le Kr$ for every $r\ge1$, and the same bound holds for every finite subset of these indices.

Put $q_n=\max(1,|a_n|)$ and $s_n=m_n/(q_n\sqrt{q_n})$. Assign each index to the least integer $j\ge0$ with $q_n\le 4^{j+1}$. Minimality gives $q_n>4^j$ for $j>0$, and $q_n\ge1$ for $j=0$. Hence $q_n\sqrt{q_n}\ge8^j$. The total multiplicity in the group is at most $K4^{j+1}$, and its contribution to $\sum_n s_n$ is at most $4K(1/2)^j$. Summation of the geometric majorant gives
$$
T=\sum_{n\ge0}s_n<\infty .
$$

### Replacing the zeros

For $w\ne a_n$ define
$$
f_n(w)=\frac{(w-b_n)(c-a_n)}{(w-a_n)(c-b_n)}.
$$
Subtracting $1$ yields
$$
f_n(w)-1=\frac{(w-c)(b_n-a_n)}{(w-a_n)(c-b_n)}.
$$
Fix $R>0$. For sufficiently large $n$, both $a_n$ and $b_n$ lie outside $|w|\le R$, and $|a_n|\ge \max(2R,2(|c|+M),1)$. The triangle inequality gives $|w-a_n|\ge |a_n|/2$ throughout the disk and $|c-b_n|\ge |a_n|/2$. Consequently
$$
|f_n(w)-1|\le \frac{B_R}{|a_n|^2},
\qquad B_R=4(R+|c|)M.
$$
By increasing the starting index $N$ we can make this bound at most $1/2$ for all $n\ge N$. The closed disk $|u-1|\le 1/2$ is in the right half-plane. The principal logarithm is analytic there and $|1/u|\le2$, so integrating its derivative along the segment from $1$ to $u$ gives $|\operatorname{Log}u|\le2|u-1|$. It follows that $|m_n\operatorname{Log} f_n(w)|\le2 B_R s_n$ for the tail, using $|a_n|^2\ge q_n\sqrt{q_n}$ for $|a_n|\ge1$. The resulting series
$$
L_N(w)=\sum_{n\ge N}m_n\operatorname{Log} f_n(w)
$$
converges uniformly on $|w|\le R$ by summable comparison. Its terms are holomorphic on the open disk, so the locally uniform limit theorem gives holomorphy there. The function $e^{L_N(w)}$ is analytic and nowhere zero on the disk.

Define a preliminary function $G_0$ off the original zero set. Set $G_0(w)=0$ whenever $w=b_n$ for some $n$. At every other point of its domain put
$$
G_0(w)=F(w)\exp \left(\sum_{n\ge0}m_n\operatorname{Log} f_n(w)\right).
$$
The finite initial terms are defined since $w$ avoids the $a_n$ and $b_n$, and the tail converges by taking $R>|w|$. On a disk as above and away from the original zeros the formula is equivalent to
$$
G_0(w)=F(w)\left(\prod_{n<N} f_n(w)^{m_n}\right)e^{L_N(w)}.
$$
Indeed, the exponential of each initial logarithm gives the corresponding power when no factor vanishes. At a displaced point in the disk, a finite factor vanishes because its index is less than $N$ and its exponent is positive. Thus the product formula also holds at these points whenever they are outside the original zero set.

Near an original zero $a_k$ in the disk, $k<N$, and injectivity allows a neighborhood avoiding all other original zeros. Substitute $F(w)=(w-a_k)^{m_k}P_k(w)$ and cancel the denominator of $f_k(w)^{m_k}$. The resulting expression is
$$
P_k(w)\left(\frac{(w-b_k)(c-a_k)}{c-b_k}\right)^{m_k}
\left(\prod_{n<N,\,n\ne k} f_n(w)^{m_n}\right)e^{L_N(w)} .
$$
This expression is analytic at $a_k$ and agrees with $G_0$ in a punctured neighborhood. Define $G$ by taking the punctured limit of $G_0$ at each point. At original zeros the limit is the value of the canceled expression, and elsewhere it is the value of the uncanceled product. In a neighborhood where either analytic expression agrees with $G_0$ off the original zeros, continuity gives agreement with $G$ throughout the neighborhood. Thus $G$ is entire.

At a point outside the original zero set, $F$ is nonzero and the finite factors vanish exactly at the displaced points in the disk. At $a_k$, $P_k(a_k)\ne0$, all the constant numerators $c-a_n$ and denominators $c-b_n$ are nonzero, and the same vanishing test holds for the canceled expression, including the factor with index $k$. The tail exponential never vanishes. Hence the zero set is exactly $\{b_n:n\in\mathbb N\}$, even when several displaced points coincide. In particular $G(c)\ne0$.

### Exponential growth

There is a constant $D>0$ with $q_n\le D|c-b_n|$ for every $n$. For large $n$, $q_n=|a_n|$ and $|c-b_n|\ge |a_n|-|c|-M\ge |a_n|/2$. The remaining ratios $q_n/|c-b_n|$ form a finite list of finite numbers, so $D$ can be chosen to bound them as well as $2$. Put $E=DM$. The identity for $f_n-1$ gives, off the original zeros,
$$
|f_n(w)-1|\le E\frac{|w-c|}{|w-a_n|q_n}.
$$

We use a bound for the positive logarithm of $G$. At $w$ outside the original zero set, suppose $d_n\ge0$, $\sum_n d_n<\infty$, and $m_n\log(1+|f_n(w)-1|)\le d_n$ for each $n$. Then
$$
\log^+|G(w)|\le \log^+|F(w)|+\sum_n d_n.
$$
At a displaced point the left side is zero. Elsewhere, taking real parts in the convergent logarithm series expresses $\log|G(w)|-\log|F(w)|$ as the sum of $m_n\log|f_n(w)|$. The triangle inequality $|f_n(w)|\le 1+|f_n(w)-1|$ bounds each term by $d_n$. Taking the positive part yields the inequality.

For each $R\ge1$ we can choose $r\in[R,2R]$ with $|r-|a_n||\ge \delta$ for every $n$, where $\delta=1/(3(3K+1))$. To see this, let $N_0$ count the indices with $|a_n|\le3R$. Since $m_n\ge1$, $N_0\le3KR$. The $N_0+1$ radii $R+jR/(N_0+1)$ for $0\le j\le N_0$ lie in $[R,2R]$ and have spacing at least $1/(3K+1)=3\delta$. Each of the $N_0$ indices can exclude at most one candidate by being at radial distance less than $\delta$. An index outside $3R$ is at radial distance greater than $R\ge1>\delta$ from every candidate. A candidate therefore survives, and $|w-a_n|\ge \delta$ on its circle $|w|=r$.

On this circle, for $|a_n|\le 2r$ use $|w-c|\le |w-a_n|+(1+|c|)q_n$. The factor bound then gives $|f_n(w)-1|\le B$ with $B=E(1+(1+|c|)/\delta)$. For $|a_n|>2r$ we have $|w-a_n|\ge q_n/2$ and $|w-c|\le(1+|c|)r$. With $L=2E(1+|c|)$ the factor bound gives $m_n|f_n(w)-1|\le Lr s_n$, since $q_n^2\ge q_n\sqrt{q_n}$. Since the derivative of $\log(1+t)$ is at most $1$ for $t\ge0$, we have $\log(1+t)\le t$. We may take
$$
d_n=B m_n\mathbf 1_{\{|a_n|\le2r\}}+Lr s_n .
$$
The counting estimate and the definition of $T$ yield $\sum_n d_n\le(2BK+LT)r$. The growth bound for $F$ and the positive logarithm estimate give
$$
|G(w)|\le \exp\big(\max(\log C,0)+Pr\big)\qquad(|w|=r),
\qquad P=A+2BK+LT\ge0.
$$
This bound also holds when $G(w)=0$. Given any $w_0$, take $R=|w_0|+1$. The maximum modulus principle applies on the disk of radius $r$ because $G$ is entire and $w_0$ lies inside. Since $r\le2R$, we obtain $|G(w_0)|\le e^{\max(\log C,0)+2P}e^{2P|w_0|}$.

### Integrability on the real axis

For one index, abbreviate $a=a_n$, $q=q_n$, and set $d=|x-a|$, $X=|x|+|c|$, $u=|x-c|/(dq)$, and $k=4+2|c|$. Consider a real $x\ne \operatorname{Re}a$, so $d\ge|x-\operatorname{Re}a|>0$. The factor bound gives $|f_n(x)-1|\le Eu$.

If $d\ge q/2$, the inequalities $|x-c|\le d+(1+|c|)q$ and $|x-c|\le X$ give $uq\le k$ and $uq^2\le2X\le kX$. Multiplying and taking square roots gives $u\le k\sqrt X/(q\sqrt q)$. By $\log(1+t)\le t$,
$$
\frac{\log(1+|f_n(x)-1|)}{1+x^2}
\le \frac{Ek}{q\sqrt q}\frac{\sqrt{|x|+|c|}}{1+x^2}.
$$

If $d<q/2$, then $|x-c|\le d+|a|+|c|\le(2+|c|)q$, so $u\le(2+|c|)/|x-\operatorname{Re}a|$. For $t\ge0$, the inequality $1+t\le(1+\sqrt t)^2$ gives $\log(1+t)\le2\log(1+\sqrt t)\le2\sqrt t$. For $q=1$ we have $q^2\le4(1+x^2)$ directly. For $q>1$ the same inequality follows from $q=|a|\le d+|x|<q/2+|x|$. We also have $|x-\operatorname{Re}a|\le d<q/2$. Combining the bounds gives
$$
\frac{\log(1+|f_n(x)-1|)}{1+x^2}
\le \frac{8\sqrt{E(2+|c|)}}{q^2}|x-\operatorname{Re}a|^{-1/2}.
$$

Define $U(x)=\sqrt{|x|+|c|}/(1+x^2)$ and let $V_n(x)$ be $|x-\operatorname{Re}a_n|^{-1/2}$ on $0<|x-\operatorname{Re}a_n|\le q_n/2$ and zero elsewhere. The two cases give the following nonnegative measurable majorant for $m_n\log(1+|f_n(x)-1|)/(1+x^2)$ at $x\ne\operatorname{Re}a_n$.
$$
D_n(x)=Ek s_n U(x)+8\sqrt{E(2+|c|)}\,\frac{m_n}{q_n^2}V_n(x).
$$
The continuous $U$ is integrable on $[-1,1]$ and bounded by $\sqrt{1+|c|}\,|x|^{-3/2}$ outside this interval. Translation and reflection of Lebesgue measure give $\int_{\mathbb R}V_n(x)\,dx=2\int_0^{q_n/2} t^{-1/2}\,dt=4\sqrt{q_n/2}\le4\sqrt{q_n}$. Thus $\int_{\mathbb R}D_n(x)\,dx$ is bounded by a constant times $s_n$, with the constant independent of $n$.

Tonelli’s theorem for the nonnegative measurable functions $D_n$ gives a finite integral of their sum, so this sum is finite almost everywhere. The real parts of the original zeros form a countable null set. Outside it and wherever the sum is finite, apply the positive logarithm estimate with $d_n=(1+x^2)D_n(x)$ to get
$$
\frac{\log^+|G(x)|}{1+x^2}
\le
\frac{\log^+|F(x)|}{1+x^2}+\sum_{n\ge0}D_n(x).
$$
The left side is measurable because $G$ is continuous and the positive logarithm with the stated zero convention is measurable. The right side is integrable by the Cartwright hypothesis on $F$ and the bound on the sum. This proves the remaining Cartwright condition for $G$.

## Lean statements

- `OMA.S_mo_469227.cartwright` defines the class of nonzero entire functions with a global exponential bound and a Lebesgue-integrable weighted positive logarithm. `OMA.S_mo_469227.main` states the bounded displacement theorem for an injectively enumerated zero set. [Lean statement](statement.lean)
- In the namespace `OMA.P_mo_469227`, `jensen_count` bounds finite sums of zero orders using Jensen’s formula. `count_linear` gives the linear bound and `summable_weight` gives the weighted summability estimate. `factor` defines the normalized ratio, `tail_analytic` establishes the analytic logarithm tail, and `entire_replace` proves the existence of the entire function with the prescribed zero set.
- In the same namespace, `uniform_normalization` controls the normalization denominators. `good_radius` supplies circles separated from the original zeros, and `replaced_exponential_type` bounds growth there and extends the bound to the plane. `factor_axis_majorized` gives the two real-axis majorants, `integrate_nonnegative_series` integrates their sum, and `replaced_axis_integrable` proves the Cartwright integral condition.
- `OMA.solution` proves the exact type of `OMA.S_mo_469227.main` by assembling these results. [Lean proof](proof.lean)
