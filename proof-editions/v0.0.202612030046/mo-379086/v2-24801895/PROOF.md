# The stopped die game has almost-sure termination and finite positive expected net winnings exactly when $k=n$

## Source and exact scope

In the source problem, Let101 asks for the least winning cutoff $k$ that gives positive expected net winnings. The game starts with one pending roll. A face $x\le k$ wins $x$ dollars and uses up one pending roll. A face $x>k$ loses $x$ dollars and adds $x-1$ to the counter. Play stops at zero. [MathOverflow problem 379086](https://mathoverflow.net/questions/379086)

The statement credited to @strickvl is from upstream repository commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`. The theorem models the rolls as independent and uniform. When play is required to end almost surely and net winnings must have a finite expectation, the least cutoff is the number of faces. The problem leaves open how to treat infinite play and whether to count positive infinite expectations. If positive infinite expectations count and play must still end almost surely, the theorem gives a least cutoff of $n-1$ for $n\ge4$ and $n$ for $1\le n\le3$.

The theorem also gives the chance that play ends, the cutoff for positive expected net winnings under any positive finite roll cap, and which signed payoff expectation is finite and which is infinite when losses are possible and the average score per roll is nonzero. The signed payoff parts use prescribed values on paths that never stop. At zero average score, it describes the score sums formed by continuing to roll regardless of whether the game has stopped. For the three-sided die with cutoff two, it gives the probability of every integer terminal payoff and shows that both payoff tails have infinite expectation.

Write $X_1,X_2,\ldots$ for the rolls, and put $c(x)=0$ for $x\le k$ and $c(x)=x$ for $x>k$. The score $w(x)$ is $x$ for $x\le k$ and $-x$ otherwise. Let $Q_0=1$, and update $Q_j$ to $Q_j-1+c(X_{j+1})$ when $Q_j>0$, keeping zero absorbing. Set $T=\inf\{j\ge 0:Q_j=0\}$, with $T=\infty$ when this set is empty. Let $Y_m=\sum_{j=1}^{\min(m,T)}w(X_j)$ and $S_m=\sum_{j=1}^m w(X_j)$. The terminal cash variable $C$ equals $Y_T$ on $T<\infty$ and is assigned $0$ otherwise. For $a\in\mathbb R$ and $b\in[0,\infty]$, write $H_{a,b}=(aC)_+$ on $T<\infty$ and $H_{a,b}=b$ otherwise, where $u_+=\max(u,0)$.

Define
$$
\mu=\frac{2k(k+1)-n(n+1)}{2n},
\qquad
h(n)=\left\lfloor\frac{\lfloor\sqrt{2n(n+1)+1}\rfloor+1}{2}\right\rfloor,
\qquad
f(r)=\frac{k+\sum_{x=k+1}^n r^x}{n}.
$$
Let $q=\sup_{g\in\mathbb N}f^{\circ g}(0)$, where the zeroth iterate is the identity.

**Theorem.** For all natural numbers $n,k$ with $1\le k\le n$, the following statements hold.

1. Almost-sure termination, integrability of $C$, and $\mathbb E C>0$ hold jointly if and only if $k=n$.
2. $\Pr(T<\infty)=q$, and this probability is $1$ if and only if $n-1\le k$.
3. For every integer $m\ge1$, $\mathbb E Y_m>0$ if and only if $h(n)\le k$.
4. If $k<n$, then $\mathbb E T=\infty$. For every real $a$ with $a\mu>0$ in this case, $\mathbb E H_{-a,0}<\infty$ and $\mathbb E H_{a,\infty}=\infty$.
5. If $\mu=0$, then almost surely $\limsup_{m\to\infty} S_m=+\infty$ and $\liminf_{m\to\infty} S_m=-\infty$, and $S_m$ has no limit in the extended reals.

For every integer $n\ge1$, one has $1\le h(n)\le n$, and for $k=n$ every integer $m\ge1$ gives $\mathbb E Y_m=(n+1)/2$. For $(n,k)=(3,2)$, one has, for every $z\in\mathbb Z$,
$$
\Pr(C=z)=\frac{6\sqrt3}{\pi\bigl(9(2z-3)^2-1\bigr)},
$$
and $\mathbb E C_+=\mathbb E(-C)_+=\infty$. Expectations of nonnegative variables here are extended integrals.

## Proof

### Finite roll caps

Every word of length $m$ has probability $n^{-m}$ by the product law. In particular, expectations of functions of the first $m+1$ rolls can be computed by fixing the first $m$ rolls, averaging over the last face, and then averaging over the prefix. All these finite-prefix functions are measurable and integrable. The event $T<\infty$ is the countable union of the measurable events $Q_m=0$. Also, $T=\sup_m\min(m,T)$ is measurable. On paths that stop, Lean’s first-hit index is $T$, and all the first $T$ rolls are played, so $C=S_T$. On infinite paths Lean converts the extended lifetime to the real number zero, so the index selects the empty prefix and gives $C=0$. Thus $C$ is measurable by partitioning according to the selected prefix length.

For any real per-roll payment $p(x)$, let $Y_m(p)$ denote its total through $\min(m,T)$. Write $\overline p$ for its average over faces. Roll $j$ contributes only if $Q_{j-1}>0$, a condition determined before $X_j$ is drawn. Averaging this increment over the next face and summing gives
$$
\mathbb E Y_m(p)=\overline p\,\mathbb E\min(m,T).
$$
For $p=w$, the mean is $\mu$, since the sum of the signed faces is twice the sum through $k$ minus the sum through $n$. The count is at least one for $m\ge1$. Thus positivity is equivalent to $2k(k+1)>n(n+1)$, or equivalently $(2k+1)^2>2n(n+1)+1$. For the integer $d=\lfloor\sqrt{2n(n+1)+1}\rfloor$, this says $d<2k+1$, which is equivalent to $\lfloor(d+1)/2\rfloor\le k$. Since $d\ge1$, $h(n)\ge1$. At $k=n$ all paths stop after one roll and the mean of that face is $(n+1)/2>0$. This also gives $h(n)\le n$.

### Termination and lifetime

The polynomial $f(r)=\mathbb E r^{c(X_1)}$ is nondecreasing on $[0,\infty)$ and maps $[0,1]$ into itself, with $r^0=1$ also at zero. Its iterates from zero increase to $q\in[0,1]$, and continuity gives $f(q)=q$. For any $r\ge0$ with $f(r)\le r$, induction bounds every iterate by $r$, hence $q\le r$.

For $r\in[0,1]$ set $F_m=\mathbb E r^{Q_m}$ and $G_m=\mathbb E[\mathbf1_{\{Q_m>0\}}r^{Q_m-1}]$, with the integrand in $G_m$ defined to be zero at $Q_m=0$. Averaging over the next face on a live prefix, and keeping the value $1$ after absorption, gives
$$
F_0=r,\qquad F_{m+1}=F_m+(f(r)-r)G_m.
$$
At $r=q$ this gives $F_m=q$. Since $r^{Q_m}=1$ at $Q_m=0$ and is nonnegative elsewhere, $\Pr(Q_m=0)\le q$. The events $Q_m=0$ increase to $\{T<\infty\}$, so continuity of probability from below yields $p_0:=\Pr(T<\infty)\le q$.

If $p_0<q$, choose $p_0<r<q$. The iterate bound gives $f(r)>r$, so $F_m\ge r$. On $Q_m>0$, $r^{Q_m}\le r^{Q_m-1}$. On $Q_m=0$, termination has occurred. Consequently $F_m\le p_0+G_m$ and $G_m\ge r-p_0$. The recurrence forces $F_m\ge r+m(f(r)-r)(r-p_0)$, contradicting $F_m\le1$ for large $m$. Therefore $p_0=q$.

If $k=n$, then $f$ is the constant $1$. For $k<n$, the mean number of new pending rolls is
$$
M=\frac1n\sum_{x=k+1}^{n} x.
$$
It is $1$ when $k=n-1$ and exceeds $1$ when $k<n-1$, since the sum then includes both $n$ and $n-1$. Define the polynomial $D(r)=\mathbb E\sum_{i=0}^{c(X_1)-1}r^i$, taking an empty sum as zero. The finite geometric sum gives $f(r)-r=(1-r)(1-D(r))$, and $D(1)=M$. For $0\le r<1$, $D(r)<M$, since each term is at most its value at $1$ and the outcome $X_1=n\ge2$ includes a strictly smaller term $r$. When $M=1$, this gives $f(r)>r$ below $1$, forcing $q=1$. When $M>1$, continuity gives $D(r)>1$ for some $r\in[0,1)$, so $f(r)<r$ and the iterate bound gives $q<1$.

Suppose $k<n$ and $\mathbb E T$ were finite. Then $T<\infty$ almost surely. The counter tends to zero there and satisfies $0\le Q_m\le1+nT$, since each played roll can increase it by at most $n$. The bound is integrable under the supposition, so dominated convergence gives $\mathbb E Q_m\to0$. But $Q_m=1+Y_m(c-1)$, and the finite-prefix expectation formula gives $\mathbb E Q_m=1+(M-1)\mathbb E\min(m,T)\ge1$. This contradiction proves $\mathbb E T=\infty$.

### Signed expectations when the mean is nonzero

Take $k<n$ and $a\mu>0$. Let $d=a\mu/2>0$ and $p(x)=d-aw(x)$, of mean $-d$. The finite average $L(t)=\mathbb E e^{tp(X_1)}$ has $L(0)=1$ and derivative $-d$ at zero, so choose $t>0$ small enough that $L(t)\le1$. When a prefix is live, averaging over the next face multiplies $e^{tY_m(p)}$ by $L(t)$, and after absorption it leaves the value fixed. By induction $\mathbb E e^{tY_m(p)}\le1$ for every $m$.

On paths that stop, $Y_m(p)$ is eventually $dT-aC$. Define $U=e^{t(dT-aC)}$ on these paths and $U=0$ on infinite paths. This measurable nonnegative variable is bounded by the pointwise lower limit of $e^{tY_m(p)}$. Fatou's lemma therefore gives $\mathbb E U\le1$. The inequality $e^v\ge1+v$ gives $(dT-aC)_+\le U/t$ on paths that stop. Since $dT\ge0$ there, $H_{-a,0}\le U/t$ everywhere. Also, on a path that stops,
$$
dT\le(aC)_++(dT-aC)_+\le H_{a,\infty}+U/t.
$$
This bound holds on infinite paths with both sides infinite by the prescribed value of $H_{a,\infty}$. The left side has infinite expectation and $\mathbb E(U/t)\le1/t$. Thus $\mathbb E H_{a,\infty}=\infty$.

### Unrestricted sums at zero mean

Consider any face function $v$ with mean zero and a nonzero value at some face. Stop its partial-sum walk at the first time it reaches or exceeds a fixed level $A\ge0$. Denote the stopped sum after $m$ rolls by $V_m$. With $B=\sum_{x=1}^n|v(x)|$, one has $V_m\le A+B$ by induction, including at the first crossing. Write $p_A$ for the probability of ever reaching the level. This event is measurable as a countable union of finite-prefix events.

For $t>0$ put $K=e^{t(A+B)}$, $b=\mathbb E e^{tv(X_1)}-1$, $F_m=\mathbb E e^{tV_m}$ and $G_m=\mathbb E[\mathbf1_{\{V_m<A\}}e^{tV_m}]$. The inequality $e^u\ge1+u$, strict at the nonzero value, gives $b>0$. The next-face average gives $F_{m+1}=F_m+bG_m$. Hence $1\le F_m\le K$. On paths that never reach $A$, $V_m<A$ always. On the event of ever reaching $A$, the integrand in $F_m$ is at most $K$. This gives $F_m\le Kp_A+G_m$. If $Kp_A<1$, then $G_m\ge1-Kp_A>0$, and the recurrence would force $F_m$ to grow without bound. Thus $Kp_A\ge1$ for every $t>0$. Letting $t$ decrease to zero gives $p_A=1$.

Apply this to $v=w$ and $v=-w$ when $\mu=0$. Both functions have mean zero, and $w(1)=1$ since $k\ge1$. With probability one both walks reach every nonnegative integer level, by countable intersection. For either walk, choose a level above all its sums in a given finite prefix and above any prescribed real bound. A crossing must occur after the prefix. The two walks have sums $S_m$ and $-S_m$, so $S_m$ has limsup $+\infty$ and liminf $-\infty$. A convergent extended-real sequence has equal limsup and liminf, so there is no extended-real limit.

### The three-sided terminal distribution

For the fixed pair $(n,k)=(3,2)$, Lean evaluates the score and the number of new pending rolls for each face in $\{1,2,3\}$. The respective pairs are $(1,0)$, $(2,0)$ and $(-3,3)$. Lean also checks the fixed inequalities $1\le2$ and $2\le3$. Since $k=n-1$, the termination criterion gives almost-sure termination.

For a real frequency $t\in[0,\pi]$ define
$$
E(t)=2\sin((\pi-t)/6),\qquad J(t)=e^{3it/2}E(t),
$$
where $i$ is the imaginary unit. The sine is increasing on $[0,\pi/6]$ and $\sin(\pi/6)=1/2$, so $0\le E(t)\le1$. The triple-angle identity gives $3E(t)-E(t)^3=2\cos(t/2)$. In the following average, the first two terms sum to $e^{3it/2}2\cos(t/2)$ and the third is $e^{3it/2}E(t)^3$. Hence
$$
\frac{e^{it}+e^{2it}+e^{-3it}J(t)^3}{3}=J(t).
$$
On a live prefix with $Q_m=j+1$, factor $e^{itY_m}J(t)^j$ out of the next-face average of $e^{itY_{m+1}}J(t)^{Q_{m+1}}$. The remaining average is $J(t)$ by this identity, so the expected value is unchanged. At zero the expression stays fixed. Its expectation at time zero is $J(t)$. The integrand has modulus at most one, and on almost every path it eventually equals $e^{itC}$ by absorption. Dominated convergence for these measurable complex-valued functions gives $\mathbb E e^{itC}=J(t)$.

For an integer $z$, multiplying by $e^{-itz}$ and taking real parts gives
$$
\mathbb E\cos((C-z)t)=E(t)\cos((3/2-z)t).
$$
Every value of $C$ is an integer because the selected prefix payoff is a sum of signed integer face values. For any integer $\ell$, the cosine integral over $[0,\pi]$ is $\pi$ when $\ell=0$ and is $\sin(\ell\pi)/\ell=0$ when $\ell\ne0$. Fubini's theorem applies to $\cos((C-z)t)$, which is jointly measurable and bounded by one on the product of the probability space and the interval of finite length. Integrating the last expectation thus yields
$$
\pi\Pr(C=z)=\int_0^\pi E(t)\cos((3/2-z)t)\,dt.
$$
Put $u=\pi/6$, $b=4/3-z$, and $c=z-5/3$. The sine addition formula expresses the integrand as $\sin(u+bt)+\sin(u+ct)$. Neither slope is zero for integer $z$. The endpoint angles at $\pi$ are $-(z-3/2)\pi$ and $(z-3/2)\pi$, both with cosine zero. Integrating by the antiderivatives $-\cos(u+bt)/b$ and $-\cos(u+ct)/c$ gives
$$
\cos(u)(1/b+1/c)=\frac{6\sqrt3}{9(2z-3)^2-1},
$$
using $b+c=-1/3$ and $-36bc=9(2z-3)^2-1$. Division by $\pi$ proves the stated probability.

For either sign $s\in\{-1,1\}$ and each positive integer $r$, put $z=sr$. The denominator factor $D=9(2z-3)^2-1$ satisfies $0<D\le225r^2$. For the single input $(s,r)=(1,1)$, Lean evaluates $D=8$ and checks $0<8\le225$. For $s=1$ and $r\ge2$, one has $1\le2r-3\le5r$. For $s=-1$ and $r\ge1$, one has $1\le|2sr-3|=2r+3\le5r$. These inequalities give the bound in the remaining cases. Therefore $r\Pr(C=sr)\ge 6\sqrt3/(225\pi r)$. For a fixed sign, the events $C=sr$ are disjoint and measurable, and on each such event $(sC)_+=r$. Monotone convergence for the sum of their nonnegative weighted indicators bounds $\mathbb E(sC)_+$ below by the sum of $r\Pr(C=sr)$. The harmonic series diverges, so the expectation is infinite for both signs.

### Finite positive terminal expectation

If $k=n$, the terminal payoff is the first face and has finite positive mean $(n+1)/2$. Suppose $k<n$ and the game stops almost surely. The termination criterion forces $k=n-1$. In this case $\mu=(n-3)/2$. If $\mu\ne0$, take $a=\mu$ in the signed expectation result. The function $H_{a,\infty}$ then agrees almost surely with $(aC)_+$ and has infinite expectation, which rules out integrability of $C$ because $(aC)_+\le |a|\,|C|$. If $\mu=0$, then $(n,k)=(3,2)$, and the two infinite tail expectations again rule out integrability. This proves the claimed finite-expectation cutoff.

Under almost-sure termination, the only other admissible cutoff is $k=n-1$ when $n\ge2$. For $n\ge4$, the signed-tail result with $a=1$ gives a finite expectation for the negative part of the terminal payoff and an infinite expectation for its positive part, so its extended expectation is $+\infty$. For $n=2$, using $a=-1$ gives extended expectation $-\infty$. For $n=3$, both tails have infinite expectation, so the terminal expectation is undefined.

## Lean statements

- `OMA.S_mo_379086.main` states the full conjunction above. It uses `DieStream.lifetime` for the extended roll count, `DieFinite.finitePositive` for the joint termination, integrability, and positivity condition, and `DieAnswer.terminalPart` for the two choices of value on infinite paths. [Lean statement](statement.lean)
- `OMA.solution` proves that exact statement. The lemmas `RollGame.stopped_mean`, `RollGame.threshold_iff`, `RollGame.threshold_pos`, and `RollGame.integral_all_win` give the capped expectation identity, its cutoff and lower bound, and the all-win value. The upper bound on the cutoff follows by applying `RollGame.threshold_iff` at $k=n$.
- `RollGame.term_eq_q` and `RollGame.q_eq_one` give the termination probability and the criterion for it to be one. `RollGame.lifetime_infty` gives the infinite mean lifetime for $k<n$, `RollGame.signed_tails` gives the extended signed expectations, and `RollGame.oscillate` gives the zero-mean behavior of the unrestricted sums.
- `RollGame.char_amplitude` gives the characteristic function on $[0,\pi]$, `RollGame.cash_mass` gives every integer payoff probability for $(3,2)$, and `RollGame.both_critical_tails` gives both divergent payoff tails there. `RollGame.finite_iff` gives the finite positive terminal expectation criterion. [Lean proof](proof.lean)
