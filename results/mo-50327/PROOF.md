# The corrected and original Möbius–Gamma products tend to $e^z$ for complex $z$ outside the negative integers, with a Möbius sum criterion for convergence to $e^x$ at nonzero real $x>-1$

## Source and exact scope

David Feldman's MathOverflow problem asks whether a Gamma product weighted by the Möbius function occurs in the literature. He suggests $e^x$ as the limit and connects convergence to the prime number theorem. The theorem below gives a supporting result for those analytic observations. Statement credited to @romechenko (upstream commit `1fe02cfaddb20189f25889b49d420d807af438ed`). [MathOverflow problem](https://mathoverflow.net/questions/50327)

In comments on the problem, Feldman outlined an inclusion–exclusion approach to the proposed limit for large positive integers and pointed to the role of the prime number theorem in convergence. The literature question has no answer in the thread. [Comment on the limit](https://mathoverflow.net/questions/50327#comment123763_50327), [comment on convergence](https://mathoverflow.net/questions/50327#comment123784_50327)

Write $\Gamma$ for the complex Gamma function, $\gamma$ for the Euler–Mascheroni constant, and $\mu$ for the Möbius function, with $\mu(1)=1$. On a product of $r$ distinct primes, $\mu$ is $(-1)^r$, and it vanishes on integers divisible by a prime square. The partial products use the initial segment of the positive integers. The Gamma factors are raised to integer powers, with exponent zero giving $1$ and exponent $-1$ taking the reciprocal. For $N\in\mathbb N$, put

$$
M_N=\sum_{n=1}^{N}\frac{\mu(n)}n,\qquad
P_N(z)=(1+z)\prod_{n=1}^{N}\Gamma(1+z/n)^{\mu(n)},\qquad
Q_N(z)=P_N(z)e^{\gamma zM_N}.
$$

At $N=0$ the sum is $0$ and the product of Gamma factors is $1$, so $P_0(z)=Q_0(z)=1+z$.

At each complex input outside the negative integers, the original product and the product with the exponential correction both approach the exponential of the input as the cutoff grows. At any nonzero real input greater than $-1$, the original product approaches that value exactly when the partial sums of the weights $\mu(n)/n$ tend to zero.

**Theorem.** The following limits are taken as $N\to\infty$ through the natural numbers. For every $z\in\mathbb C\setminus\{-1,-2,-3,\ldots\}$,

$$
\lim_{N\to\infty}Q_N(z)=e^z,\qquad \lim_{N\to\infty}P_N(z)=e^z.
$$

For every $x\in\mathbb R$ with $x>-1$ and $x\ne0$, evaluated as a complex input to $P_N$, we have

$$
\lim_{N\to\infty}P_N(x)=e^x
\quad\Longleftrightarrow\quad
\lim_{N\to\infty}M_N=0.
$$

## Proof

### The corrected Gamma factors

For complex $w$ outside the negative integers and $m\ge1$, set

$$
L(w,m)=w/m-\log(1+w/m),
$$

using the principal complex logarithm as in Lean. Set $L(w,0)=0$. The series $\sum_{m\ge1}L(w,m)$ converges absolutely for each fixed $w$. Indeed, Mathlib's logarithm estimate for $|u|<1$ gives

$$
|u-\log(1+u)|\le \frac{|u|^2}{2(1-|u|)}.
$$

For all sufficiently large $m$, $|w/m|\le 1/2$, so $|L(w,m)|\le |w|^2/m^2$. Enlarging the constant to absorb the finitely many earlier terms gives $|L(w,m)|\le C_w/m^2$ for all $m\ge1$. The inverse-square series is summable by the $p$-series criterion. For this exponent Lean verifies $1<2$ in $\mathbb N$.

Each $1+w/m$ is nonzero on this domain, so exponentiating the finite sum gives

$$
\exp\left(\sum_{m=1}^N L(w,m)\right)
=\frac{e^{wH_N}}{\prod_{m=1}^N(1+w/m)},\qquad
H_N=\sum_{m=1}^N\frac1m.
$$

For $N\ge1$ and $w\ne0$, use $(1+w/m)=(w+m)/m$ to write the right side as

$$
w\left(\frac{N!N^w}{w(w+1)\cdots(w+N)}\right)e^{w(H_N-\log N)}.
$$

All denominator factors are nonzero and $N^w=e^{w\log N}$ with real $\log N$. The parenthesized expression is Euler's Gamma approximant. Mathlib gives its limit $\Gamma(w)$ and the limit $H_N-\log N\to\gamma$. The Gamma recurrence gives $w\Gamma(w)=\Gamma(1+w)$ for this $w$. By continuity of the exponential and multiplication,

$$
\exp\left(\sum_{m\ge1}L(w,m)\right)=\Gamma(1+w)e^{\gamma w}.
$$

For $w=0$ this identity follows from $L(0,m)=0$ and $\Gamma(1)=1$.

Now fix $z$ outside the negative integers. Every $z/n$ for $n\ge1$ is also outside them, since $z/n=-m$ with $m\ge1$ would give $z=-nm$. The identity just proved, and the rule $e^{kv}=(e^v)^k$ for integer $k$, give

$$
Q_N(z)=(1+z)\exp\left(
  \sum_{n=1}^N\mu(n)\sum_{m\ge1}L(z/n,m)
\right).
$$

Here the exponential correction distributes into the finite product since $\gamma zM_N=\sum_{n=1}^N\mu(n)\gamma z/n$.

Since $L(z/n,m)=L(z,nm)$, the double series in this expression is dominated in absolute value by the summable array $C_z/(n^2m^2)$, using $|\mu(n)|\le1$. Absolute summability permits both summing row by row and regrouping by the product $k=nm$. For each $k\ge1$ the regrouped term is

$$
L(z,k)\sum_{n\mid k}\mu(n).
$$

The divisor sum is $1$ for $k=1$ and $0$ for $k>1$, by the Möbius convolution identity with the constant-one function on positive integers. Equivalently, for $k>1$ the nonzero terms sum over subsets of its distinct prime divisors and cancel. The series therefore sums to $L(z,1)$. Since $1+z\ne0$,

$$
\lim_{N\to\infty} Q_N(z)
=(1+z)e^{L(z,1)}
=(1+z)\frac{e^z}{1+z}
=e^z.
$$

### The Möbius sum tends to zero

Put $F(t)=M_{\lfloor e^t\rfloor}$ for real $t$, viewing its values in $\mathbb C$. This is a measurable step function. For $t<0$ it is zero, and $F(0)=M_1=1$. For integers $1\le a\le b$,

$$
|M_b-M_a|\le\sum_{j=a+1}^b\frac1j\le\log b-\log a.
$$

The last inequality follows by summing $1/j\le\log j-\log(j-1)$ for $j\ge2$, which follows from $\log v\le v-1$ at $v=(j-1)/j$.

For $0\le t\le u$, set $a=\lfloor e^t\rfloor$ and $b=\lfloor e^u\rfloor$. If $a=b$ the increment is zero. Otherwise the first step from $a$ to $a+1$ contributes at most $1/(a+1)\le e^{-t}$. The remaining steps contribute at most $\log b-\log(a+1)\le u-t$. Thus

$$
|F(u)-F(t)|\le u-t+e^{-t}.
$$

Taking $t=0$ and using $F(0)=1$ yields $|F(u)|\le u+2$ for $u\ge0$, and hence $|F(t)|\le |t|+2$ everywhere. We also have $|F(u)-F(t)|\le |u-t|+2$ globally. This follows from the increment bound if both arguments are nonnegative, from vanishing if both are negative, and from the growth bound at the nonnegative argument if they are on opposite sides of zero.

Let $Z(s)=s\zeta(1+s)$ for $s\ne0$ and $Z(0)=1$, and put $B(s)=1/Z(s)$ where $Z(s)\ne0$. The imported zeta results give differentiability away from the pole at $1$, residue $1$ at that pole, and nonvanishing on $\operatorname{Re}w\ge1$ away from the pole. Thus $Z$ is continuous at zero by the residue limit, continuous away from zero by differentiability, and nonzero throughout $\operatorname{Re}s\ge0$. In particular $B$ is continuous at every point of the closed right half-plane.

For $\sigma=\operatorname{Re}s>0$, the Dirichlet series of $\mu(n)/n$ at $s$ is the Möbius Dirichlet series at $1+s$. It converges absolutely since its terms have absolute values at most $n^{-1-\sigma}$. The imported Dirichlet-series identity there gives its value $1/\zeta(1+s)$, using the convolution of $\mu$ with the constant-one function. Abel summation in Mathlib gives

$$
\sum_{n\ge1}\frac{\mu(n)}{n^{1+s}}
=s\int_1^\infty M_{\lfloor v\rfloor}v^{-1-s}\,dv.
$$

Its partial-sum growth hypothesis holds with exponent $\sigma/2$, since $M_N=F(\log N)$ for $N\ge1$ and $\log N+2=O(N^{\sigma/2})$. This exponent is below $\sigma$. Divide by $s$ and substitute $v=e^t$, whose Jacobian is $e^t$. Using $F(t)=0$ for $t<0$ gives the Laplace transform

$$
\int_{\mathbb R}e^{-st}F(t)\,dt=B(s)\qquad(\operatorname{Re}s>0).
$$

Consequently for any $h>0$, changing variables again gives $\int_{\mathbb R}e^{-st}F(ht)\,dt=h^{-1}B(s/h)$ in the same half-plane.

### Fourier smoothing and removal of the smoothing

Take the smooth bump $b$ used in the proof, with inner radius $1/2$ and outer radius $1$. It equals $1$ at zero and vanishes for $|\xi|\ge1$. Regard it as a complex-valued Schwartz function and let

$$
K(y)=\int_{\mathbb R} e^{2\pi i y\xi} b(\xi)\,d\xi
$$

be its inverse Fourier transform. The Fourier transform preserves the Schwartz class and inverts this inverse transform. In particular $K$ is integrable, $|y|\,|K(y)|$ is integrable, and $\int_{\mathbb R}K=b(0)=1$ by evaluating the Fourier transform at zero.

Fix $h>0$. For $a>0$, set $f_a(t)=e^{-at}F(ht)$. This is integrable because it vanishes for negative $t$ and is bounded on $t\ge0$ by $e^{-at}(ht+2)$. In the convolution with $K$, changing variables by $t=x-y$, inserting the inverse Fourier formula for $K(x-t)$, and applying Fubini gives

$$
\int_{\mathbb R}K(y) f_a(x-y)\,dy
=\int_{\mathbb R}e^{2\pi i x\xi}\, b(\xi)h^{-1}
 B\bigl((a+2\pi i\xi)/h\bigr)\,d\xi .
$$

The absolute value of the double integrand is $|b(\xi)|\,|f_a(t)|$, which is integrable. The inner integral in $t$ is the scaled Laplace transform at $a+2\pi i\xi$, whose real part is positive.

Take $a=1/(j+1)\to0$ for $j\in\mathbb N$. For fixed $x$, the left integrands are bounded by $|K(y)|(h(|x|+|y|)+2)$. The damping factor is at most $1$ when $x-y\ge0$, and the integrand is zero when $x-y<0$. The bound is integrable by the first moment of $K$. On the right, the frequency factor is supported in $[-1,1]$ and is bounded uniformly in $a\in[0,1]$ there, by continuity on the compact rectangle $[0,1]\times[-1,1]$. Dominated convergence on both sides and uniqueness of the limit show that

$$
S_h(x)=\int_{\mathbb R}K(y)F(h(x-y))\,dy
$$

is the inverse Fourier transform of the continuous, compactly supported function $\xi\mapsto b(\xi)h^{-1}B(2\pi i\xi/h)$. This frequency function is integrable. The Riemann–Lebesgue lemma gives $S_h(x)\to0$ as $x\to+\infty$, since the inverse Fourier transform is the forward transform evaluated at $-x$.

To recover $F$, let $A=\int_{\mathbb R}|y|\,|K(y)|\,dy$. By the unit mass of $K$ and the triangle inequality,

$$
|F(hx)|\le |S_h(x)|+hA+\int_{\mathbb R}E_x(y)\,dy,
\qquad
E_x(y)=|K(y)|\max\bigl(|F(hx)-F(h(x-y))|-h|y|,0\bigr).
$$

Indeed, the difference between $F(hx)$ and $S_h(x)$ is the integral of $K(y)(F(hx)-F(h(x-y)))$, whose absolute value is bounded pointwise by $h|y|\,|K(y)|+E_x(y)$. The global increment bound gives $0\le E_x(y)\le2|K(y)|$, justifying integrability. For each fixed $y$ and $x\ge\max(y,0)$, both arguments of $F$ are nonnegative and their smaller value is $h(x-\max(y,0))$. The sharper increment bound gives

$$
E_x(y)\le |K(y)|e^{-h(x-\max(y,0))}\longrightarrow0.
$$

Dominated convergence now gives $\int_{\mathbb R}E_x(y)\,dy\to0$ as $x\to+\infty$. Given $\varepsilon>0$, choose $h=\varepsilon/(4(A+1))$ so $hA<\varepsilon/2$. For this fixed $h$, the other two terms in the bound for $|F(hx)|$ have sum less than $\varepsilon/2$ for all sufficiently large $x$. Since $h>0$, $hx$ runs through a full tail of the real line. Thus $F(t)\to0$ as $t\to+\infty$, and $M_N=F(\log N)\to0$ as $N\to\infty$.

### Removing the correction and proving the equivalence

Whenever $M_N\to0$, we have $e^{\gamma zM_N}\to1$. This factor is nonzero for every $N$, so dividing $Q_N(z)$ by it gives $P_N(z)\to e^z$ for each allowed $z$. The Möbius sum limit just proved establishes this convergence unconditionally on that domain.

For the converse, let $x$ be real with $x>-1$ and $x\ne0$. The first inequality ensures that $x$ lies outside the negative integers, so $Q_N(x)\to e^x$. If $P_N(x)\to e^x$ as well, then $P_N(x)$ is eventually nonzero since $e^x\ne0$. The quotient $Q_N(x)/P_N(x)=e^{\gamma xM_N}$ therefore tends to $1$. Taking real parts gives $e^{\gamma xM_N}\to1$ as a limit in $\mathbb R$. These real exponentials are positive, so applying the real logarithm, which is continuous at $1$, gives $\gamma xM_N\to0$. Mathlib's bound $\gamma>1/2$ and the hypothesis $x\ne0$ give $\gamma x\ne0$. Dividing by this constant proves $M_N\to0$ and completes the equivalence.

## Lean statements

- `OMA.S_mo_50327.mobiusPartial`, `OMA.S_mo_50327.gammaProduct`, and `OMA.S_mo_50327.correctedProduct` define $M_N$, $P_N(z)$, and $Q_N(z)$.
- `OMA.S_mo_50327.main` states the two complex limits and the equivalence for nonzero real $x>-1$. `OMA.solution` proves that statement.
- In `OMA.P_mo_50327`, `exp_tsum_logTerm` gives the exponential identity for the Gamma factor, `mobiusLog_sums` regroups the absolutely summable double series, and `corrected_limit` proves the limit of $Q_N(z)$.
- In the same namespace, `laplace_integral` identifies the Laplace transform of $F$, `logPartial_smoothing` proves decay after convolution, and `logPartial_of_smoothing` recovers the limit of $F$. The declaration `mobiusPartial_limit` concludes that $M_N\to0$.
- The declarations `gamma_limit_of_mobius` and `mobius_limit_of_gamma` give the implications via division by the exponential correction and the real logarithm, respectively.

[Lean statement](statement.lean) · [Lean proof](proof.lean)
