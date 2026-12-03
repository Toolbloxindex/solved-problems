# A counterexample to the uniform logarithmic bound on the expected maximum of squared chirp sums

## Source and exact scope

The MathOverflow problem *Bounding expected value of maximum of dot product with random chirp* asks whether the expected maximum of the squared chirp sums has a uniform logarithmic bound. The Lean statement, credited to @bufoproover, formulates this remaining question under the conventions below. The counterexample answers it in the negative. [MathOverflow problem](https://mathoverflow.net/questions/181220)

Here $n$ is the vector length and $N$ is the Fourier grid size. The grid condition $n<N/2$ uses real division. Both the summation index $a$ and the frequency index $k$ run from $0$ to $n-1$, corresponding to $a-1$ and $k-1$ in the one-based description. For a fixed vector $x\in\mathbb C^n$ and a real parameter $\gamma$, write

$$
G_x(k,\gamma)=\sum_{a=0}^{n-1}
x_a\exp\!\left(-2\pi i\left(\frac{ak}{N}+\gamma a^2\right)\right).
$$

The maximum over $k$ is taken for each $\gamma$ before averaging over the uniform distribution on $[0,1]$. Thus the expectation is the Lebesgue integral over $[0,1]$. The logarithm is natural, and $1+\log n$ is positive even at $n=1$.

**Counterexample.** For every real $C>0$ there exist positive integers $n,N$ with $n<N/2$ and a vector $x\in\mathbb C^n$ with $\sum_{a=0}^{n-1}|x_a|^2=1$ such that

$$
\int_0^1 \max_{0\le k<n}|G_x(k,\gamma)|^2\,d\gamma
> C(1+\log n).
$$

## Proof

### Simultaneous approximation by base-$32$ digits

The Lean proof credits @thomasharvey94 with the digit alignment argument. For every integer $q\ge 0$ and every sequence of real targets $(\alpha_r)_{r\ge 0}$, there is an integer $v$ with $0\le v<32^q$ such that for each $0\le r<q$ there is an integer $z_r$ with

$$
\left|32^r\frac{v}{32^q}-\alpha_r-z_r\right|\le \frac1{32}.
$$

For $q=0$, take $v=0$. For the step from $q$ to $q+1$, apply the induction hypothesis to the shifted targets $(\alpha_{r+1})_{r\ge 0}$ to obtain $v'$. Let $f=\alpha_0-\lfloor\alpha_0\rfloor$ and $b=\lfloor 32f\rfloor$. Then $0\le b<32$, and $v=b32^q+v'$ satisfies $0\le v<32^{q+1}$. Both $v/32^{q+1}=(b+v'/32^q)/32$ and $f$ lie in $[b/32,(b+1)/32)$, so the estimate at $r=0$ holds with $z_0=-\lfloor\alpha_0\rfloor$. For $r=s+1$, the identity

$$
32^{s+1}\frac{v}{32^{q+1}}=32^s\frac{v'}{32^q}+32^s b
$$

shows that the estimate for the shifted target $\alpha_{s+1}$ persists after adding the integer $32^s b$ to its integer correction.

### The vector and its support

Let $d$ be a positive integer, to be chosen in terms of $C$, and set

$$
m=32^d,\qquad L=3m+1,\qquad n=32^L,\qquad N=4n.
$$

Then $n>0$ and $N/2=2n>n$. For integers $0\le i<m$ and $0\le \ell<d$, define

$$
j=2m+32^\ell-i,\qquad a_{i,\ell}=4(32^i+32^j).
$$

Since $i<m$ and $0<32^\ell<m$, we have $i<j<L$ and $i+j=2m+32^\ell$. Consequently $a_{i,\ell}\le 8\cdot32^{L-1}<n$. To see that the indices $a_{i,\ell}$ are distinct, note that when $i<j$, the sum $32^i+32^j$ lies in $[32^j,32^{j+1})$. Equality of two such sums determines the same $j$, and subtracting $32^j$ determines the same $i$, since the powers of $32$ are strictly increasing. The equation for $i+j$ then determines $32^\ell$, hence $\ell$.

Let $S$ be the set of these $md$ indices, put $\rho=\sqrt{md}$, and define $x_a=1/\rho$ on $S$ and $x_a=0$ elsewhere. Since $m,d>0$, this is well-defined and its squared Euclidean norm is $md/\rho^2=1$. The vector depends only on $d$.

### Aligning the phases

Fix any real $\gamma$. Apply the digit approximation with $q=d$ and targets $-32\gamma\,32^{2m+32^\ell}$ to obtain $u$ with $0\le u<32^d$. Put $\theta=u/32^d$. For every $0\le\ell<d$ there is an integer $w_\ell$ with

$$
\left|32^\ell\theta+32\gamma\,32^{2m+32^\ell}-w_\ell\right|\le \frac1{32}.
$$

Next apply the digit approximation with $q=L$ and targets

$$
\phi_r=(r-m)\theta-\gamma(4\cdot32^r)^2.
$$

This gives one frequency $0\le k<32^L=n$ and, for each $0\le r<L$, an integer $z_r$ with

$$
\left|32^r\frac{k}{32^L}-\phi_r-z_r\right|\le \frac1{32}.
$$

For $a=a_{i,\ell}$, the spatial term $ak/N$ is $(32^i+32^j)k/32^L$. Expanding the quadratic term and using $i+j=2m+32^\ell$ gives

$$
\begin{aligned}
\gamma a^2+\phi_i+\phi_j
&=(i+j-2m)\theta+32\gamma\,32^{i+j}\\
&=32^\ell\theta+32\gamma\,32^{2m+32^\ell}.
\end{aligned}
$$

The square terms at $i$ and $j$ cancel, leaving the mixed term $32\gamma\,32^{i+j}$. It follows that $ak/N+\gamma a^2-(z_i+z_j+w_\ell)$ is the sum of the two approximation errors at $r=i,j$ and the first approximation error at $\ell$. Its absolute value is at most $3/32$ by the triangle inequality.

For any $t$ within $3/32$ of an integer $z$, the real part of $\exp(-2\pi i t)$ is $\cos(2\pi|t-z|)$ by the evenness and $2\pi$-periodicity of cosine. Because $0\le 2\pi|t-z|\le 2\pi(3/32)\le\pi/3$, the monotonic decrease of cosine on $[0,\pi]$ gives a real part of at least $\cos(\pi/3)=1/2$. This applies simultaneously to every $a\in S$ for the frequency just chosen.

### The lower bound and the contradiction

Each of the $md$ supported terms contributes at least $1/(2\rho)$ to the real part of $G_x(k,\gamma)$, so that real part is at least $md/(2\rho)=\rho/2$. The squared modulus is the sum of the squares of the real and imaginary parts, so it is at least $\rho^2/4=md/4$. Thus the maximum is at least $md/4$ for every $\gamma$.

For each fixed $a,k$, the phase is continuous in $\gamma$ by continuity of affine functions and of the complex exponential. Finite sums and squared modulus preserve continuity, and the maximum over the nonempty finite set of frequencies is continuous as well. Hence the maximum and the constant $md/4$ are integrable on $[0,1]$. Monotonicity of the integral and the unit length of the interval give

$$
\int_0^1\max_{0\le k<n}|G_x(k,\gamma)|^2\,d\gamma\ge \frac{md}{4}.
$$

Now let $C>0$ and take $B=\log 32\ge 0$. The Archimedean property supplies an integer $d>4C(1+4B)$, which is positive. For the parameters above, the power rule for the logarithm gives $\log n=(3m+1)B$. Since $m\ge 1$,

$$
1+(3m+1)B\le m(1+4B),
$$

with the difference between the right and left sides equal to $(m-1)(1+B)$. It follows that

$$
\int_0^1\max_{0\le k<n}|G_x(k,\gamma)|^2\,d\gamma
\ge \frac{md}{4}
> C m(1+4B)
\ge C(1+\log n).
$$

## Lean statements

- `OMA.S_mo_181220.main` states the proposed upper bound for a single positive constant $C$, uniformly over the allowed $n,N$ and unit vectors. [Lean statement](statement.lean)
- The private declarations in `OMA.Chirp181220` implement the construction. `align` proves simultaneous digit approximation. `secondIndex` and `address` define $j$ and $a_{i,\ell}$, and `indices` proves the bounds and sum relation for $i,j$. `address_unique` proves uniqueness of the ordered exponents from their power sum, and `address_injective` proves that the support indices are distinct.
- In the same namespace, `phase` defines the complex exponential used in the chirp, `phase_re` proves the real-part bound near an integer, and `align_chirp` finds a single frequency at which that bound holds throughout the support. `continuous_phase` gives continuity in $\gamma$ for fixed indices and grid size.
- `OMA.disproof` negates the type of `OMA.S_mo_181220.main`. It builds the unit vector, integrates the pointwise lower bound, and derives the contradiction for any proposed $C>0$. [Lean proof](proof.lean)
