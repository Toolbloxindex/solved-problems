# Nonperiodicity for the coefficients of Ramanujan’s qω(q) modulo odd primes

Andrews and El Bachraoui identified $q\omega(q)$ as the coefficientwise limit of a family of generating functions for weighted two-color partitions. Their Corollary 3 proves nonperiodicity modulo $2$ by identifying the parity sequence with that of a partial theta series. Conjecture 1 asks for nonperiodicity modulo every odd prime. [Andrews and El Bachraoui, equations (1.6)–(1.8), Corollary 3 and Conjecture 1](https://arxiv.org/pdf/2612.08279v1#page=12)

Write $(a;q)_n=\prod_{j=0}^{n-1}(1-aq^j)$ and put
$$
W(q)=q\omega(q)=\sum_{n\ge0}\frac{q^{2n(n+1)+1}}{(q;q^2)_{n+1}^{\,2}}\in\mathbb Z[[q]].
$$

**Theorem 1.** For every odd prime $p$, the coefficient sequence of $W(q)$ is not eventually periodic modulo $p$. Equivalently, the image of $W(q)$ in $\mathbb F_p[[q]]$ is not in $\mathbb F_p(q)$.

## Proof

A power series over a finite field is rational if and only if its coefficients are eventually periodic. A sequence with eventual period $T$ has a generating function with denominator $1-q^T$. Conversely, a rational power series can be written with denominator having constant coefficient $1$. Comparing coefficients beyond the numerator degree gives a recurrence of fixed order in which the current coefficient is determined by the previous coefficients. The finitely many possible recurrence states give eventual periodicity. A polynomial has an eventually zero sequence.

Let $E_d(q)=\prod_{j\ge1}(1-q^{dj})$ and let $f(q)=\sum_{n\ge0}q^{n^2}/(-q;q)_n^2$. Watson’s identity in the normalization of Sun and Yao, equation (2.4), is
$$
f(q^8)-2q\omega(-q)-2q^3\omega(-q^4)
=S(q),\qquad S(q)=\frac{E_1(q)^2E_4(q)^8}{E_2(q)^5E_8(q)^4}.
$$
It holds in $\mathbb Z[[q]]$ by the Taylor expansions of the identity on the unit disk. [Watson, *The Final Problem*](https://doi.org/10.1112/jlms/s1-11.1.55), [Sun and Yao, equation (2.4)](https://arxiv.org/pdf/2604.05403v1#page=3)

For completeness, write $\Theta(q)=\sum_{r\in\mathbb Z}q^{r^2}$. The Jacobi triple product gives $\Theta(-q)=E_1(q)^2/E_2(q)$. To compute the difference $\Theta(q)-\Theta(-q)$, only odd $r=2j+1$ contribute, so
$$
\Theta(q)-\Theta(-q)=2q\sum_{j\in\mathbb Z}(q^8)^{j(j+1)/2}
=4q\frac{E_{16}(q)^2}{E_8(q)}.
$$
The second equality follows by using $z=-q^8$ and base $q^8$ in the triple product
$\sum_{j\in\mathbb Z}(-1)^j z^j x^{j(j-1)/2}=(z;x)_\infty(x/z;x)_\infty(x;x)_\infty$.
Since $E_2,E_4,E_8$ are invariant under $q\mapsto -q$, this gives
$$
S(-q)-S(q)=4qP(q),\qquad
P(q)=\frac{E_4(q)^8E_{16}(q)^2}{E_2(q)^4E_8(q)^5}.
$$
[Jacobi triple product, NIST DLMF 17.8.1 and 20.5.4](https://dlmf.nist.gov/17.8#E1)

Subtract Watson’s identity at $q$ from its evaluation at $-q$. Using the odd-part formula and $W(q)=q\omega(q)$ gives
$$
W(q)-W(-q)-2q^{-1}W(-q^4)=2qP(q).
$$
The term $q^{-1}W(-q^4)$ is a power series. Fix an odd prime $p$. If $W\bmod p$ is rational, then so are the two substituted series. Since $2$ is invertible modulo $p$, the displayed identity implies that $P\bmod p$ is rational.

We show that this is impossible. Define $H(q)=qP'(q)/P(q)$. The product has constant term $1$, so $H$ is a power series over the integers and its reduction modulo $p$ agrees with the same operation on the reduced product. If $P\bmod p$ is rational, $H\bmod p$ is rational by the quotient rule, and there is an eventual period $T\ge1$ for the coefficients of $H\bmod p$.

For each $d\ge1$, differentiating finite products and passing coefficientwise to the limit gives
$$
q\frac{E_d'(q)}{E_d(q)}
=-\sum_{j\ge1}\frac{dj\,q^{dj}}{1-q^{dj}}
=-d\sum_{r\ge1}\sigma_1(r)q^{dr},
\qquad \sigma_1(r)=\sum_{j\mid r}j .
$$
Consequently, for every positive odd $r$,
$$
[q^{2r}]H(q)=8\,\sigma_1(r).
$$
Indeed, at degree $2r$ only the factor $E_2(q)^{-4}$ in $P(q)$ contributes to the logarithmic derivative.

Take a prime $\ell\equiv1\pmod{2pT}$. To obtain such a prime directly, let $M=2pT$ and take any prime divisor of $\Phi_M(M)$, where $\Phi_M$ is the $M$th cyclotomic polynomial. This integer is greater than $1$ since each complex root of $\Phi_M$ has modulus $1$ and $M\ge6$. The constant term of $\Phi_M$ is $1$ for $M>1$, so $\ell\nmid M$. The polynomial $X^M-1$ is squarefree modulo $\ell$, since $\ell\nmid M$, so its cyclotomic factors have disjoint roots. Thus the residue of $M$ modulo $\ell$ has multiplicative order $M$ and $M\mid\ell-1$.

The exponents $2\ell^j$ all lie in the same class modulo $T$ and grow without bound. The divisor-sum formula gives
$$
[q^{2\ell^j}]H(q)=8(1+\ell+\cdots+\ell^j)\equiv 8(j+1)\pmod p.
$$
Consecutive values of $j$ give distinct residues because $p$ is odd. This contradicts eventual periodicity and proves the theorem.

For an alternative arithmetic proof, set $g(r)=\sigma_1(r)$ at odd $r$ and $g(r)=0$ at even $r$. Eventual period $T$ for $H$ would give eventual period $2T$ for $g$ modulo $p$. At every prime $\ell\equiv1\pmod{2p}$, the multiplicative function $g$ has $g(\ell)\equiv2$ and $g(\ell^{p-1})\equiv0$ modulo $p$. There are infinitely many such primes by Dirichlet’s theorem. Yazdani’s criterion therefore excludes automaticity in every base $k\ge2$ for $g\bmod p$. An eventually periodic sequence is automatic in every such base, giving the same contradiction. [Yazdani, Theorem 2, pp. 652–653](https://www.numdam.org/item/JTNB_2001__13_2_651_0.pdf#page=3)

## Verification

The written proof received independent machine review. Human expert and Lean kernel verification are pending. The finite computations can be rerun using the [replay instructions](REPLAY.md).
