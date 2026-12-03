# Discriminant ratios for the minimal polynomial of $2\cos(\pi/n)$

## Source and exact scope

[OEIS A215041](https://oeis.org/A215041), entered by Wolfdieter Lang in 2012, concerns the ratio of a power of $n$ to the discriminant of the minimal polynomial of $2\cos(\pi/n)$. The checked result gives all three formulas for $n\ge 2$.

**Theorem.** For $n\ge2$ let $C_n$ be the monic minimal polynomial of $2\cos(\pi/n)$ over $\mathbb Q$, let $d=\deg C_n$, and write $D$ for its discriminant, the product of the squared differences over unordered pairs of roots. Put $a(n)=n^d/D$. Then:

- If $n=2^k$ with $k\ge1$, then $a(n)=2$.
- If $n=p^k$ with $p$ an odd prime and $k\ge1$, then $a(n)=p^{(p^{k-1}+1)/2}$.
- If $n$ is composite and is no power of a prime, then $a(n)=\prod_{p\mid n,\ p\text{ odd prime}}p^{d/(p-1)}$.

## Proof

Let $\zeta=e^{\pi i/n}$, $t=\zeta+\zeta^{-1}$, $F=\mathbb Q(t)$ and $K=\mathbb Q(\zeta)$. Since $\zeta$ satisfies $X^2-tX+1=0$ and is nonreal whereas $F$ is real, $[K:F]=2$. Thus $2d=\varphi(2n)$. The expression $X^d C_n(X+X^{-1})$ is a monic polynomial of degree $2d$ and vanishes at $\zeta$. It equals the cyclotomic polynomial $\Phi_{2n}$. Differentiating and evaluating at $\zeta$ gives

$$
\Phi_{2n}'(\zeta)=\zeta^d(1-\zeta^{-2})C_n'(t).
$$

For a monic separable polynomial, the product of its derivatives at its roots equals its discriminant up to sign: each unordered pair contributes the two differences in opposite orders. The products here are field norms. Every conjugate of $t$ is of the form $\zeta^j+\zeta^{-j}$ and is real, so $D>0$. The norm of a root of unity has absolute value one, and the norm of $C_n'(t)$ from $K$ is the square of its norm from $F$. Consequently

$$
|\operatorname{disc}(\Phi_{2n})|=D^2\,|N_{K/\mathbb Q}(\zeta^2-1)|.
$$

The cyclotomic discriminant formula, applied to the integral power basis of $K$, gives $|\operatorname{disc}(\Phi_{2n})|=(2n)^{2d}/\prod_{p\mid 2n}p^{2d/(p-1)}$, with the product over primes. Also $\zeta^2$ is a primitive $n$-th root and its field has degree $\varphi(n)$, so

$$
|N_{K/\mathbb Q}(\zeta^2-1)|=|\Phi_n(1)|^e,\qquad
e=\frac{\varphi(2n)}{\varphi(n)}=
\begin{cases}2&n\ \text{even},\\1&n\ \text{odd}.\end{cases}
$$

For $n=2$ this norm is $4$, since $\zeta^2=-1$ and $[K:\mathbb Q]=2$. Cancelling the factor at $p=2$ gives

$$
a(n)^2=|\Phi_n(1)|^e
\prod_{\substack{p\mid n\\p\text{ odd prime}}}p^{2d/(p-1)}.
$$

For $n>1$, $\Phi_n(1)$ is $p$ if $n$ is a power of $p$ and $1$ otherwise. Indeed, evaluating the factorization of $(X^n-1)/(X-1)$ at $1$ gives $n=\prod_{m\mid n,\ m>1}\Phi_m(1)$. Induction on $n$ gives the stated values: the proper prime-power divisors contribute $p^{k-1}$ for $n=p^k$, and all the prime-power divisors together contribute $n$ when $n$ has at least two distinct prime factors.

For a power of two, the product over odd primes is empty and the extra norm factor is $2^2$. For an odd prime power $p^k$, we have $e=1$ and $2d=(p-1)p^{k-1}$, so the squared ratio is $p^{1+p^{k-1}}$. The exponent is even. For the remaining composite $n$ the extra norm factor is $1$. For each odd prime $p\mid n$, the integer $p-1$ divides $d$: if $n$ is even then $d=\varphi(n)$, and if $n$ is odd then there is a second odd prime divisor $q$ and $(p-1)(q-1)\mid 2d$, with $q-1$ even. Taking positive square roots gives the three formulas.

## Lean statements

`OMA.S_oeis_a215041.main` states the three formulas. `a215041_field_formula` gives the field calculation used by `OMA.solution`.

[Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030011/results/oeis-a215041/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030011/results/oeis-a215041/proof.lean)
