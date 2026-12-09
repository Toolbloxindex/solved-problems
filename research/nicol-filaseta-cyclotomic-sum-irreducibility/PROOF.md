# Non-cyclotomic irreducibility for prime-multiple shifted cyclotomic products on almost all ternary supports and large-prime extensions

A conjecture of Filaseta, Martirosyan and Swan asserts that the product of two cyclotomic polynomials becomes irreducible over the rationals after adding one and removing all cyclotomic factors. We prove the case in which the second index is the first index times a prime coprime to it, and the first index has exactly three distinct odd prime factors outside an explicit finite set of possible exceptions. We also prove this irreducibility when the odd prime factors come from a squarefree seed enlarged by any fixed number of distinct sufficiently large primes. The seed can be one or an odd squarefree index whose cyclotomic polynomial plus one is irreducible. An exact modular computation verifies the seed one hundred five, giving infinitely many supports with coincident divisor subset sums. The proofs lift coefficient autocorrelations to two variables and use irreducibility under power substitution.

## Introduction

Write $\Phi_a$ for the $a$th cyclotomic polynomial. The non-cyclotomic part of a polynomial in $\mathbb Z[x]$ is the quotient by its monic cyclotomic factors with their multiplicities. Filaseta, Martirosyan and Swan [Filaseta, Martirosyan and Swan, Conjecture 1.5, p. 3](https://arxiv.org/pdf/2610.05568v1#page=3) ask whether the non-cyclotomic part of $\Phi_m\Phi_n+1$ is irreducible over $\mathbb Q$ for all $m,n>1$. They report verifying both indices through 500. They prove infinite families with disjoint odd prime supports by finding multiples with binary coefficients away from the constant term [Filaseta, Martirosyan and Swan, Theorem 6.6(ii)](https://arxiv.org/pdf/2610.05568v1#page=3). Their prime-adjoining result requires such a multiplier and excludes terms whose exponents differ by one [Filaseta, Martirosyan and Swan, Theorem 6.8](https://arxiv.org/pdf/2610.05568v1#page=3). We study pairs where $n=\ell m$ for a prime $\ell\nmid m$. A preliminary argument by the present author on 9 December 2026 gave the prime-multiple reduction and a sufficient test excluding all divisor subset-sum collisions. The results here also handle supports with such collisions.

For an integer $m>1$, its odd radical is the product of the distinct odd primes dividing $m$. Let $K(s)=2(s+1)3^s$ and $S_t=2^{2+2^t}$ for positive integers $s,t$.

**Theorem 1.** Let $d$ be an odd squarefree positive integer. If $d>1$, assume $\Phi_d(x)+1$ is irreducible over $\mathbb Q$. Let $v>1$ be odd and squarefree, with $\gcd(d,v)=1$, and let $t$ be the number of primes dividing $dv$. If the least prime dividing $v$ is greater than $2^{t-1}dK(S_t)$, then the non-cyclotomic part of $\Phi_m\Phi_{\ell m}+1$ is irreducible over $\mathbb Q$ for every $m>1$ of odd radical $dv$ and every prime $\ell\nmid m$.

**Theorem 2.** Let $m>1$ have odd radical $pqr$, where $p<q<r$ are odd primes and $C=K(38)$. The non-cyclotomic part of $\Phi_m\Phi_{\ell m}+1$ is irreducible over $\mathbb Q$ for every prime $\ell\nmid m$ whenever at least one of the following holds.

1. $p\ge 4C$ or $q\ge 3pC$.
2. All five inequalities hold:
   $$r\ne pq+1-p,\qquad r\ne pq+1-q,\qquad r\ne pq-p-q,$$
   $$r(q-p)\ne pq+1,\qquad r(q-p)\ne pq-1.$$

Consequently every possible exceptional triple has $p<4C$, $q<3pC$ and $r\le pq+1$, and satisfies at least one of the five corresponding equalities.

**Corollary 3.** For every fixed $k\ge 1$ and all distinct primes $s_1,\ldots,s_k$ greater than $105\cdot 2^{k+2}K(S_{k+3})$, the non-cyclotomic part of $\Phi_m\Phi_{\ell m}+1$ is irreducible for every $m$ of odd radical $105s_1\cdots s_k$ and every prime $\ell\nmid m$. For each of these radicals $a$, two nonempty subsets of divisors, one from each of the lists with Möbius sign $\mu(a/e)=1$ and $\mu(a/e)=-1$, have equal sums. For $k=1$ the cutoff can be taken to be $120K(584)$.

The reciprocal-factor test, the cyclotomic substitution identity and the binary-coefficient criterion are due to Filaseta, Martirosyan and Swan [Filaseta, Martirosyan and Swan, Theorem 1.1 and Lemmas 3.2 and 3.4](https://arxiv.org/pdf/2610.05568v1#page=3). Schinzel introduced the linear-system method for exponent differences, including the use of determinants, reversal of a factor and specialization in two variables [Schinzel, Lemmas 7 and 12](https://doi.org/10.4064/aa-16-2-123-160). Related lifting arguments appear in Filaseta, Ford and Konyagin [Filaseta, Ford and Konyagin, Theorem 2 and Section 4](https://doi.org/10.1215/ijm/1256060421) and Filaseta [Filaseta, Theorems 3.1 and 4.1](https://doi.org/10.4064/aa220723-16-5). The latter provides a qualitative route to adjoining one sufficiently large prime to a fixed seed once all the local irreducibility conditions are checked. The explicit cutoff below also applies when the coefficient polynomials vary with the adjoined primes. Here an explicit determinant bound lifts the equalities among exponent differences for a cyclotomic multiple, even when its subset sums collide. After the lift, the coefficient polynomial at the slow variable's origin reduces to a fixed shifted cyclotomic polynomial with a power substitution. A norm argument preserves its irreducibility. The same construction with two choices of scale bounds all exceptional ternary supports.

## Power substitution and prime multiples

**Lemma 4.** Let $h$ be monic and irreducible in $\mathbb Z[x]$ with $|h(0)|$ a prime. Then $h(x^j)$ is irreducible over $\mathbb Q$ for every integer $j\ge 1$.

**Proof.** Take a root $\alpha$ of $h$, choose $\beta^j=\alpha$ and put $E=\mathbb Q(\alpha)\subset L=\mathbb Q(\beta)$. If $|h(0)|=a$, the absolute norm identity gives $|N_{L/\mathbb Q}(\beta)|^j=a^{[L:E]}$. The norm on the left before taking the power is an integer because $\beta$ is integral. Taking its $a$-adic valuation shows that $j$ divides $[L:E]$. The polynomial $X^j-\alpha$ gives $[L:E]\le j$, so $[L:E]=j$. The degree of $\beta$ over $\mathbb Q$ is the degree of $h(x^j)$. $\square$

Let $a>1$ be the odd radical of $m>1$, and put $u=\operatorname{rad}(m)$, the product of all distinct primes dividing $m$. If $m$ is odd, $\Phi_m(x)=\Phi_a(x^{m/u})$. If $m$ is even, $u=2a$ and $\Phi_m(x)=\Phi_a(-x^{m/u})$. These identities follow from the primitive-root definition, or [Filaseta, Martirosyan and Swan, Lemma 3.4](https://arxiv.org/pdf/2610.05568v1#page=3). The same lemma gives $\Phi_m(x)\Phi_{\ell m}(x)=\Phi_m(x^\ell)$ for $\ell\nmid m$. Every cyclotomic factor stays a product of cyclotomic factors after a sign change or a power substitution because a nonzero complex number is a root of unity exactly when any positive power of it is. This also shows that the non-cyclotomic factors cannot acquire cyclotomic roots. Since $\Phi_a+1$ is monic with constant term 2, its irreducible non-cyclotomic part, if it has one, has absolute constant term 2. Lemma 4 thus reduces the assertions about pairs to the non-cyclotomic part of $\Phi_a+1$.

## Lifting coefficient autocorrelations

For a Laurent polynomial $J$, write $J^*$ for the result of inverting all its variables. Call an irreducible Laurent factor reciprocal if it is an associate of its image under this operation.

**Lemma 5.** Let $G(X,Y)\in\mathbb Z[X,Y]$ have degree at most $D$ in $X$, where $D\ge1$. Let $N$ be a positive integer. Suppose $F(x)=G(x,x^N)$ is monic with constant term 2, and the sum of its squared coefficients is at most the positive integer $s$. If $N>K(s)D$ and, for every positive integer $b$, $G(X,X^NY^b)$ in $\mathbb Q[X^{\pm1},Y^{\pm1}]$ has at most one nonreciprocal irreducible factor counted with multiplicity, then the nonreciprocal part of $F$ is irreducible over $\mathbb Q$.

**Proof.** The factor carrying the prime constant term is nonreciprocal. If there are at least two nonreciprocal factors counted with multiplicity, choose a monic one $h$ with $h(0)=c\in\{1,-1\}$. Replacing $h$ by $cx^{\deg h}h(1/x)$ gives a different monic integer polynomial $W$ with constant term 2 and $WW^*=FF^*$. Their squared coefficient sums agree by comparing the coefficients at exponent zero. Thus $W$ has at most $s$ nonzero terms. It is an associate of neither $F$ nor $F^*$ over $\mathbb Q[x^{\pm1}]$. Indeed, the monic representatives with lowest exponent zero of these two classes are $F$ and $x^{\deg F}F^*/2$, with constant terms 2 and $1/2$, respectively.

Write the exponents of $F$ as $a_iN+b_i$, where each $b_i$ is between 0 and $D$. This representation is unique among monomials of $G$ since $N>D$. Write the exponents of $W$ as $e_1,\ldots,e_w$, where $w\le s$. In the terms contributing to $FF^*$ and $WW^*$, make a class of every collection of equal exponent differences. Treat the $e_i$ and $N$ as variables and impose a linear equation for each equality within a class. In each equation, the row of coefficients of the $e_i$ has Euclidean norm at most $\sqrt 8<3$, since it comes from the difference of two differences of positions. The right-hand side has absolute value at most $2D$. The actual exponents give a solution.

There is a rational solution to the homogeneous system with the $N$ coordinate equal to 1. To see this, suppose the column of $N$ is independent of the columns of the $e_i$. Choose a basis of the latter columns, append the column of $N$, and restrict to a set of rows making the resulting matrix square and invertible. It has size $j\le w+1$. The actual $N$ coordinate is recovered from this system since all omitted columns are combinations of the selected $e_i$ columns. The denominator in Cramer's rule has absolute value at least one. Expand its numerator along the replacement column for $N$. Hadamard's inequality bounds each cofactor by $3^{j-1}$. This gives $N\le 2Dj3^{j-1}\le DK(s)$, a contradiction. Thus the column of $N$ lies in the span of the other columns, as required.

Let $b>0$ clear the denominators of that homogeneous solution and let $u_i$ be the resulting integer coordinates corresponding to the $e_i$. Replace each term of $F$ with exponent $a_iN+b_i$ by the same coefficient times $X^{a_iN+b_i}Y^{ba_i}$. This gives $F_1=G(X,X^NY^b)$. Replace each term of $W$ at exponent $e_i$ by the same coefficient times $X^{e_i}Y^{u_i}$ to obtain $W_1$. All equal exponent differences retain equality of both coordinates, and their coefficient products are unchanged. Hence $F_1F_1^*=W_1W_1^*$.

The Laurent polynomial ring is a unique factorization domain. For each reciprocal irreducible, the last identity fixes its multiplicity in $W_1$. If there is one nonreciprocal irreducible in $F_1$, it occurs once and $W_1$ chooses between it and its distinct reciprocal associate class. Therefore $W_1$ is an associate of $F_1$ or $F_1^*$. Setting $Y=1$ sends a Laurent unit to a Laurent unit, so $W$ is an associate of $F$ or $F^*$. This is a contradiction. $\square$

**Lemma 6.** Let $\psi(T)$ be monic in $\mathbb Z[T]$ with $\psi(0)=1$. Suppose $\psi(T)+1$ is irreducible over $\mathbb Q$. If $H(X)\in\mathbb Z[X]$ and $H(0)=1$, then $\psi(X^NY^b)+H(X)$ is irreducible in $\mathbb Q[X^{\pm1},Y^{\pm1}]$ for all positive integers $N,b$.

**Proof.** Substitute $X=z^b$ and scale $Y$ by $z^{-N}$ in the polynomial over $\mathbb Q(X)$. A factorization of positive $Y$ degrees would remain one over $\mathbb Q((z))$. The image is the monic polynomial $\psi(Y^b)+H(z^b)$ over $\mathbb Q[[z]]$. Its reduction modulo $z$ is $\psi(Y^b)+1$, irreducible by Lemma 4. Gauss's lemma for the discrete valuation ring now excludes such a factorization. The original leading coefficient in $Y$ is a power of $X$, a unit in the Laurent coefficient ring, and its coefficient at $Y^0$ is nonzero. Gauss's lemma and localization at $Y$ give the assertion. $\square$

## Adjoining primes to a fixed index

For an odd squarefree $a>1$, write
$$A(x)=\prod_{e\mid a,\ \mu(a/e)=1}(1+x^e),\qquad B(x)=\prod_{e\mid a,\ \mu(a/e)=-1}(1+x^e),$$
where $\mu$ is the Möbius function. Then $A/B=\Phi_a(-x)$, so $A+B=B(\Phi_a(-x)+1)$. Here $A+B$ is monic with constant term 2. Every reciprocal irreducible factor of $\Phi_a(-x)+1$ is cyclotomic. In fact, since $\Phi_a(-x)$ is reciprocal of even degree $\varphi(a)$, the difference between $\Phi_a(-x)+1$ and its reversed polynomial is $1-x^{\varphi(a)}$, where $\varphi$ is Euler's totient. A reciprocal factor divides that difference. Since $B$ is a product of cyclotomic polynomials, the nonreciprocal part of $A+B$ is precisely the non-cyclotomic part of $\Phi_a(-x)+1$.

Put $a=dv$ as in Theorem 1. In $A$ and $B$, replace every factor $1+x^{ev}$ for $e\mid d$ by $1+Y^e$. This writes the resulting polynomial as $G(X,Y)=U(X)\alpha(Y)+V(X)\beta(Y)$, with $A+B=G(x,x^v)$. Each of $U,V,\alpha,\beta$ is a product of binomials, including the empty product. The ratio $\alpha/\beta$ equals $\psi(Y)=\Phi_d(-Y)$ for $d>1$ and $\psi(Y)=1+Y$ for $d=1$. The cyclotomic product formula now gives
$$\frac{V(x)}{U(x)}=\frac{\psi(x^v)}{\Phi_{dv}(-x)}=H(x)\in\mathbb Z[x],\qquad H(0)=1.$$
For $d>1$ the quotient is $\prod_{e\mid v,\ e<v}\Phi_{de}(-x)$, since $\Phi_d(x^v)=\prod_{e\mid v}\Phi_{de}(x)$ for $\gcd(d,v)=1$. This identity follows by classifying the roots by their order. For $d=1$, the quotient follows by factoring $1+x^v$ as $(1+x)\prod_{e\mid v,\ e>1}\Phi_e(-x)$. Thus
$$G(X,Y)=U(X)\beta(Y)\bigl(\psi(Y)+H(X)\bigr).$$
The hypothesis of Lemma 6 holds for $\psi$, including when $d=1$. Under $Y\mapsto X^vY^b$ the factors from $U\beta$ are binomials in monomials. Each irreducible factor of such a binomial in the Laurent ring is reciprocal. Indeed, divide the exponent vector by the greatest common divisor of its entries, extend the primitive vector to a unimodular basis, and use the resulting monomial variables. The binomial is then $1+T^j$ in one variable and all its factors are cyclotomic in $T$. Lemma 6 proves that the remaining factor is irreducible. This verifies the lifting hypothesis of Lemma 5 with $N=v$.

Let $q_0$ be the least prime dividing $v$. Each divisor exponent in $U$ or $V$ omits a prime of $v$, and is at most $dv/q_0$. Each product has at most $2^{t-1}$ factors. Therefore $1\le D=\deg_X G\le 2^{t-1}dv/q_0$. Each of $A$ and $B$ has $2^{t-1}$ binomial factors, so $A(1)+B(1)=2^{1+2^{t-1}}$ and the squared coefficient sum is at most $S_t$. The cutoff in Theorem 1 now implies $v>K(S_t)D$. Lemma 5, followed by the prime-multiple reduction, proves Theorem 1.

For Corollary 3, $\Phi_{105}+1$ is irreducible by the modular certificate in the Verification section. Appending the $s_i$ changes the sign $\mu(a/e)$ for divisors $e$ of 105 by a common factor $(-1)^k$. Thus the labelled representations $3+5+7$ and $15$, from opposite lists for 105, are still from opposite lists. The bound is Theorem 1 with $d=105$ and $t=k+3$. Infinitely many choices follow from infinitude of the primes.

For the sharper cutoff when $k=1$, take $A_0=(1+x^3)(1+x^5)(1+x^7)(1+x^{105})$ and $B_0=(1+x)(1+x^{15})(1+x^{21})(1+x^{35})$. Then $G(X,Y)=B_0(X)A_0(Y)+A_0(X)B_0(Y)$ and $D=120$. The squared coefficient sums of $A_0,B_0$ are 16 and 18, respectively, and their coefficient inner product is 2. Hence the squared coefficient sum of $G$ is $2\cdot16\cdot18+2\cdot 2^2=584$. When $v>120K(584)$ its monomials remain separated after setting $Y=x^v$. Applying Lemma 5 with $s=584$ gives the cutoff.

## Three odd prime factors

Here the same construction takes the form
$$A=(1+x^p)(1+x^q)(1+x^r)(1+x^{pqr}),\qquad B=(1+x)(1+x^{pq})(1+x^{pr})(1+x^{qr}).$$

We first identify collisions among the two labelled lists of nonempty subset sums. The subset sums in $A$ are all distinct. The term $pqr$ exceeds $p+q+r$. Among the three smaller odd exponents, equality after cancelling common terms would require two equal singles or would equate sums of opposite parity. Within $B$, cancellation and parity require one exponent to equal the other three, or two to equal the other two. In the first case only the largest exponent can stand alone. In the second, the largest and smallest must be on the same side. These give $r(q-p)=pq+1$ and $r(q-p)=pq-1$, respectively, so at most one occurs. All four exponents occur in each equality, which yields just one duplicated coefficient for that equality.

For a collision across $A,B$, we have $pqr>1+pq+pr+qr$, since $(p-1)(q-1)(r-1)>p+q+r$. We also have $pr>p+q+r$. Thus a nonempty cross collision is between a subset sum of $p,q,r$ and one of $1,pq,pq+1$. Since $pq>p+q$, the subset must include $r$. Parity, together with $r\ne pq$, leaves just $r+p=pq+1$, $r+q=pq+1$ or $r+p+q=pq$. They are mutually exclusive. In the absence of all five equalities, $A+B$ has constant term 2 and other coefficients in $\{0,1\}$. The binary-coefficient theorem [Filaseta, Martirosyan and Swan, Theorem 1.1](https://arxiv.org/pdf/2610.05568v1#page=3) gives an irreducible nonreciprocal part because the constant term is prime and every positive-degree nonzero coefficient is one. In all cases the constant term 2 and the at most two nonempty collisions give a sum of squares at most $32+2(1+2)=38$. The internal collision in $B$ is at $qr$ or $qr+1$, larger than either possible cross collision exponent. In particular these collisions do not create a coefficient 3.

With $d=1$ and $v=pqr$, the construction in the preceding section has $D\le\max(p+q+r,1+pq+pr+qr)<4qr$. If $p\ge4C$, Lemma 5 applies with $s=38$. With $d=p$ and $v=qr$, the two lower products are $(1+X^p)(1+X^q)(1+X^r)$ and $(1+X)(1+X^{pq})(1+X^{pr})$. Hence $D\le\max(p+q+r,1+pq+pr)<3pr$. To apply Lemma 6, observe that $\Phi_p(x)+1$ is irreducible. Indeed $(x-1)(\Phi_p(x)+1)=x^p+x-2$ has no root in the closed unit disk except 1 by the triangle inequality and its equality condition. At 1, $\Phi_p(1)+1=p+1$. Thus every monic nonconstant integer factor has absolute constant term strictly greater than 1. The absolute constant term 2 permits only one factor. For $q\ge3pC$ Lemma 5 again applies with $s=38$. Finally, each collision equality implies $r\le pq+1$. This proves Theorem 2.

## Verification

Written proof with independent AI review and an independently reproduced exact modular seed check. The full shifted-product conjecture, the conjecture about sums and the ternary cases left by the stated exception set remain outside these results. Human expert review and Lean kernel verification are pending.

For the certificate used in Corollary 3, set $f=\Phi_{105}+1$. Construct $\Phi_{105}$ by successively dividing $x^{105}-1$ by the monic cyclotomic polynomials for its proper divisors, using the same recursion to construct each divisor polynomial. The two reductions of $f$ in the table below are squarefree, as checked by the gcd with the derivative. The entries are the degrees of the irreducible factors.

| Prime | Degrees | Smaller side of a possible rational factorization |
| --- | --- | --- |
| 3 | $20,28$ | $20$ |
| 11 | $1,4,6,37$ | $1,4,5,6,7,10,11$ |

For each prime $P$, start with the whole reduction as the remaining polynomial. At step $j$ take the gcd of the remaining polynomial with $x^{P^j}-x$ using modular powering, record $j$ once per $j$ degrees in that gcd, and divide by the gcd. Stop when the degree remaining is less than $2j$ before the step, recording that degree if positive. This works since $x^{P^j}-x$ contains exactly the monic irreducibles whose degrees divide $j$, and all factors of smaller degree have already been removed. The two sets of possible smaller factor degrees are disjoint. Since $f$ is monic, a rational factorization would preserve both degrees modulo either prime. This proves irreducibility over $\mathbb Q$.

The distinct-degree check starts with the index 105 and uses primes 3 and 11. The independent check constructs the sign-reversed seed by triangular inversion of the signed divisor product and uses Berlekamp’s Frobenius fixed-space algorithm, including multiplication of the reduced factors. The degree profiles agree. The two programs also check the coefficient norm and the collision equations by exact product expansion. The first uses all 2,300 triples of distinct odd primes at most 101 and finds 41 with a collision. The independent computation checks 6,878 triples, including the prime neighbors of the collision equations. The maximum squared norm in both runs is 38. The uniform cutoffs and collision classification follow from the written proof.

Both programs use the Python 3.14.4 standard library. The recorded replays ran on a Linux x86-64 system with an Intel Core i5-10400. The replay archive includes the exact outputs in JSON and plain text with a SHA-256 manifest. The two checks took 0.17 and 0.47 seconds, respectively. Run these commands from the extracted archive.

```sh
sha256sum -c SHA256SUMS
sh replay.sh
```

## References

- [Filaseta, Martirosyan and Swan, Conjecture 1.5, p. 3](https://arxiv.org/pdf/2610.05568v1#page=3)
- [Schinzel, Reducibility of lacunary polynomials I, Lemmas 7 and 12](https://doi.org/10.4064/aa-16-2-123-160)
- [Filaseta, Ford and Konyagin, Theorem 2 and §4](https://doi.org/10.1215/ijm/1256060421)
- [Filaseta, Theorems 3.1 and 4.1](https://doi.org/10.4064/aa220723-16-5)

## Credits and license

The author thanks Filaseta, Martirosyan and Swan for posing the problem and developing the multiplier method. The proof uses Schinzel’s approach to lacunary factorization and benefits from the subsequent work of Filaseta, Ford and Konyagin and of Filaseta.

OpenAI Codex (GPT-6, serving variant unspecified) developed the proof, searched the literature, wrote the certificate and prepared the exposition. An independent OpenAI Codex session reviewed the argument and implemented the separate modular check. The author takes responsibility for the content as published.

Text and PDF are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Code is licensed under [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
