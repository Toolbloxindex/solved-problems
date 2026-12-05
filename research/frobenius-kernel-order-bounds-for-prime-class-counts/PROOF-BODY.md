## Construction and prime supply

In a Frobenius product $K\rtimes H$, let $d=|H|$. For $h\ne1$ in $H$, its $K$-conjugates fill $Kh$, since $C_K(h)=1$. No element of $Kh$ can therefore centralize a nonidentity member of $K$. If $h$ stabilized the $K$-class of a nonidentity $x\in K$, some element of $Kh$ would centralize $x$. Thus the action of $H$ on the nonidentity $K$-classes is free. Outside $K$, projection onto $H$ gives a bijection of conjugacy classes with the nonidentity classes of $H$, because the $K$-conjugates of each representative fill its coset. Consequently, as also given by [Rainbolt, Corollary 2.7](https://doi.org/10.1007/s10801-026-01608-6),
$$
 k(K\rtimes H)=k(H)+\frac{k(K)-1}{d}. \tag{1}
$$

Let $U$ consist of triples in $\mathbb F_7^3$ with product $(a,b,c)(a',b',c')=(a+a',b+b',c+c'+ab')$. This is the upper unitriangular matrix group of degree 3 over $\mathbb F_7$. Its center comprises the seven triples with $a=b=0$. For $(a,b)\ne(0,0)$, conjugation runs through all seven shifts of the third coordinate, because $(s,u)\mapsto sb-au$ is surjective. Thus $k(U)=7+(343-7)/7=55$. The map $(a,b,c)\mapsto(2a,2b,4c)$ is an automorphism of order 3, and both it and its square fix only the identity. This is the cyclic scalar action in Mayr's Proposition 2.1. [Mayr, §2 and Proposition 2.1](http://www.algebra.uni-linz.ac.at/~stein/papers/nonabex5.pdf#page=1)

If $a_0=Q(x,y)\equiv7\pmod{54}$, then $a_0>0$ is coprime to 6. Every prime $r\equiv2\pmod3$ has even valuation in $a_0$. Indeed, $Q$ is the norm of $x+y\omega$, where $\omega^2+\omega+1=0$. Over $\mathbb F_r$ the quadratic extension has zero norm only at zero, so if $r\mid a_0$ one may divide $x,y$ by $r$ and remove a factor $r^2$. Each exact prime power $r^e\parallel a_0$ is thus $1\bmod3$. Take the product $A$ of the additive groups of the fields $\mathbb F_{r^e}$ for all these prime powers, and let one generator of $C_3$ multiply each field by a scalar of order 3. This action and that on $U$ give a fixed-point-free action on $U\times A$. Hence $G=(U\times A)\rtimes C_3$ is odd-order Frobenius with nonabelian kernel. By (1),
$$
 k(G)=\frac{55a_0+8}{3},\qquad |G|=1029a_0. \tag{2}
$$
Taking $a_0=7+54j$ gives $t=131+990j\equiv5\pmod{18}$. Ferudun's Lemmas 2.3 and 2.6 give the norm-module construction and the more general prime-order class formula for this split-product method. [Ferudun, Lemmas 2.3 and 2.6, pp. 4–5](https://eulersolve.org/papers/kou-20-52/paper.pdf?v=9eb72ad6f25c#page=5)

For the supply of distinct primes, take $x=3+54u$, $y=1+54v$ in (2). The resulting integer polynomial is
$$
 P(u,v)=131+990(5u-v)+53460 Q(u,v).
$$
It is primitive since $\gcd(131,990)=1$. Its leading discriminant is $-3\cdot53460^2<0$, which also rules out a factorization over $\mathbb Q$ into affine linear factors. The Hessian is invertible, so the two partial derivatives are independent. The leading discriminant is nonsquare and Iwaniec's invariant is the discriminant times the critical value $8/3$, hence nonzero. All values are odd and the polynomial is unbounded above. Iwaniec's Theorem 1(ii) gives $\gg X/(\log X)^{3/2}$ distinct primes through $X$. The upper bound on the full family follows from the sieve below. [Iwaniec, Theorem 1(ii), printed p. 435](https://matwbn.icm.edu.pl/ksiazki/aa/aa24/aa2451.pdf#page=1)

## Counting possible complement class counts

**Lemma 3.** For every real $\eta>0$, there are $O_\eta(D^{1+\eta})$ possible pairs $(d,b)$ with $d\le D$ among odd-order Frobenius complements of order $d$ and class count $b$.

The odd-order complement $H$ has cyclic Sylow subgroups by Burnside's theorem on Frobenius complements. The Hölder–Burnside–Zassenhaus classification gives $H=C_m\rtimes C_n$ with $mn=d$, $(m,n)=1$ and a generator of $C_n$ acting by the unit $s\bmod m$, where $s^n\equiv1\pmod m$. This includes the cyclic case $m=1$. [Robinson, Theorems 10.5.6(ii) and 10.1.10](https://doi.org/10.1007/978-1-4419-8594-1)

For $p^e\parallel m$, let $o_p$ be the order of $s\bmod p$. The order of $s\bmod p^e$ is also $o_p$, since reduction has a $p$-group kernel and the order divides $n$, prime to $p$. In particular $o_p\mid \gcd(n,p-1)$. In the coset of the $j$-th power of the generator of $C_n$, conjugation by $C_m$ gives the quotient $C_m/(1-s^j)C_m$, on which $C_n$ acts. A factor $C_{p^e}$ survives in the quotient exactly when $o_p\mid j$, since otherwise $1-s^j$ is a unit modulo $p^e$. On a surviving factor, the $i$-th power of the generator fixes all elements if $o_p\mid i$ and only the identity otherwise. Burnside's orbit lemma gives
$$
 k(H)=\frac1n\sum_{i,j=0}^{n-1}
       \prod_{\substack{p^e\parallel m\\o_p\mid i,\ o_p\mid j}}p^e. \tag{3}
$$
For squarefree orders, [Torstensson, Theorem 7 and §4](https://arxiv.org/pdf/2308.08848v1#page=6) gives the corresponding formula and enumerates possible counts. [Weigl, Lemma I.2.9 and Proposition I.2.11](https://epub.uni-bayreuth.de/id/eprint/3082/) gives a related split-metacyclic conjugacy formula. For each factorization $mn=d$, it follows that there are at most $\prod_{p\mid m}\tau(p-1)$ possible class counts. By the elementary divisor bound, $\tau(p-1)\le p^{\eta/2}$ for sufficiently large $p$ and each fixed $\eta>0$. The finitely many smaller primes contribute a bounded factor. Thus there are $O_\eta(m^{\eta/2})$ possible class counts for the factorization. The number of factorizations is at most $\tau(d)=O_\eta(d^{\eta/2})$. There are $O_\eta(d^\eta)$ possibilities for $b$ at each $d$. Summing proves the lemma.

## Local constraints and the sieve

Suppose $G'=N\rtimes H$ has odd order, abelian nontrivial kernel $N$, and a complement of order $d>1$ with $b=k(H)$. By (1), $|N|=1+d(t-b)$. Each characteristic Sylow $r$-subgroup of $N$ has its nonidentity elements in free $H$-orbits, so $r^e\equiv1\pmod d$ whenever $r^e\parallel |N|$. If $d=3$, then $b=3$ and $|N|=55a_0$. Both 5 and 11 are $2\bmod3$ and have odd valuation in $55a_0$, a contradiction. Ferudun’s §3 records this obstruction for $55a_0=385$, corresponding to $t=131$.

For $\mathcal T$, fix $5\le d\le D_\varepsilon(X)$ and $1\le b\le d$. Let
$$
 E=330d(db-1)\bigl(d(3b-8)-3\bigr)\ne0.
$$
For each prime $r\nmid E$ up to $z$, a prime target $t>z$ avoids $t\equiv0\bmod r$. If $r\equiv2\bmod3$, it also avoids $r\parallel3t-8$ because $r\nmid55$. If $r\not\equiv1\bmod d$, it avoids $r\parallel1+d(t-b)$ by the kernel condition. These three sets lie over distinct residues $0,8/3,b-1/d\bmod r$. The factors of $E$ exclude all collisions and noninvertible coefficients, and exclude 5 and 11. The fraction of forbidden classes modulo $r^2$ is therefore
$$
 g(r)=\frac1r+\left(\frac1r-\frac1{r^2}\right)
   \bigl(\mathbf 1_{r\equiv2\ (3)}+\mathbf 1_{r\not\equiv1\ (d)}\bigr).
 \tag{4}
$$
For the upper bound on $\mathcal T$ alone, use the first two conditions with only primes dividing 330 excluded. For the overlap among all primes, use the first and third conditions, allow $d=3$, and exclude primes dividing $E_0=330d(db-1)$. The two applicable residues are $0,b-1/d\bmod r$, distinct for $r\nmid E_0$.

In each case, let $Y=X^{1/10}$, $z=X^c$ for a sufficiently small fixed $c>0$, and $M$ be the product of the sieve primes up to $z$. The number of survivors through $X$ is
$$
 \ll X\prod_{r\mid M}(1-g(r))+X^{3/5}. \tag{5}
$$
For completeness, extend $g$ multiplicatively on the divisors of $M$, and likewise extend $h(r)=g(r)/(1-g(r))$. The event that an integer occupies forbidden residues at all primes dividing $u\mid M$ has count $Xg(u)+O(u^2)$ by the Chinese remainder theorem. The square of the weighted sum of these indicators, with weights $w_u=0$ for $u>Y$ and $w_1=1$, bounds the survivor indicator. The main quadratic form is
$$
 \sum_{u,v}w_uw_vg([u,v])
  =\sum_{k\mid M}\frac{v_k^2}{h(k)},\qquad
 v_k=\sum_{k\mid u}w_ug(u).
$$
Use $1/g((u,v))=\sum_{k\mid(u,v)}1/h(k)$ for the identity. Put $G_Y=\sum_{u\mid M,u\le Y}h(u)$ and take $v_k=\mu(k)h(k)/G_Y$ for $k\le Y$, zero otherwise. Möbius inversion gives the required support and $w_1=1$, and the main form equals $1/G_Y$. The same inversion gives
$$
 |w_u|=\frac{h(u)}{g(u)G_Y}
  \sum_{\substack{n\mid M,\ n\le Y/u\\(n,u)=1}}h(n)\le1 .
$$
For the inequality, expand $h(u)/g(u)=\sum_{a\mid u}h(a)$, so the numerator sums over distinct products $an\le Y$. The total remainder is $O(Y^6)$ from at most $Y^2$ pairs, each with $[u,v]^2\le Y^4$. Normalizing $h$ on the divisors of $M$ gives probability $g(r)$ of including $r$. The expectation of $\log u$ is $\sum_{r\mid M}g(r)\log r\ll\log z$ by $g(r)\le3/r$ and Chebyshev's bound. Choose $c$ so this is at most $(\log Y)/2$. Markov's inequality yields $G_Y\ge\frac12\prod_{r\mid M}(1-g(r))^{-1}$. This proves (5). [Selberg weight identity, Kedlaya §13.2](https://kskedlaya.org/ant/chap-selberg.html#sec-selberg-sieve)

Set $L=\log X$, $J=\log L$, and $I=\log J$. For the entire family, the first two terms of (4), with fixed primes excluded, sum to $\frac32\log\log z+O(1)$ by Mertens' estimates for moduli 1 and 3. This gives the upper bound $O(X/L^{3/2})$ by (5), counting $t\le z$ trivially. [Williams, §3, Theorem 1](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf#page=4)

For the two overlaps, write $a=1$ for $\mathcal T$ and $a=0$ for all prime targets. Both $\log|E|$ and $\log E_0$ are $O(J)$ on their respective domains since $d\le L$ and $b\le d$. The excluded primes up to $J$ have reciprocal sum at most $\log\log J+O(1)$. Those above $J$ have reciprocal sum $O(1)$ because their number is $O(J/\log J)$. Thus excluding them costs a factor $O(I^3)$ in the upper bound from $1-g(r)\le \exp(-g(r))$. For $d\ge5$,
$$
 \sum_{\substack{r\le z\\ r\equiv1\ (d)}}\frac1r
  \le \frac{2}{\varphi(d)}\log\log z+O(1). \tag{6}
$$
Up to $d^2$, sum over $r=1+jd$ for a uniform $O(1)$. Above $d^2$, Brun–Titchmarsh gives $\pi(u;d,1)\le 2u/(\varphi(d)\log(u/d))$. This form follows by starting the interval at 1 and using monotonicity of $v/\log(v/d)$ for $v>ed$. Partial summation gives the integral bounded by $\frac{2}{\varphi(d)}(\log\log(z/d)-\log\log d)$ and a uniformly bounded upper endpoint. Here $d^2<z$ for large $X$. [Montgomery–Vaughan, Theorem 2, Eq. (1.10)](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=3)

For odd $d\ge5$, $\varphi(d)\ge4$. For $d=3$, the Mertens estimate for modulus 3 gives $\frac12\log\log z+O(1)$ for the sum in (6). For $d>J^2$ one also has $\varphi(d)\ge\sqrt d>J$, by $p^{e-1}(p-1)\ge p^{e/2}$ on every odd prime power. Combining (4) and (6), and using the convergent $r^{-2}$ sum, gives
$$
 \prod_{r\mid M}(1-g(r))
 \ll \begin{cases}
 I^3L^{-3/2-a/2}& d\le J^2,\\
 I^3L^{-2-a/2}& d>J^2 .
 \end{cases} \tag{7}
$$
In the second line the right side of (6) is $O(1)$ because $\log\log z=J+O(1)$.

There are $O(J^4)$ pairs for $d\le J^2$ by $1\le b\le d$. For the remaining pairs, Lemma 3 with $\eta=\varepsilon/2$ bounds their number by $O_\varepsilon(D_\varepsilon(X)^{1+\varepsilon/2})=O_\varepsilon(L^{1-\varepsilon/2})$. Summing (5) and (7), with the primes $t\le z$ counted once, the overlap is at most
$$
 O_\varepsilon\!\left(z+L^2 X^{3/5}
        +XJ^4I^3 L^{-3/2-a/2}
        +XI^3 L^{-1-a/2-\varepsilon/2}\right)
  = o(X/L^{1+a/2}).
$$
This proves the exclusions in Theorems 1 and 2 by setting $a=1$ and $a=0$ respectively. Since $D_\varepsilon$ is eventually nondecreasing, the same exceptional bounds apply to $D_\varepsilon(t)$ on targets $t\le X$. Theorem 1 gives the denominator for $\mathcal T$, and the prime number theorem gives the denominator among all primes. Any remaining abelian-kernel witness has $d>D_\varepsilon(t)$. If $d\le t/2$, its order is $d[1+d(t-b)]\ge d^2t/2$ by $b\le d$. If $d>t/2$, a nonidentity kernel element lies in a complement orbit of length $d$, so the group order is at least $d(d+1)>t^2/4$. This proves Corollary 3.

## Finite checks

The replay checks conjugacy in concrete groups, 148 coprime metacyclic presentations, 3,769 prime-square cases, and the explicit prime target $108{,}479{,}381$. Independent code verifies three commuting-pair counts, 1,496 metacyclic presentations, 24 exact rational sieve systems and all 162 polynomial residue choices. The two Python scripts and their exact output logs are in the supporting archive. The asymptotic estimates follow from the written proof.
