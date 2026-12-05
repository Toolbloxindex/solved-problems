### Context and prior bounds

Desmond MacHale asks whether every odd integer $t>3$ is the number of conjugacy classes of a finite nonabelian group of odd order. The question is Problem 20.51 in the 20th issue (2022) of the *Kourovka Notebook*, and still has no solution annotation in the 21st edition, arXiv v51. Buckley and MacHale printed the question in 2013 (p. 18) and attributed an earlier posing to MacHale in the 17th edition. Their Problem 7 proposes the prime-pair Frobenius construction. They report a finite calculation credited to Ch. van den Bosch. The all-odd prime-pair assertion as printed fails at 21, whereas the prime-target portion was independently reproduced in the project's earlier paper.

For the norm-prime targets considered here, Alper Ferudun's 27 October 2026 manuscript already supplies nonabelian non-Frobenius odd-order witnesses of order $9(t-8)$ (Lemma 2.5, with its exponent parameter 2 and its norm parameter equal to $Q$). The order-3 fixed subgroup of its ramified module is central and its action on that module is nontrivial. The construction of order $57(t-8)$ below is also a specialization of Ferudun's Theorem 1.4. Iwaniec's prime-value theorem counts the norm-prime targets. We bound the frequency of bounded-complement Frobenius witnesses at a growing cutoff throughout this family and derive a superlinear lower bound on their order. The earlier project preprint established finite coverage and a fixed-cap obstruction, and is cited as provenance for this separate result. [Notebook, Problem 20.51](https://arxiv.org/abs/1401.0300v51) · [Buckley–MacHale, p. 18](https://doi.org/10.33232/BIMS.0071.13.19) · [Ferudun, Lemma 2.5](https://eulersolve.org/papers/kou-20-52/) · [Project Stage 1](https://doi.org/10.5281/zenodo.24876329)

### Group construction and the supply of prime targets

Let $a=Q(x,y)\equiv1\pmod6$. The form is the norm of $x+y\omega$ for $\omega^2+\omega+1=0$. For any prime $r\equiv2\pmod3$, the norm on $\mathbb F_{r^2}=\mathbb F_r[\omega]$ vanishes only at zero. Thus $r\mid a$ implies $r\mid x,y$, and repeated division proves that the exponent of $r$ in $a$ is even. Each exact prime power $r^e\parallel a$ is therefore $1\pmod3$, as $a$ is coprime to 3. Use the product $A$ of the additive groups of the fields $\mathbb F_{r^e}$ for these prime powers. Multiplication by a scalar of order 3 on each field defines a fixed-point-free $C_3$ action on $A$.

Let $h$ generate $C_9$. It acts on $A$ through $C_3$ and on $B=C_{19}$ by multiplication by $4\pmod{19}$, of order 9. Take $G=(A\times B)\rtimes\langle h\rangle$. The classes in the coset $Mh^j$, with $M=A\times B$ written additively, correspond to the $h$-orbits on $M/(1-h^j)M$. Indeed, conjugation by $M$ gives the quotient and conjugation by $h$ gives the orbits. The quotient $G/M$ is abelian, so the cosets are counted separately.

At $j=0$ the class count is $1+(a-1)/3+18a/9$. The points with nonzero $B$ component have orbits of length 9. At $j=3,6$ the quotient is $A$, giving $1+(a-1)/3$ for each. The six remaining cosets each contribute one, giving
$$
k(G)=8+3a,\qquad |G|=171a=57(k(G)-8).
$$
The action on $B$ makes $G$ nonabelian. This orbit formula is a special case of Ferudun's formula for two-module split extensions. [Ferudun, Theorem 1.4 and Lemma 2.3](https://eulersolve.org/papers/kou-20-52/paper.pdf?v=9eb72ad6f25c)

For $a>1$, this group is non-Frobenius. In a Frobenius group with kernel $K$, an element outside $K$ cannot centralize a nonidentity element of $K$. To see this, conjugates by $K$ of each nonidentity complement element fill its coset, since its centralizer in $K$ is trivial. If $G$ had such a kernel and $B\not\subseteq K$, normality and $|B|=19$ would give $[B,K]\subseteq B\cap K=1$, contradicting that fact. Thus $B\subseteq K$. It follows that $A\subseteq K$ since $A$ centralizes $B$, then $h^3\in K$ since $h^3$ centralizes $A\ne1$, and finally $h\in K$ since $h$ centralizes $h^3\ne1$. This would give $K=G$.

Iwaniec's Theorem 1(ii) counts distinct primes represented by a primitive, irreducible integer quadratic polynomial with independent partial derivatives and arbitrarily large odd values. It requires a nonsquare leading discriminant $\Delta$ and a nonzero invariant $J$. Writing the polynomial as $\alpha u^2+\beta uv+\gamma v^2+\epsilon u+\phi v+\eta$, the invariant is $J=\alpha\phi^2-\beta\epsilon\phi+\gamma\epsilon^2+\Delta\eta$, or $\Delta$ times the value at the rational critical point by completing the square. For an upper bound on $\#(\mathcal P\cap[1,X])$, apply the theorem to $8+3Q(u,v)$. Its leading discriminant is $-27$, its coefficient gcd is 1, its critical value is 8, and it takes arbitrarily large odd values on $v=0$, $u$ odd. For the lower bound apply it to $8+3Q(1+6u,6v)$. Its leading coefficients have gcd 108 and its constant is 11, so it is primitive. Its discriminant is $-27\cdot6^4$, the critical value is again 8, and all values are odd with $Q(1+6u,6v)\equiv1\pmod6$. Both leading forms have negative discriminant, which implies irreducibility over $\mathbb Q$ and a nonsingular Hessian, and hence independent partial derivatives. The theorem gives order $X/(\log X)^{3/2}$ for both polynomials. Removing the value 11 costs at most one. [Iwaniec, Theorem 1(ii), printed p. 435](https://matwbn.icm.edu.pl/ksiazki/aa/aa24/aa2451.pdf#page=1)

### Congruence conditions for an overlapping Frobenius witness

Suppose $G'=N\rtimes H$ is an odd-order Frobenius witness with abelian kernel $N$. Put $d=|H|$ and $b=k(H)$, so $d\ge3$ is odd and $1\le b\le d$. The classes in $N\setminus\{1\}$ are free $H$-orbits. Outside $N$, each coset of a nonidentity complement element is filled by its $N$-conjugates, so those classes correspond to the nonidentity classes of $H$. Thus
$$
|N|=1+d(t-b).
$$
If $r^e\parallel |N|$, the Sylow $r$-subgroup of $N$ is characteristic and the free action of $H$ on its nonidentity elements gives $d\mid r^e-1$. In particular, if $r\not\equiv1\pmod d$, it is impossible to have $r\parallel1+d(t-b)$.

Fix $d,b$ and write $E=6d(db-1)(d(b-8)-1)\ne0$. At a prime $r\nmid E$, work modulo $r^2$. An overlapping value $t>z$ with $r\le z$ must avoid the following classes.

1. All $r$ classes with $t\equiv0\pmod r$, because $t$ is prime.
2. When $r\equiv2\pmod3$, the $r-1$ classes with $r\parallel t-8$, because $r$ has even valuation in $Q(x,y)$.
3. When $r\not\equiv1\pmod d$, the $r-1$ classes with $r\parallel 1+d(t-b)$, by the kernel condition.

The reductions of the three sets modulo $r$ are the distinct residues $0,8,b-d^{-1}$. The factors of $E$ exclude all possible collisions and the primes dividing $6d$. In the third case $d$ is invertible modulo $r^2$, so exactly one of the $r$ lifts of $b-d^{-1}\pmod r$ is allowed by this condition. Hence, if $\Omega_r$ is the forbidden set,
$$
g(r)=\frac{\#\Omega_r}{r^2}=\frac1r+
\left(\frac1r-\frac1{r^2}\right)
\left(\mathbf 1_{r\equiv2\ (3)}+\mathbf 1_{r\not\equiv1\ (d)}\right).
\tag{1}
$$

### A uniform sieve estimate

Take $Y=X^{1/10}$ and $z=X^c$ for a sufficiently small fixed $c>0$. Let $P$ be the product of the primes $r\le z$ with $r\nmid E$. We first show that the number of integers in $[1,X]$ avoiding every $\Omega_r$, $r\mid P$, is
$$
\ll X\prod_{r\mid P}(1-g(r))+X^{3/5}.
\tag{2}
$$
Extend $g$ multiplicatively on the divisors of $P$ and let $h(r)=g(r)/(1-g(r))$ be extended in the same way. The condition of lying in $\Omega_r$ at each $r\mid m$, for $m\mid P$, selects $m^2g(m)$ classes modulo $m^2$ by the CRT. Its count in $[1,X]$ is $Xg(m)+O(m^2)$.

Here are the Selberg weights for this setting. Write $G_Y=\sum_{m\mid P,\ m\le Y}h(m)$. For weights $w_m$ supported on $m\mid P$, $m\le Y$, with $w_1=1$, sum the square of the weighted sum of local-condition indicators. The square is 1 at each survivor. The main quadratic form, after the CRT count is inserted, is
$$
\sum_{m,n}w_mw_ng([m,n])
=\sum_k \frac{u_k^2}{h(k)},\qquad
u_k=\sum_{k\mid m}w_mg(m).
$$
Here $[m,n]$ denotes the least common multiple. The identity follows from $1/g((m,n))=\sum_{k\mid(m,n)}1/h(k)$, and $w_1=1$ is equivalent by inversion to $\sum_k\mu(k)u_k=1$. Taking $u_k=\mu(k)h(k)/G_Y$ for $k\mid P$, $k\le Y$, and zero elsewhere gives main term $X/G_Y$. Inverting gives
$$
|w_m|=\frac{h(m)}{g(m)G_Y}
  \sum_{\substack{n\mid P,\ n\le Y/m\\(n,m)=1}} h(n)\le1.
$$
For the last inequality, multiply the sum by $h(m)/g(m)=\sum_{a\mid m}h(a)$. All the resulting distinct products index terms of $G_Y$. The total error is $O(Y^6)$, since there are at most $Y^2$ pairs and $[m,n]^2\le Y^4$.

Finally normalize the weights $h(m)$ on all $m\mid P$ to a probability distribution. Prime factors are included independently with probabilities $g(r)$. The expectation of $\log m$ is $\sum_{r\mid P}g(r)\log r\le 3\sum_{r\le z}(\log r)/r\ll\log z$, by Chebyshev's bound and partial summation. Choose $c$ so that this is at most $(\log Y)/2$ for large $X$. Markov's inequality gives $G_Y\ge \frac12\prod_{r\mid P}(1-g(r))^{-1}$, proving (2). The explicit CRT count justifies this square-modulus use of the Selberg weights. [Kedlaya, §13.2](https://kskedlaya.org/ant/chap-selberg.html)

Let $L=\log X$, $H_0=\log L$ and $J_0=\log H_0$. Work with $3\le d\le D(X)$ odd and $1\le b\le d$. Mertens' estimates for the unrestricted primes and for $2\bmod3$ give the first two contributions $(1+\frac12)\log\log z+O(1)$ to the sum of (1). The third contribution before excluding $r\mid E$ is
$$
\log\log z-\sum_{\substack{r\le z\\r\equiv1\ (d)}}\frac1r+O(1).
$$
The $r^{-2}$ terms cost $O(1)$. Also $\log|E|\ll\log\log X=H_0$ uniformly. The sum of $1/r$ over primes $r\mid E$, $r\le H_0$, is at most $\log\log H_0+O(1)$. There are at most $\log|E|/\log H_0$ prime divisors above $H_0$, so their reciprocal sum is $O(1)$. Thus excluding $r\mid E$ costs a factor at most $O(J_0^3)$ in an upper bound for the product in (2). The Mertens estimates used here are for fixed moduli 1 and 3. [Williams, §3, Theorem 1](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf#page=4)

For $d=3$, Mertens' theorem gives $\sum_{r\le z,\ r\equiv1\ (3)}1/r=\tfrac12\log\log z+O(1)$. For $5\le d\le D(X)$, the sum up to $d^2$ is at most $\sum_{j=1}^d 1/(jd)=O(1)$. The Brun–Titchmarsh bound in Montgomery–Vaughan, Theorem 2, yields
$$
\sum_{\substack{d^2<r\le z\\r\equiv1\ (d)}}\frac1r
\le \frac{2}{\varphi(d)}\log\log z+O(1).
\tag{3}
$$
Indeed, $z>d^2$ for all these moduli for large $X$. Apply the interval theorem with starting point 1 and length $u-1$ for $u\ge d^2$. There are no primes at or below 1, and $v/\log(v/d)$ is increasing for $v>ed$, so $\pi(u;d,1)\le 2u/(\varphi(d)\log(u/d))$. Partial summation then bounds the integral by $2/\varphi(d)$ times $\log\log(z/d)-\log\log d$. The upper endpoint contribution is uniformly bounded. All constants in (3) are absolute. [Montgomery–Vaughan, p. 121, Eq. (1.10)](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=3)

For every $d\ge5$ in the range, $\varphi(d)\ge4$, so the coefficient in (3) is at most $1/2$. If $d>H_0^2$, then $\varphi(d)\ge\sqrt d> H_0$, because $p^{e-1}(p-1)\ge p^{e/2}$ for each odd prime power $p^e$. For these $d$ the right-hand side of (3) is $O(1)$. By (1) and $1-g(r)\le e^{-g(r)}$, the product satisfies
$$
\prod_{r\mid P}(1-g(r))\ll
\begin{cases}
J_0^3/L^2 & d\le H_0^2,\\
J_0^3/L^{5/2} & d>H_0^2 .
\end{cases}
\tag{4}
$$
In the two cases the sum of (1) before excluding $r\mid E$ is at least $2\log\log z-O(1)$ and $\tfrac52\log\log z-O(1)$ respectively. The harmonic cost for the excluded primes is at most $3\log\log H_0+O(1)$.

The primes $t\le z$ contribute at most $z$ to the final count. Sum (2) and (4) over the possible pairs $(d,b)$ for the remaining primes. There are $O(H_0^4)$ pairs with $d\le H_0^2$ and $O(D(X)^2)$ pairs overall. The overlap count is
$$
\ll z+D(X)^2X^{3/5}
 +\frac{XH_0^4J_0^3}{L^2}
 +\frac{XJ_0^3}{L^{3/2}H_0^2}
 =o\!\left(\frac{X}{L^{3/2}}\right),
$$
where the last term uses $D(X)^2\le L/H_0^2$. This proves Theorem 1.

For Corollary 2, $D(t)$ is eventually nondecreasing. Thus among the norm primes through $X$, the exceptions to excluding complements of order at most $D(t)$ are bounded by the overlap estimate with $D(X)$, apart from finitely many small $t$. If any Frobenius witness remains, its complement has $d>D(t)$. For $d\le t/2$ its order is $d[1+d(t-b)]\ge d^2t/2$ since $b\le d$. For $d>t/2$ a nontrivial kernel has order at least $d+1$, since a nonidentity orbit in the kernel has length $d$. Its order is then greater than $t^2/4$. Both bounds imply the claimed order estimate.

### Finite checks

The proof is deductive. The Python 3.14.4 standard-library scripts reproduce 7,628 local residue cases and five exact weight truncations, and enumerate sample groups and a cap-9 instance. The independent script counts conjugacy classes as connected components under generator conjugation on six explicit groups, factors 35,081 candidate kernels across seven complement orders at 322 norm primes up to 30,000, and checks 36 rational Selberg systems and interval counts with exact arithmetic. The archived replay commands verify checksums and compare the output to the archived text logs. These are finite checks of formulas and examples. The asymptotic bounds follow from the written proof.
