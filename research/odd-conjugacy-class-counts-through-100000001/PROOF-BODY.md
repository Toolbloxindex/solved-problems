## From prime witnesses to groups

Write $k(G)$ for the number of conjugacy classes of $G$. For primes $p,q$ found by the computation, $q=1+p(t-p)$ and $p$ divides $q-1$. An element of order $p$ in $\mathbb F_q^\times$ gives a nontrivial scalar action of $C_p$ on the additive group of $\mathbb F_q$. Its nonidentity elements fix only zero. The resulting semidirect product $C_q\rtimes C_p$ is finite, nonabelian and of odd order.

In the kernel, zero is one class and the nonzero classes are orbits of size $p$. In a coset represented by nonidentity $h\in C_p$, conjugation by the kernel fills the coset because $1-h$ is invertible. The quotient is abelian, so different cosets remain distinct. Thus
$$
k(C_q\rtimes C_p)=1+\frac{q-1}{p}+(p-1)=t.
$$

For an odd composite $t$ with a prime divisor $s\ge5$, take a realizing group for $s$ and multiply it by $C_{t/s}$. Conjugacy classes multiply in a direct product. Every remaining odd composite in the interval is a power of 3 divisible by 9. The example $C_{19}\rtimes C_3$ has nine classes and its product with $C_{t/9}$ realizes $t$.

## Exhaustive arithmetic check

A segmented sieve certifies the prime targets and the affine values $1+p(t-p)$ for each eligible complement. A second implementation uses the deterministic six-base strong probable-prime criterion in its proved range. The independent third checker factors $q-1$, certifies multiplicative orders, and uses trial division when the order tests are inconclusive. The three checks matched the least-$p$ witness stream at all 5,761,453 prime targets. The greatest least complement is 1,049, attained at $t=25{,}183{,}979$.

Buckley and MacHale's 2013 paper credits Ch. van den Bosch with computations below 10,000,001. Their printed prime-pair claim over all odd inputs fails at 21. The comparison here uses only the 664,577 prime targets in their reported range, all independently reproduced. The PDF gives the obstruction, full sieve details, the cyclic-kernel witness at the limiting prime, and the proof that every fixed complement cap misses infinitely many prime targets in the abelian-kernel Frobenius family.
