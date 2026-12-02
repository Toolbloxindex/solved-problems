# Proof

Fix an integer $k\ge2$ and put $`f_k(X)=(X^2+1)^k`$. For a rational number $x$, the factor $x^2+1$ is positive, so $`f_k`$ has no rational roots.

Given a bound $B$, choose an integer $`N>B+9`$ and a prime divisor $p$ of $(N!)^2+1$. If $p\le N$, it divides both $N!$ and $(N!)^2+1$, hence divides 1. Thus $`p>N`$. Reducing $N!$ modulo $p$ gives an integer $`0\le s<p`$ such that $p\mid s^2+1$. It follows that $q=p^k$ divides $`f_k(s)`$.

Let $r$ be the smallest absolute value of an integer $z$ for which $`q\mid f_k(z)`$. Such a value exists because $s$ is a witness. The values at $0,1,-1$ are $1,2^k,2^k$, respectively. Since $`p>2`$, none is a multiple of $p^k$. Therefore $`1<r\le s<p`$, and

$$
\frac{\log q}{\log r}\;=\;k\frac{\log p}{\log r}\;\ge\;k.
$$

The modulus exceeds $B$, giving infinitely many distinct moduli for this fixed polynomial.

For any proposed finite upper bound $C$, take an integer $`k>\max(1,C)`$ and fix $`f_k`$ before choosing any modulus. Infinitely many of its moduli have ratio strictly greater than $C$. Taking $k=3$ already refutes the proposed bound of 2. The argument uses repeated factors, as permitted in the original question. [Source](https://mathoverflow.net/questions/202423/small-polynomial-roots-modulo-prime-powers)
