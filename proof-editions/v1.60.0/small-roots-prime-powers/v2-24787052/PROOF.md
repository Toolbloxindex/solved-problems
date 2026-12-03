# A fixed polynomial that refutes the proposed prime-power root bound of two

## Source and exact scope

Joro asked how small the least root of a fixed integer polynomial with no rational root can be modulo infinitely many prime powers, and proposed two as an upper bound on the logarithmic exponent. The checked counterexample considers prime powers with exponent greater than one and the least absolute value over all integer lifts of roots. It uses only least values strictly greater than one, so the real logarithmic denominator is positive. [MathOverflow 202423 (2015)](https://mathoverflow.net/questions/202423).

**Counterexample.** There is an integer polynomial $f$ with no rational root and a real $C>2$ such that infinitely many distinct moduli $q=p^e$, with $p$ prime and $e>1$, admit a least absolute root size $r>1$ and satisfy
$$
C\le\frac{\log q}{\log r}.
$$
The checked witness is $f(X)=(X^2+1)^3$ and $C=3$. The checked supporting theorem gives the same inequality with $f(X)=(X^2+1)^k$ and $C=k$ for each integer $k\ge2$.

## Proof

Fix $k\ge2$. The polynomial has no rational root because $x^2+1>0$ for every rational $x$. To produce a modulus greater than an arbitrary natural number $B$, put $N=B+9$ and take $p$ to be the least prime divisor of $(N!)^2+1$, an integer greater than one. If $p\le N$, then it divides both $N!$ and $(N!)^2+1$, which would make it divide one. Thus $p>N$.

Take the remainder $s$ of $N!$ modulo $p$, so $0\le s<p$ and $p\mid s^2+1$. Raising the divisibility to power $k$ gives $p^k\mid(s^2+1)^k$. Therefore $q=p^k$ admits a root, and the set of its absolute root sizes has a least element $r$, with $r\le s<p$. If $r\le1$, a least root lift is one of $0,1,-1$. Lean checks these three evaluations as $1,2^k,2^k$. Each is positive and less than $p^k$ because $p>2$. None is divisible by $q$, so $r>1$.

Since $0<\log r\le\log p$ and $\log q=k\log p$, we obtain $\log q/\log r\ge k$. Also $q\ge p>B$, so the set of such moduli is unbounded and therefore infinite. At $k=3$ this contradicts the proposed finiteness for $C=3>2$, exactly as in the checked disproof. More generally, for any proposed uniform bound $C$, choose an integer $k\ge2$ with $k>C$. The same construction yields a single polynomial whose ratio exceeds $C$ for infinitely many moduli.

## Lean statements

`OMA.S_mo_202423.main` states the proposed finiteness above two. `SmallRoots.powerPolynomial_no_rational_root` verifies the polynomial family and `SmallRoots.infinitely_many_large_ratios` gives the infinite sets of moduli. `OMA.disproof` uses $k=3$. [Audited statement](https://github.com/Toolbloxindex/solved-problems/blob/v1.60.0/results/small-roots-prime-powers/LeftToSolveStatement.txt) · [Checked catalogue proof](https://github.com/Toolbloxindex/solved-problems/blob/v1.60.0/results/small-roots-prime-powers/LeftToSolveProof.txt). The standalone release also states the failure of every uniform finite bound in `SmallRoots.no_uniform_bound`. [Standalone checked Lean file](https://github.com/Toolbloxindex/solved-problems/blob/v1.60.0/results/small-roots-prime-powers/SmallPrimePowerRoots.lean).
