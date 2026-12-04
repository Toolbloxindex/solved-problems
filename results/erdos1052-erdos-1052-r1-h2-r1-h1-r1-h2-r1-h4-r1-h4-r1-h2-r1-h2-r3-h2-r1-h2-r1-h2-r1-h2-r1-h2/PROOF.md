# A zero bound for the exponent of 2 in the level-12 branch of Erdős problem 1052

## Source and exact scope

The supplied LeftToSolve problem asks for a uniform bound on the exponent of $2$ under the conditions of the level-12 branch. The Lean statement is from `OMAReductions` at upstream commit `d75f41bab0b00a0e0a69b34db23a7e3e260c9b12`. [LeftToSolve source problem](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1.H2)

A divisor $d$ of a positive integer $n$ is unitary if $\gcd(d,n/d)=1$. The number $n$ is unitary perfect if its positive unitary divisors sum to $2n$. For a prime $p$, write $v_p(n)$ for its exponent in $n$.

Zero is a uniform bound for the branch because it has no candidates. The contradiction already follows from unitary perfection, the requirement that $23$ be the only odd prime whose square divides $n$, and the requirement that the exponent of $23$ be $2^{12}$ times an odd integer. The bound answers the supplied problem in full and gives a supporting result for the broader problem. [Erdős problem 1052](https://lefttosolve.com/p/Erdos1052.erdos_1052)

**Theorem.** Let $B=\{7,13,103,367,733,823,4231,8191,8461\}$. There exists $A\in\mathbb N$ such that every unitary perfect natural number $n$ satisfying the following conditions has $a\le A$, where $a=v_2(n)$ and $e=v_{23}(n)$. One can take $A=0$.

- For every natural number $p$, the conditions that $p$ is prime, $p\ne 2$, and $p^2\mid n$ hold together if and only if $p=23$.
- $2048\mid e$, $a\not\equiv 10\pmod{20}$, $a\not\equiv 14\pmod{28}$, and $a\equiv 2\pmod{4}$.
- Every element of $B$ divides $n$, and $16927\nmid n$.
- For at least one triple $(x,y,z)$ in the table below, every element of $B\cup\{x,y,z\}$ divides $n$.
- $3\nmid a$, $11\nmid a$, $e\equiv 4096\pmod{8192}$, and $s\nmid \lfloor e/4096\rfloor$ for every $s\in\{3,5,41,43,61,97\}$.

| $x$ | $y$ | $z$ |
| ---: | ---: | ---: |
| 16381 | 194671 | 1685503 |
| 16381 | 194671 | 3113647 |
| 16381 | 194671 | 4315903 |
| 16381 | 524287 | 775513 |
| 16921 | 131071 | 4826071 |
| 16921 | 131071 | 4845823 |
| 16921 | 131071 | 12058531 |
| 16921 | 135367 | 4315903 |
| 16921 | 194671 | 524287 |
| 16921 | 194671 | 775513 |
| 16921 | 194671 | 1048447 |
| 16921 | 262111 | 524221 |
| 16921 | 262111 | 524287 |

## Proof

Take $A=0$ and suppose $n$ satisfies the hypotheses.

### Constraints from the unitary divisor sum

The repeated-prime condition implies $23^2\mid n$. Let $P$ be the set of odd prime divisors of $n$ other than $23$. Every $r\in P$ occurs to exponent one. A unitary divisor contains either the whole power of each prime dividing $n$ or none of it. Consequently

$$
2n=\prod_{\substack{p\mid n\\p\text{ prime}}}\bigl(1+p^{v_p(n)}\bigr).
$$

The product contains $1+23^e$ and also $r+1$ for each $r\in P$. These factors give the three consequences used from the imported Lean lemma `facts`. An odd prime $q\ne23$ dividing $1+23^e$ divides $2n$, so it divides $n$ and belongs to $P$. The same implication holds if $q$ divides $r+1$ for some $r\in P$. Finally, $q^2$ cannot divide $r+1$ for such $q$ and $r$, because then $q^2$ would divide $2n$ and hence $n$, contradicting the repeated-prime condition.

### A prime divisor forced by the exponent of 23

Set $M=725041153$. Lean applies Lucas's primality criterion with base $13$. The factorization $M-1=2^{14}3^3\cdot11\cdot149$ gives the four prime divisors $2,3,11,149$ of $M-1$. The table lists all five powers of $13$ evaluated modulo $M$ in this certificate.

| Exponent | Residue modulo $M$ |
| ---: | ---: |
| $M-1=725041152$ | 1 |
| $(M-1)/2=362520576$ | 725041152 |
| $(M-1)/3=241680384$ | 692985855 |
| $(M-1)/11=65912832$ | 346871545 |
| $(M-1)/149=4866048$ | 11836998 |

The first congruence makes $13$ a unit modulo $M$ with order dividing $M-1$. Every proper divisor of $M-1$ divides $(M-1)/\ell$ for some prime divisor $\ell$ of $M-1$. The last four residues are all different from $1$, so the order is $M-1$. Thus the powers of $13$ account for all $M-1$ nonzero residue classes, making every one a unit. It follows that $M$ is prime.

Lean also checks that $1+23^{4096}$ has residue $0$ modulo $M$. The congruence $e\equiv4096\pmod{8192}$ gives $e=4096k$ for a positive odd integer $k$. Setting $X=23^{4096}$ gives $X\equiv-1\pmod{X+1}$, so $X^k+1\equiv0\pmod{X+1}$. Hence $M\mid 1+23^e$, which puts $M$ in $P$.

### The divisibility contradiction

Since $M+1=211\cdot3436214$, the prime $211$ belongs to $P$. Then $211+1=53\cdot4$ puts the prime $53$ in $P$. But $53+1=54=3^2\cdot6$, so $3^2$ divides the unitary divisor sum $2n$. As $3$ is odd, $3^2\mid n$, contradicting the repeated-prime condition.

The fixed arithmetic checks also verify that $3,11,23,53,149,211$ are prime, that $23\ne2$, that $M,211,53,3$ are each different from $2$ and $23$, and that $211\mid M+1$, $53\mid212$, and $3^2\mid54$. The contradiction shows that $A=0$ is a valid uniform bound.

## Lean statements

- `OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1.H2` states the existence of the uniform bound under the hypotheses in the theorem. [Lean statement](statement.lean)
- `OMA.solution` proves that proposition with the witness $A=0$. Its private lemmas `levelTwelveFactor_prime` and `levelTwelveFactor_dvd` certify the primality of $M$ and the divisibility $M\mid 1+23^{4096}$. [Lean proof](proof.lean)
