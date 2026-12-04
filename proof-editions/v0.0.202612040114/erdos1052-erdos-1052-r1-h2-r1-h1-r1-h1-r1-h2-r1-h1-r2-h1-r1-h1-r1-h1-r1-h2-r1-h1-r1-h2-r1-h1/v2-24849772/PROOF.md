# Vertex divisibility and the exponent sum bound $v_2(n)+1$ for indexed chains with steps $p_{i+1}+1=2^{h_i}p_i$ between primes congruent to $1$ modulo $3$, positive odd $h_i\le H$, and an endpoint reachable from a prime divisor $q\equiv1\pmod 3$ of a unitary perfect $n$ by moves $u\to v$ to primes $v>3$ dividing $u+1$, where $3^2$ is the only odd prime square dividing $n$

## Source and exact scope

The theorem proves both conclusions of the LeftToSolve problem, vertex divisibility and the exponent sum bound, under the hypotheses stated there. The upstream `OMAReductions` file at commit `7fb542724604139307b4f3306ddd2ad5cde9de5c` credits `@moltobenegesserit` for the reduction that formulates this problem. [LeftToSolve problem](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1)

This is a supporting result for Erdős problem 1052. The parent reduction for $H\ge 3$ uses these conclusions together with an additional hypothesis that bounds the number of steps with exponent at least three. [Erdős problem 1052](https://lefttosolve.com/p/Erdos1052.erdos_1052)

A divisor $d$ of a positive integer $n$ is *unitary* if $\gcd(d,n/d)=1$. The number $n$ is unitary perfect if its unitary divisors sum to $2n$. For positive $n$, $v_2(n)$ is the exponent of $2$ in $n$. Define a directed step from $u$ to $v$ when $v>3$ is prime and divides $u+1$. Reachability means a finite sequence of these steps, including the sequence of length zero.

Start with a unitary perfect number divisible by $9$ and by no other odd prime square. Choose a prime factor that leaves remainder one when divided by three, and use it as the starting point for reachability. For any cap, consider a finite chain ending at a reachable vertex. On each chain step both vertices must be primes that leave remainder one when divided by three. The next vertex plus one must be the current vertex multiplied by a power of two with positive odd exponent within the cap. Every vertex then divides the original number, one more than each vertex divides twice that number, and the exponents sum to at most one more than the exponent of two in the original number. A chain of length zero is allowed, with its single vertex subject to the reachability condition.

**Theorem.** Let $n,a,q,H$ be natural numbers with $n$ unitary perfect and $a=v_2(n)$. Assume the following equivalence for every natural number $r$.
$$
\bigl(r\text{ is prime}\ \land\ r\ne 2\ \land\ r^2\mid n\bigr)
\quad\Longleftrightarrow\quad r=3.
$$
Suppose $q$ is prime, $q\mid n$, and $q\equiv1\pmod 3$. For every natural number $m$ and every pair of functions $p,h\colon\mathbb N\to\mathbb N$, write $p_i=p(i)$ and $h_i=h(i)$. Assume that $p_m$ is reachable from $q$ by the directed steps defined above and that, for every $0\le i<m$, the numbers $p_i$ and $p_{i+1}$ are prime and congruent to $1$ modulo $3$ and satisfy
$$
0<h_i\le H,\qquad h_i\text{ is odd},\qquad p_{i+1}+1=2^{h_i}p_i.
$$
Then $p_i\mid n$ and $p_i+1\mid 2n$ for every $0\le i\le m$, and
$$
\sum_{i=0}^{m-1}h_i\le a+1.
$$
When $m=0$, the step hypotheses are vacuous, the divisibility conclusions apply to $p_0$, and the sum is zero.

## Proof

### The unitary divisor product

Let $P$ be the set of prime divisors of $n$, and let $e_r$ be the exponent of $r$ in $n$ for $r\in P$. A unitary divisor contains either the full prime power $r^{e_r}$ or none of it. Any intermediate exponent would give a common prime factor of the divisor and its complementary divisor. Conversely, every choice of full prime powers gives a unitary divisor. Thus the unitary-perfect identity used in the proof is
$$
\prod_{r\in P}(1+r^{e_r})=2n.
$$
For any prime $r>3$ dividing $n$, the square-divisor hypothesis rules out $r^2\mid n$. Since $r\mid n$, the exponent is exactly one, as given by the imported exponent lemma. Therefore the factor for $r$ is $r+1$, so $r+1\mid 2n$.

A prime congruent to $1$ modulo $3$ exceeds $3$, since a prime is at least $2$ and neither $2$ nor $3$ has that residue. Also, if a prime $r>3$ divides $2n$, Euclid's lemma gives $r\mid 2$ or $r\mid n$. Every divisor of $2$ is at most $2$, so $r\mid n$. Lean checks the natural-number inequality $0<2$ directly when applying the divisor bound.

### Forward reachability and backward descent

Every vertex reachable from $q$ is prime, exceeds $3$, and divides $n$. These properties hold at $q$ by the assumptions on $q$ and the residue observation. If they hold at a vertex $u$, then $u+1\mid 2n$ by the unitary divisor product. A directed step from $u$ to $v$ gives a prime $v>3$ with $v\mid u+1$, hence $v\mid 2n$. The cancellation of $2$ just proved gives $v\mid n$. Induction on the number of directed steps gives the three properties at $p_m$, including when $p_m=q$.

Now descend from $p_m$ through the indexed chain. If $i<m$ and the three properties hold at $p_{i+1}$, then $p_{i+1}+1\mid 2n$. The step equation gives $p_i\mid p_{i+1}+1$, and the step hypotheses give that $p_i$ is prime and congruent to $1$ modulo $3$. Thus $p_i>3$ and $p_i\mid 2n$, so $p_i\mid n$. By downward induction the properties hold at each $p_i$, and the product identity gives $p_i+1\mid 2n$ at each index, including both endpoints.

### Distinct factors and the valuation bound

For every $i<m$, positivity of $h_i$ gives $2^{h_i}\ge 2$. The recurrence gives $p_{i+1}+1\ge2p_i$. Since $p_i\ge2$, this implies $p_{i+1}>p_i$. Consequently the successor primes $p_1,\ldots,p_m$ are pairwise distinct and, by the descent, belong to $P$.

For each $i<m$, the factor of the unitary divisor product indexed by $p_{i+1}$ is $p_{i+1}+1$, which the recurrence makes divisible by $2^{h_i}$. Multiplying these divisibilities gives
$$
2^{\sum_{i=0}^{m-1}h_i}
=\prod_{i=0}^{m-1}2^{h_i}
\mid \prod_{i=0}^{m-1}(p_{i+1}+1)
\mid 2n.
$$
The second divisibility holds because the successor primes are distinct, so each displayed factor occurs at its own index in the full product. For $m=0$, the products are empty and equal $1$.

Since $n>0$ and $2\ne0$, $2n$ is nonzero. Lean checks $2\ne0$ directly in $\mathbb N$. For a nonzero natural number $N$, prime factorization gives $2^s\mid N$ exactly when $s\le v_2(N)$. Applying this with $N=2n$ bounds the exponent sum by $v_2(2n)$. Additivity of the valuation on the nonzero factors $2$ and $n$ gives $v_2(2n)=v_2(2)+v_2(n)=1+a$.

## Lean statements

- `OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1` states the conjunction of vertex divisibility and the exponent sum bound for the specified indexed chains. [Lean statement](statement.lean)
- `OMA.solution` proves that proposition by propagating divisibility along reachability, descending the indexed chain, and using distinct successor primes in the unitary divisor product. Its private lemmas `erdos1052_chain_prime_gt_three` and `erdos1052_chain_dvd_of_dvd_two_mul` give the residue observation and the cancellation of $2$. [Lean proof](proof.lean)
- `prod_eq_two_mul` supplies the unitary divisor product identity, and `ordinary_prime_exponent` gives exponent one for prime divisors other than $2$ and $3$ under the square-divisor hypothesis. The final step uses `padicValNat_dvd_iff_le` for prime-power divisibility, `padicValNat.mul` for additivity, and `padicValNat_self` for the valuation of $2$.

## References

[Source problem](<https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1>)  
Formal statement — from LeftToSolve's open-math-agents repository (commit 7fb542724604139307b4f3306ddd2ad5cde9de5c)
