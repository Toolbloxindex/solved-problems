# A counterexample to polynomial point counts for square-zero symmetric $2\times 2$ matrices over prime fields

## Source and exact scope

Alexander Chervov's MathOverflow problem asks whether the number of nilpotent matrix polynomials $L(t)=\sum_{i=0}^k L_i t^i$ with arbitrary $n\times n$ coefficients over $\mathbb F_q$ is polynomial in the prime power $q$. It also asks for a generating function over the matrix size $n$ and whether the generating function over the degree bound $k$ is rational. [MathOverflow problem 470969](https://mathoverflow.net/questions/470969)

Statement from LeftToSolve's open-math-agents repository (commit 7f5e0bbdd1037c502ba75c1568f45719830447b6). This is a supporting result for Question 1. It takes $n=2$ and $k=0$ and restricts the constant coefficient to symmetric matrices over prime fields.

Over $\mathbb F_p$, the ambient symmetric class has $p^3$ elements because each matrix is specified by three independent entries. Imposing nilpotence changes the count so that no single polynomial with rational coefficients gives the size of the resulting class across all prime fields. In size two, nilpotence is equivalent to having square zero.

**Counterexample.** For each prime $p$, let $C(p)$ count the square-zero symmetric $2\times 2$ matrices over $\mathbb F_p$, represented by triples $(x,y,z)\in\mathbb F_p^3$ satisfying

$$
x^2+y^2=0,\qquad y(x+z)=0,\qquad y^2+z^2=0.
$$

For every $P\in\mathbb Q[T]$, there exists a prime $p$ with $P(p)\ne C(p)$, where $p$ and $C(p)$ are viewed as rational numbers.

## Proof

### The matrix equations and their counts

For $A=\begin{pmatrix}x&y\\y&z\end{pmatrix}$, direct multiplication gives

$$
A^2=\begin{pmatrix}
x^2+y^2 & y(x+z)\\
y(x+z) & y^2+z^2
\end{pmatrix}.
$$

Thus the three equations are exactly the entries required to vanish, including in characteristic two.

A nonzero nilpotent endomorphism in dimension two is singular and has rank one. Its restriction to its image is nilpotent, so it vanishes on that line. Its square is therefore zero. Conversely, square zero implies nilpotence.

Let $p$ be a prime with $p\equiv 3\pmod 4$. For $a,b\in\mathbb F_p$ with $a^2+b^2=0$, a nonzero $b$ would give $(a/b)^2=-1$ by division by $b^2$. The imported square criterion for $-1$ in a prime field, used here through `ZMod.exists_sq_eq_neg_one_iff`, excludes a square root of $-1$ when the prime is $3$ modulo $4$. Hence $b=0$, and $a^2=0$ implies $a=0$ because $\mathbb F_p$ is a field. Applying this to $(x,y)$ and $(y,z)$ forces the zero triple. That triple satisfies all three equations, so $C(p)=1$.

At $p=2$, Lean checks primality by `decide` and uses `decide +kernel` to verify that exactly two of the eight triples in $\{0,1\}^3$ satisfy the three equations over $\mathbb F_2$. Squaring fixes each field element, so the first and third equations give $x=y=z$, and then the middle equation holds because $x+z=0$. The two triples are $(0,0,0)$ and $(1,1,1)$, giving $C(2)=2$.

### Infinitely many primes with count one

First, every natural number $n\equiv 3\pmod 4$ has a prime divisor congruent to $3$ modulo $4$. Use strong induction on $n$. Since $n\ne 1$, the prime divisor existence theorem for natural numbers supplies a prime $p$ dividing $n$. If $p\equiv 3\pmod 4$, it is the required divisor. Otherwise write $n=pk$. We have $k>0$ since $n>0$, and $p\ge 2$ gives $k<pk=n$. Lean splits into cases on $r=p\bmod 4$ and $s=k\bmod 4$, each in $\{0,1,2,3\}$, and simplifies the arithmetic. Only $(r,s)=(1,3)$ satisfies both $r\ne 3$ and $rs\equiv 3\pmod 4$, so $k\equiv 3\pmod 4$. The induction hypothesis supplies a prime divisor of $k$ congruent to $3$ modulo $4$, and it divides $n$ as well.

Suppose the primes congruent to $3$ modulo $4$ formed a finite set and let $N$ be their product, with empty product $1$. All prime factors are positive, so $N>0$. Now $n=4N-1$ is a natural number congruent to $3$ modulo $4$. By the preceding result it has a prime divisor $p\equiv 3\pmod 4$. This prime belongs to the set used to form $N$, so it also divides $4N=n+1$. It would then divide $(n+1)-n=1$, which is impossible for a prime. The set is therefore infinite.

### The polynomial obstruction

Suppose $P(p)=C(p)$ for every prime $p$. Each prime $p\equiv 3\pmod 4$ is then a root of $P-1$. There are infinitely many such primes, and distinct natural numbers give distinct rational numbers. The proof uses the polynomial root theorem over $\mathbb Q$, which says that a nonzero polynomial has at most its degree many distinct roots. Consequently $P-1$ is the zero polynomial and $P=1$. At $p=2$ this gives $P(2)=1$, contrary to the count $C(2)=2$.

## Lean statements

- `OMA.S_mo_470969.count` counts the triples in $\mathbb Z/p\mathbb Z$ satisfying the three square-zero equations when $p$ is prime.
- `OMA.S_mo_470969.main` states that every rational polynomial fails to match that count at some prime. `OMA.solution` proves the type of this declaration.
- `OMA.P_mo_470969.prime_factor_mod_four` gives a prime divisor congruent to $3$ modulo $4$ for each natural number congruent to $3$ modulo $4$. `OMA.P_mo_470969.infinite_primes_mod_four` proves that there are infinitely many such primes.
- `OMA.P_mo_470969.squares_add_eq_zero` proves that over such a prime field both terms in a vanishing sum of two squares must come from zero elements. `OMA.P_mo_470969.count_mod_four` gives the resulting count of $1$, and `OMA.P_mo_470969.count_two` gives the count of $2$ at the prime $2$.

[Lean statement](statement.lean) · [Lean proof](proof.lean)
