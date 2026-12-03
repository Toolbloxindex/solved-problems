# A counterexample to the divisor average as a square indicator

## Source and exact scope

The MathOverflow problem “A possible refinement to an oscillation result,” credited in the catalogue to Stanley Yao Xiao, starts from a known estimate for a double sum with Jacobi-symbol weights. It asks what can be said about the weighted sum

$$
\sum_{n\le N}\sum_{m\le M}a_n b_m\,\psi(m,n)\left(\frac{m}{n}\right)
$$

for $N,M\ge 1$ and complex sequences with $|a_n|,|b_m|\le 1$. The problem describes the extra weight $\psi(m,n)$ as the indicator that the congruence $x^2\equiv n\pmod m$ has a solution. [MathOverflow problem](https://mathoverflow.net/questions/301315)

The upstream Lean statement at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6` carries the credit “statement submitted by @Genbox”.

For positive odd $m$ and natural $n$, the weight is

$$
\psi(m,n)=2^{-\omega(m)}\sum_{d\mid m}\left(\frac{n}{d}\right),
$$

where $\omega(m)$ counts distinct prime divisors and the sum runs over the positive divisors of $m$. The Lean definition uses Mathlib’s `jacobiSym` on natural-number inputs and takes the average in the rationals. The symbol at denominator $1$ is $1$.

At the single input $(9,2)$, the weight is one half even though the congruence has no solution. The checked claim has no hypotheses. This is a supporting result about the proposed indicator interpretation. The double-sum question is outside its scope.

**Counterexample.** For $m=9$ and $n=2$, one has $\psi(9,2)=\frac12$ in $\mathbb Q$ and $x^2\ne 2$ for every $x\in\mathbb Z/9\mathbb Z$.

## Proof

The positive divisors of $9$ are exactly $1,3,9$. Testing divisibility among the integers from $1$ through $9$ gives those three divisors, and Lean proves the finite-set equality by `decide`. Lean also verifies $9=3^2$, that the exponent $2$ is nonzero, and that $3$ is prime. The lemma `Nat.primeFactors_pow` identifies the prime factors of $9$ with those of $3$, and `Nat.Prime.primeFactors` gives the singleton set $\{3\}$. Thus $\omega(9)=1$.

The Jacobi symbol at denominator $1$ is $1$. At denominator $3$ it is the Legendre symbol, which is $-1$ because $2$ is nonzero modulo $3$ and both nonzero classes modulo $3$ square to $1$. By the prime-power definition of the Jacobi symbol,

$$
\left(\frac{2}{9}\right)=\left(\frac{2}{3}\right)^2=1.
$$

Lean unfolds $\psi$ and substitutes the divisor set $\{1,3,9\}$ and the prime-factor set $\{3\}$. With the finite-sum expansion lemmas, `norm_num` verifies the rational evaluation

$$
\psi(9,2)=\frac{1+(-1)+1}{2^1}=\frac12.
$$

Lean proves $\neg\exists x\in\mathbb Z/9\mathbb Z,\ x^2=2$ by `decide`. The representatives $0,1,2,3,4,5,6,7,8$ exhaust the domain of this finite check. Their squares modulo $9$, in that order, are $0,1,4,0,7,7,0,4,1$. None is $2$.

## Lean statements

- `OMA.S_mo_301315.psi` defines the rational divisor average for natural-number inputs, with one factor of $2$ in the denominator for each distinct prime divisor of $m$.
- `OMA.S_mo_301315.main` states the conjunction of the value $\psi(9,2)=\frac12$ and the nonexistence of a square root of $2$ in $\mathbb Z/9\mathbb Z$. [Lean statement](statement.lean)
- `OMA.solution` proves that conjunction. [Lean proof](proof.lean)
