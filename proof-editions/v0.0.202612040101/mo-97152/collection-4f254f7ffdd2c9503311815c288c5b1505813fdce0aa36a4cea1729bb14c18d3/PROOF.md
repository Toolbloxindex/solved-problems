# No program decides strict positivity on $[0,1]$ from rational-input approximation codes for real functions continuous there

## Source and exact scope

The 2012 MathOverflow problem asks for an algorithm to test strict positivity of a continuous right-hand side in a scalar circuit model on a bounded closed interval $[a,b]$. It gives a polynomial and a formula involving a sine as examples and leaves the general input representation unspecified. [MathOverflow problem](https://mathoverflow.net/questions/97152)

The 2012 answer discusses polynomial nonnegativity. Comments suggest Sturm sequences for testing positivity of univariate polynomials and point to work on expressions involving sines and polynomials. [Answer on polynomial nonnegativity](https://mathoverflow.net/a/97170) · [Comment on Sturm sequences](https://mathoverflow.net/questions/97152#comment249351_97152) · [Comment on sines and polynomials](https://mathoverflow.net/questions/97152#comment249352_97152)

The catalogue credits Adel Ahmadyan for the source problem. The upstream Lean repository at commit `a5afd3b7d73d76749f16d4b2a04ba32a2994a45f` supplies the statement credited to @marcusbuffett.

The theorem is a supporting result for the problem. Even if a tester is only required to return an answer for valid approximation codes, the code alone cannot always tell it whether a real function continuous on the unit interval stays strictly above zero throughout that interval. The proof uses codes for constant functions.

Write $I=[0,1]$. A program code denotes a partial recursive function on natural numbers. The input for a rational $q$ and precision index $k\in\mathbb N$ is the natural-number pair of the encoding of $q$ and $k$. An output decodes by unpairing it, reading the first component as an encoded integer $a$, and using the second component $m$ to give the positive denominator $m+1$. The decoded value is $a/(m+1)$. A code represents $f$ if, for every rational $q\in I$ and every $k$, it returns a value whose absolute error from $f(q)$ is at most $1/(k+1)$.

**Theorem.** There is no tester code $t$ such that, for every code $c$ and every function $f\colon\mathbb R\to\mathbb R$ continuous on $I$ and represented by $c$, one of the following holds.

- On the encoding of $c$, the tester returns $1$, and $f(x)>0$ for every real $x\in I$.
- On the encoding of $c$, the tester returns $0$, and $\neg(\forall x\in I,\ f(x)>0)$.

## Proof

Suppose such a tester $t$ exists. For a code $c$ and a natural number $s$, let $E_s(c)$ be the result of the bounded evaluator for $t$ on the encoding of $c$ at bound $s$. This evaluator is primitive recursive. Its completeness property says that evaluation of $t$ on this input returns $0$ exactly when $E_s(c)$ reports $0$ for some $s$.

### Constructing a program that can use its own code

For each $c$, define a real number $A(c)$. If any $E_s(c)$ reports $0$, let $m$ be the least such $s$ and put $A(c)=1/(m+1)$. Otherwise put $A(c)=0$. By completeness of the bounded evaluator, $A(c)>0$ exactly when $t$ on the encoding of $c$ returns $0$. The definition of $A(c)$ uses a classical case distinction. The approximation program uses the following bounded search.

For a proposed code $c$ and natural-number input $n$, search the bounds $s=0,1,2,\ldots$ in order. At each $s$, apply the following rules in order.

1. If $E_s(c)$ reports $0$, return the pair of the integer encoding of $1$ and $s$. This decodes to $1/(s+1)$.
2. If $s=n$, return the pair of the integer encoding of $0$ and $0$. This decodes to $0$.
3. Otherwise continue the search.

The candidate at each $s$ is primitive recursive in $(c,n,s)$. It uses bounded evaluation, the encoding of $c$, equality tests, pairing, and conditional selection between the indicated outputs and absence of an output. The partial recursive search theorem used in Lean says that searching a computable sequence of optional outputs for its first available value defines a partial recursive operation. If the candidate at a bound yields a value and all earlier candidates are absent, this search returns that value. For every natural-number input $n$, the search visits only bounds in $\{0,\ldots,n\}$. It returns the encoded reciprocal at the first bound reporting $0$, if one occurs in that range, and the encoded rational $0$ otherwise.

Apply the fixed-point theorem for partial recursive codes to this two-argument partial recursive operation. It gives a code $c$ whose evaluation at each $n$ equals the result of the search with parameters $(c,n)$. In particular, the code tested inside the search is the very code whose evaluation performs the search, as given by the fixed-point equality.

### Verifying the approximation guarantee

Let $f(x)=A(c)$ for all real $x$. This constant function is continuous on $I$. Fix a rational $q\in I$ and a precision index $k$. The input $n$ is the natural-number pair of the encoding of $q$ and $k$. The pairing function is at least its second component, so $k\le n$.

If the least bound $m$ reporting $0$ exists and satisfies $m\le n$, no bound before $m$ meets either stopping condition. At $m$ the search returns the code for $1/(m+1)$, even if $m=n$, because the test for an output of $0$ from $t$ takes precedence. The returned value equals $A(c)$, giving error zero.

If the least bound $m$ exists and $m>n$, no bound through $n$ reports $0$, so the search returns the code for $0$ at $n$. The error is $1/(m+1)$. Since $k\le n<m$, the positive denominators satisfy $k+1\le m+1$. Taking reciprocals gives $1/(m+1)\le 1/(k+1)$.

If no bound reports $0$, the search again returns the code for $0$ at $n$, and $A(c)=0$ gives error zero. These cases prove that $c$ represents $f$.

### Contradicting both tester outcomes

The tester's specification applies to this $c$ and $f$ by the continuity and representation just established. If it returns $1$ and $f$ is strictly positive on $I$, apply the positivity condition at $0$. The inequalities $0\le 0\le 1$ give $0\in I$, so $A(c)>0$. By the characterization of $A(c)>0$, evaluation of the same tester on the same input also returns $0$. A partial function has at most one value at each input, so this gives the impossible equality $1=0$ in $\mathbb N$.

If the tester returns $0$ and the strict positivity condition fails, its output implies $A(c)>0$. Since $f$ is constant with that value, $f(x)>0$ at every $x\in I$, contradicting the failure of the condition. Both possibilities contradict the tester's specification.

## Lean statements

- `OMA.S_mo_97152.rationalValue` decodes natural-number outputs as quotients of an integer and a positive denominator. `OMA.S_mo_97152.Represents` specifies the approximation condition on rational inputs in $I$.
- `OMA.S_mo_97152.main` states the nonexistence of a tester satisfying the two output clauses for all codes representing functions continuous on $I$. [Lean statement](statement.lean)
- `OMA.mo97152Candidate` defines the optional output at each search bound. `OMA.mo97152CandidateComputable` proves its computability, and `OMA.mo97152First` shows that the search returns the first available value. `OMA.mo97152Rational` verifies the decoding of a pair formed from an encoded integer and a denominator index.
- `OMA.mo97152Value` defines the constant value from the first bound reporting $0$. `OMA.mo97152Positive` characterizes its positivity by the tester's output, and `OMA.mo97152Represents` proves that any code satisfying the search equality represents the corresponding constant function.
- `OMA.solution` has the statement of `OMA.S_mo_97152.main`. It applies the fixed-point theorem and rules out the two tester outcomes. [Lean proof](proof.lean)
