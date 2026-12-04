# Strictly ordered preimages of increasing levels for continuous nondecreasing functions

## Source and exact scope

Paul Mineiro’s MathOverflow problem asks whether reusing intermediate iterates can make successive runs of Brent’s method more efficient when finding points at prescribed levels. It gives the targets in sorted order, assumes they are positive, and starts with bracket endpoints $0$ and $1$. [MathOverflow problem 427978](https://mathoverflow.net/questions/427978)

The upstream Lean repository records the credit “statement submitted by @Genbox” at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`.

Take any finite ascending list of distinct levels strictly between the endpoint values of a continuous nondecreasing function on the unit interval. The function takes those values at points in the interval that can be chosen in the same strict order. The function can have flat portions, and the levels can have any sign. This supporting result justifies moving the left bracket endpoint to a previously found solution when searching for a larger level. The source problem’s efficiency question concerns reusing intermediate iterates.

**Theorem.** Let $k$ be a natural number and let $I_k$ be the set of integers $i$ with $0\le i<k$, in their usual order. Let $f\colon\mathbb R\to\mathbb R$ be continuous and nondecreasing on $[0,1]$. For every strictly increasing $c\colon I_k\to\mathbb R$ with $f(0)<c_i<f(1)$ for each $i\in I_k$, there exists a strictly increasing $a\colon I_k\to\mathbb R$ with $a_i\in[0,1]$ and $f(a_i)=c_i$ for each $i\in I_k$.

## Proof

Fix $k$, $f$ and $c$ satisfying the hypotheses. For each $i\in I_k$, the endpoint inequalities give $f(0)\le c_i\le f(1)$. Since $0\le 1$ and $f$ is continuous on $[0,1]$, the intermediate value theorem supplies a point $a_i\in[0,1]$ with $f(a_i)=c_i$. Choose one such point for each index. For $k=0$, this is the empty assignment.

Take $i,j\in I_k$ with $i<j$. If $a_j\le a_i$, then monotonicity on $[0,1]$ gives $f(a_j)\le f(a_i)$. Using the defining equations, this says $c_j\le c_i$, contradicting $c_i<c_j$. Hence $a_i<a_j$, so the assignment is strictly increasing.

Consequently, when $i<j$, the interval $[a_i,1]$ contains $a_j$ and brackets the level $c_j$ because $f(a_i)=c_i<c_j<f(1)$.

## Lean statements

- `OMA.S_mo_427978.main` states the existence of a strictly increasing assignment of preimages in $[0,1]$ for strictly increasing targets indexed by `Fin k`, under the continuity, monotonicity and endpoint hypotheses. [Lean statement](statement.lean)
- `OMA.solution` proves that exact statement. It uses Mathlib’s `intermediate_value_Icc` to obtain each preimage and monotonicity on the interval to prove the strict order. [Lean proof](proof.lean)
