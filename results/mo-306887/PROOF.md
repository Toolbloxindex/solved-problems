# The inverse of the scalar matrix formed from one real row has entry in $(0,\gamma]$

## Source and exact scope

Christo’s MathOverflow problem asks for an approximation to $\mathbb E(R^{-1})$ for $R=A\Lambda^{-1}A^H+\gamma^{-1}I_n$, where $A$ is a given $n\times m$ matrix with $m\gg n$, $A^H$ is its conjugate transpose, and the diagonal entries of $\Lambda$ and the scalar $\gamma$ are independent gamma-distributed random variables. [MathOverflow problem](https://mathoverflow.net/questions/306887)

Statement submitted by @Genbox in the `formal-conjectures` repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`.

The checked theorem is a supporting result for the real one-row setting. For arbitrary real row entries and positive diagonal entries, the inverse matrix has a single positive entry, with the positive parameter $\gamma$ as an upper bound. This holds pointwise for any column count, including zero. The requested approximation to the expectation under the stated probability law is outside the scope of the theorem.

**Theorem.** For every natural number $m$, let $I_m=\{0,\ldots,m-1\}$, with $I_0=\varnothing$. Let $a,\lambda\colon I_m\to\mathbb R$ be arbitrary and let $\gamma\in\mathbb R$. Assume $0<\lambda_i$ for each $i\in I_m$ and $0<\gamma$. Set

$$
R=\sum_{i\in I_m}\frac{a_i^2}{\lambda_i}+\frac{1}{\gamma},
$$

where the empty sum is zero. Then $0<1/R$ and $1/R\le\gamma$.

## Proof

For a real row $A=(a_i)_{i\in I_m}$, the conjugate transpose $A^H$ is the ordinary transpose. Since $\Lambda=\operatorname{diag}(\lambda_i)$ has positive diagonal entries, its inverse has diagonal entries $1/\lambda_i$. The single entry of $A\Lambda^{-1}A^H$ is therefore $S=\sum_{i\in I_m}a_i^2/\lambda_i$. Adding $\gamma^{-1} I_1$ gives the matrix with single entry $R=S+1/\gamma$.

Each square $a_i^2$ is nonnegative, and each denominator $\lambda_i$ is positive, so each quotient is nonnegative. Thus $S\ge 0$, including when the sum is empty. Since $\gamma>0$, its reciprocal is positive. Consequently $R\ge 1/\gamma>0$, which gives $1/R>0$. The matrix with single entry $1/R$ is the inverse because the product of the two entries is $1$.

For $0<x\le y$, dividing $x\le y$ by $xy>0$ gives $1/y\le 1/x$. Applying this with $x=1/\gamma$ and $y=R$ yields

$$
\frac{1}{R}\le\frac{1}{1/\gamma}=\gamma.
$$

## Lean statements

- `OMA.S_mo_306887.main` states the scalar bound for every $m$, both real-valued functions on the $m$ indices, and every real $\gamma$ under the stated positivity hypotheses. [Lean statement](statement.lean)
- `OMA.solution` proves that exact statement. It uses `Finset.sum_nonneg` with `sq_nonneg` and `div_nonneg` for the sum, `one_div_pos` for positivity of reciprocals, and `one_div_le_one_div_of_le` to reverse the inequality between $1/\gamma$ and $R$. The identity `one_div_one_div` simplifies the resulting upper bound to $\gamma$. [Lean proof](proof.lean)
