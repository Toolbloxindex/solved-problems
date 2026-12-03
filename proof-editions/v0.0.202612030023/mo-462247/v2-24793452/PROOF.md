# Recurrences for central binomial coefficients and their squares

## Source and exact scope

The MathOverflow problem “Filling in some missing squares for classes of power series” asks about coefficient recurrences for classes of power series. Its examples include an algebraic power series with central binomial coefficients and a D-finite power series whose coefficients are their squares. [MathOverflow problem](https://mathoverflow.net/questions/462247)

The formalization was generated with Codex and submitted by @Genbox. It proves two recurrences for the coefficients of these examples, using natural-number arithmetic and indices starting at $0$. Write $a_n=\binom{2n}{n}$ for the central binomial coefficient, with $a_0=1$, and $b_n=a_n^2$ for its square.

**Theorem.** For every natural number $n\ge 0$, the following two identities hold.

$$
\begin{aligned}
(n+1)a_{n+1} &= 2(2n+1)a_n,\\
(n+1)^2 b_{n+1} &= 4(2n+1)^2 b_n.
\end{aligned}
$$

## Proof

Fix a natural number $n$. Mathlib's central binomial coefficient recurrence, `Nat.succ_mul_centralBinom_succ`, states that $(n+1)c_{n+1}=2(2n+1)c_n$ for every natural number $n$, where $c_k$ is `Nat.centralBinom k`. It applies to our $n$ directly. By definition $c_k=\binom{2k}{k}=a_k$, so unfolding that definition at $k=n$ and $k=n+1$ gives the first identity.

Squaring the first identity gives the middle equality in

$$
(n+1)^2 b_{n+1}
= \bigl((n+1)a_{n+1}\bigr)^2
= \bigl(2(2n+1)a_n\bigr)^2
= 4(2n+1)^2 b_n.
$$

For the first equality, use $b_{n+1}=a_{n+1}^2$ and the product rule $(xy)^2=x^2y^2$. The final equality uses the same rule for the three factors, together with $2^2=4$ and $a_n^2=b_n$. This is the polynomial identity verified by Lean's ring normalization. Since $n$ was arbitrary, the two identities hold for every natural number $n$.

## Lean statements

- `OMA.S_mo_462247.main` states the conjunction of the two identities for every natural number, writing the coefficients with `Nat.choose`. [Lean statement](statement.lean)
- `OMA.solution` proves that conjunction by applying Mathlib's central binomial recurrence and squaring it. [Lean proof](proof.lean)
