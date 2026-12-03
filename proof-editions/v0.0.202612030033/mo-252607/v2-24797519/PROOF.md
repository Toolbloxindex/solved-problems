# A coordinate union bound for maximum-norm tails

## Source and exact scope

In the MathOverflow problem *Concentration of Sub-exponential random Vectors*, Steve asks whether a random vector can be called sub-exponential when the $\psi_1$ norms of its projections onto unit vectors are uniformly bounded, in analogy with the $\psi_2$ definition for sub-Gaussian vectors. The problem also asks whether this condition yields a Bernstein-type concentration inequality analogous to the univariate one. [MathOverflow problem](https://mathoverflow.net/questions/252607)

The Lean theorem uses the statement from LeftToSolve's open-math-agents repository (commit 7f5e0bbdd1037c502ba75c1568f45719830447b6).

If each coordinate reaches a given threshold in absolute value on a set of outer measure at most $B$, then the set where at least one coordinate reaches that threshold has outer measure at most $dB$, where $d$ is the number of coordinates. The coordinate functions are arbitrary.

This is a supporting result for the source problem. In positive dimension, each coordinate is a projection onto a standard unit vector, so a scalar tail bound valid uniformly over unit projections can be used as $B$ to control the maximum-norm tail with the factor $d$.

Write $\mu_{\mathbb R}(A)$ for the real-valued measure of a set $A$, obtained by converting its extended nonnegative measure to a real number. Lean's measure is defined on arbitrary sets by outer measure, and here every set has measure at most $1$, so the conversion preserves order and finite sums. For $d>0$, the event that some $|X_i(\omega)|$ is at least $t$ is the tail event for the maximum norm. For $d=0$, the existential event is empty.

**Theorem.** Let $(\Omega,\mathcal F,\mu)$ be a probability space, let $d$ be a natural number, and let $(X_i)_{i\in\mathrm{Fin}(d)}$ be any family of functions $X_i\colon\Omega\to\mathbb R$, where $\mathrm{Fin}(d)=\{0,\ldots,d-1\}$ is empty for $d=0$. For every $t,B\in\mathbb R$, if
$$
\mu_{\mathbb R}\bigl(\{\omega\in\Omega:t\le |X_i(\omega)|\}\bigr)\le B
\qquad\text{for every }i\in\mathrm{Fin}(d),
$$
then
$$
\mu_{\mathbb R}\bigl(\{\omega\in\Omega:\exists i\in\mathrm{Fin}(d),\ t\le |X_i(\omega)|\}\bigr)
\le dB,
$$
where $d$ is interpreted as a real number in the product.

## Proof

For each $i\in\mathrm{Fin}(d)$ put $A_i=\{\omega\in\Omega:t\le |X_i(\omega)|\}$. A point belongs to the event in the conclusion exactly when it belongs to at least one $A_i$. Thus that event is $\bigcup_{i\in\mathrm{Fin}(d)} A_i$.

Mathlib's finite union bound for real-valued measures, `measureReal_iUnion_fintype_le`, applies to this finite family of sets under the finite measure $\mu$. Finiteness follows from $\mu(\Omega)=1$. The bound follows from subadditivity of outer measure on arbitrary sets. It gives
$$
\mu_{\mathbb R}\left(\bigcup_{i\in\mathrm{Fin}(d)} A_i\right)
\le \sum_{i\in\mathrm{Fin}(d)} \mu_{\mathbb R}(A_i).
$$
The hypothesis gives $\mu_{\mathbb R}(A_i)\le B$ for each index. Summing these inequalities bounds the right-hand side by $\sum_{i\in\mathrm{Fin}(d)}B$. This is $dB$ because $\mathrm{Fin}(d)$ has $d$ elements. The constant sum is $0$ when $d=0$, so the same argument includes the empty family.

## Lean statements

- `OMA.S_mo_252607.main` states the coordinate tail bound for a probability measure, a finite family of real-valued functions, and real parameters $t$ and $B$. [Lean statement](statement.lean)
- `OMA.solution` proves that exact statement by identifying the event with a finite union, applying `measureReal_iUnion_fintype_le`, and using `Finset.sum_le_sum` to sum the coordinate bounds. The constant sum simplifies using the cardinality of `Fin d` and `nsmul_eq_mul`. [Lean proof](proof.lean)
