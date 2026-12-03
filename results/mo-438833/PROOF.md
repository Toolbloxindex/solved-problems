# An exact operation count for a dense Arnoldi cost model

## Source and exact scope

The source problem asks for the time and space complexity of finding $k$ eigenvalues of an $N\times N$ matrix by the iterative Arnoldi algorithm. It also asks for a literature reference for the time estimate $O(kN^2+Nk^2)$. The catalogue credits `skdys` for the source problem. [MathOverflow problem 438833](https://mathoverflow.net/questions/438833)

The Lean statement comes from the `formal-conjectures` repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`, with the credit “statement submitted by @Genbox”. The cost model charges $N^2$ for a dense matrix-vector product and $2Ni$ for orthogonalization against $i$ vectors at iteration $i$, starting at $i=0$.

For any nonnegative matrix size and iteration count, the total is the iteration count times the square of the matrix size, plus the matrix size times the product of the iteration count and one less than that count. This supports the form of the time estimate in the source problem for a prescribed number of iterations. The number of iterations needed to find the requested eigenvalues, the time and space complexity of an implementation, and a literature reference for the estimate are outside the scope of the identity.

**Theorem.** For all $N,k\in\{0,1,2,\ldots\}$, the following equality holds in the integers, with the empty sum equal to zero:

$$
\sum_{i=0}^{k-1} (N^2+2Ni) = kN^2+Nk(k-1).
$$

## Proof

Fix a nonnegative integer $N$ and induct on the number $k$ of iterations. For $k=0$, the sum has no terms, and both terms on the right contain a factor of $k$, so both sides are zero. This uses integer subtraction, so the factor $k-1$ is $-1$ in this case.

For the induction step, assume that the sum of the first $k$ charges is $kN^2+Nk(k-1)$. The range of iteration indices for $k+1$ consists of the range for $k$ together with the new index $k$. The finite-sum successor identity splits off its charge, giving

$$
\begin{aligned}
\sum_{i=0}^{k}(N^2+2Ni)
&= \sum_{i=0}^{k-1}(N^2+2Ni)+N^2+2Nk \\
&= kN^2+Nk(k-1)+N^2+2Nk \\
&= (k+1)N^2+Nk\bigl((k-1)+2\bigr) \\
&= (k+1)N^2+N(k+1)\bigl((k+1)-1\bigr).
\end{aligned}
$$

The second line uses the induction hypothesis. The last two lines use distributivity and the identities $(k-1)+2=k+1$ and $(k+1)-1=k$ in the integers. This proves the formula for $k+1$ and completes the induction.

## Lean statements

- `OMA.S_mo_438833.main` states the integer identity for every pair of natural numbers $N$ and $k$. [Lean statement](statement.lean)
- `OMA.solution` proves that exact statement by induction on $k$. In the base case `simp` evaluates the empty sum and the products by zero. In the successor case `Finset.sum_range_succ` splits off the term at $k$, the induction hypothesis replaces the shorter sum, and `Nat.cast_succ` rewrites the integer cast of the natural successor as addition of one in the integers. The `ring` tactic verifies the resulting polynomial identity by normalization. [Lean proof](proof.lean)
