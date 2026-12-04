# Woodbury inverse formula for real matrix updates of the form $UVB$

## Source and exact scope

The problem asks whether precomputation on fixed matrices $A$ and $B$ can make it more efficient to solve a series of systems $(A+w_iB)x_i=y_i$ with varying diagonal weights $w_i$. The catalogue credits the problem to user3469029. [Efficient Matrix Precomputation](https://mathoverflow.net/questions/310173)

The Lean statement comes from the upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6` (statement submitted by @Genbox).

For real square matrices $A$ and $B$ of the same size, factor the update as $UVB$, with $U$ having $k$ columns and $V$ having $k$ rows. If $A$ and the $k\times k$ matrix $I_k+VBA^{-1}U$ are both invertible, the updated matrix is invertible. Its inverse is obtained by subtracting a correction from the original inverse, using the inverse of that $k\times k$ matrix.

This is a supporting result for the source problem. A diagonal weight $w$ with $k$ nonzero entries can be written as $UV$ by taking the columns of $U$ to be $w_{jj}e_j$ and the corresponding rows of $V$ to be $e_j^{\mathsf T}$ for the nonzero positions $j$, where $e_j$ are the standard coordinate vectors. With $A^{-1}$ computed once, the inverse identity reduces the additional inversion for each such weight to size $k$ whenever both invertibility hypotheses hold. The contribution to the source problem is this algebraic reduction, with a smaller additional inversion when $k<n$.

Here $I_m$ denotes the identity matrix of size $m$. In Lean, the unit conditions mean ordinary matrix invertibility, and the total matrix inverse agrees with the ordinary inverse on units.

**Theorem.** For all nonnegative integers $n,k$, all $A,B\in\mathbb R^{n\times n}$, and all $U\in\mathbb R^{n\times k}$ and $V\in\mathbb R^{k\times n}$, assume that $A$ and $I_k+VBA^{-1}U$ are invertible. Then
$$
(A+UVB)^{-1}
=
A^{-1}-A^{-1}U(I_k+VBA^{-1}U)^{-1}VBA^{-1}.
$$

## Proof

The checked proof applies Mathlib's Woodbury identity. For invertible square matrices $A$ and $C$ of sizes $n$ and $k$, respectively, let $U$ be $n\times k$ and $D$ be $k\times n$. If $S=C^{-1}+DA^{-1}U$ is invertible, the identity gives
$$
(A+UCD)^{-1}=A^{-1}-A^{-1}US^{-1}DA^{-1}.
$$
The cancellation behind this identity follows by setting $M=A+UCD$. Then
$$
MA^{-1}=I_n+UCDA^{-1},
qquad
MA^{-1}U=U+UCDA^{-1}U=UCS.
$$
Thus multiplying the proposed inverse on the left by $M$ gives
$$
I_n+UCDA^{-1}-UCSS^{-1}DA^{-1}=I_n.
$$
A square matrix with a right inverse is surjective as a linear map on a finite-dimensional space of the same dimension, hence invertible, and the right inverse is its inverse.

In the identity take $C=I_k$ and $D=VB$. The hypothesis on $A$ supplies the first invertibility condition, and $C$ is invertible with $C^{-1}=I_k$. By associativity the middle matrix is $I_k+VBA^{-1}U$, so its invertibility is exactly the other hypothesis. Removing the identity factor and reassociating the products gives $UCD=UVB$ and yields the asserted formula.

## Lean statements

- `OMA.S_mo_310173.main` states the inverse formula for all sizes and real matrices of the specified shapes under the two unit hypotheses. [Lean statement](statement.lean)
- `OMA.solution` proves that same statement by substituting the identity matrix and $VB$ into the imported lemma `Matrix.add_mul_mul_inv_eq_sub`, which states the Woodbury identity used above. [Lean proof](proof.lean)
