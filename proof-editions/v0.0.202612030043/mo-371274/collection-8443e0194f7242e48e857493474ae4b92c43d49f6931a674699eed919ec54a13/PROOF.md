# An exact identity for projecting a matrix onto its perturbed column space

## Source and exact scope

The source problem asks how a small-variance Gaussian perturbation $W$ changes the column-space projection of a Gaussian matrix $X$. It singles out the projection of the original columns onto the column space of $X+W$ and asks for references and high-dimensional concentration results. The catalogue credits Longti for the source problem. [MathOverflow problem 371274](https://mathoverflow.net/questions/371274)

The statement submitted by @Genbox appears in the upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`.

For two real matrices of any common finite size, assume a left inverse of the Gram matrix of their sum is given. Projecting the original columns onto the perturbed column space gives the perturbed columns with the projected noise subtracted. This deterministic identity is a supporting result for the source problem. It takes the left inverse as a hypothesis. The source problem’s questions about the size of the change and high-dimensional concentration require separate estimates.

**Theorem.** For all $m,n\in\mathbb{N}$, all $X,W\in\mathbb{R}^{m\times n}$, and all $B\in\mathbb{R}^{n\times n}$, put $Y=X+W$ and write $Y^{\mathsf T}$ for its transpose. If $B(Y^{\mathsf T}Y)=I_n$, where $I_n$ is the $n\times n$ identity matrix, then

$$
(YBY^{\mathsf T})X=Y-(YBY^{\mathsf T})W.
$$

## Proof

Let $P=YBY^{\mathsf T}$, an $m\times m$ matrix. Matrix multiplication is associative for these compatible sizes. Using the left-inverse hypothesis and the right identity law gives

$$
PY=(YBY^{\mathsf T})Y=Y\bigl(B(Y^{\mathsf T}Y)\bigr)=YI_n=Y.
$$

Since $Y=X+W$, distributivity gives $PX+PW=P(X+W)=Y$. The matrices $PX$, $PW$, and $Y$ are all $m\times n$, so subtraction in their additive group gives $PX=Y-PW$, as claimed.

A square matrix with a left inverse is invertible, so the hypothesis gives $B=(Y^{\mathsf T}Y)^{-1}$. Thus $P$ is the projection matrix in the source problem, and the $j$th column of the identity reads $Px_j=x_j+w_j-Pw_j$, where $x_j$ and $w_j$ are the $j$th columns of $X$ and $W$.

## Lean statements

- `OMA.S_mo_371274.main` states the matrix identity for all natural dimensions and real matrices of the indicated sizes under the left-inverse hypothesis. [Lean statement](statement.lean)
- `OMA.solution` proves the identity by reassociating the matrix product, applying the left-inverse and identity laws, distributing over addition, and rearranging the resulting sum. [Lean proof](proof.lean)
