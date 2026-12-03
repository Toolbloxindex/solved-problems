# A positive endpoint entry in the squared Laplacian of a three-vertex path

## Source and exact scope

The MathOverflow problem concerns graph maps defined by applying an operation on symmetric matrices to a graph Laplacian. The supplied LeftToSolve API text discusses graphs with weighted vertices and edges and gives matrix polynomials as an example. The catalogue credits Jake for the problem. [Maps between graphs defined through Laplacian operations](https://mathoverflow.net/questions/218665)

The statement submitted by @Genbox comes from the upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`.

Use the combinatorial Laplacian $L=D-W$, where $W$ is the symmetric matrix of nonnegative edge weights and $D$ is the diagonal matrix of weighted degrees. A missing edge has weight zero. For the path $0$–$1$–$2$, let $a$ be the weight of $0$–$1$ and $b$ the weight of $1$–$2$. The weighted degrees are $a$, $a+b$, and $b$, so the Laplacian is

$$
L(a,b)=
\begin{pmatrix}
a & -a & 0 \\
-a & a+b & -b \\
0 & -b & b
\end{pmatrix}.
$$

For any positive real edge weights on this path, multiplying its Laplacian by itself gives a positive entry between the endpoints, equal to the product of the two weights. The entries across each row of the original Laplacian cancel. This is a supporting result for the source problem because the positive entry gives an obstruction to defining a graph map by squaring under the stated convention.

**Theorem.** For all $a,b\in\mathbb R$ with $a>0$ and $b>0$, the squared matrix satisfies

$$
\bigl(L(a,b)^2\bigr)_{02}=ab
\qquad\text{and}\qquad
\bigl(L(a,b)^2\bigr)_{02}>0.
$$

For the same $a,b$, the original matrix satisfies $\sum_{j=0}^{2} L(a,b)_{ij}=0$ for every $i\in\{0,1,2\}$.

## Proof

Let $a,b$ be positive real numbers and write $L=L(a,b)$. By matrix multiplication, the entry in row $0$ and column $2$ is the dot product of $(a,-a,0)$ and $(0,-b,b)$. Expanding over the three intermediate indices, as in Lean, gives

$$
(L^2)_{02}
=\sum_{k=0}^{2} L_{0k}L_{k2}
=a\cdot 0+(-a)(-b)+0\cdot b
=ab.
$$

The two positivity hypotheses imply $ab>0$.

For the row sums, Lean enumerates exactly the indices $i\in\{0,1,2\}$ and expands each sum over $j\in\{0,1,2\}$. Simplification and ring normalization establish the three identities with $a$ and $b$ kept symbolic.

$$
\begin{aligned}
\sum_{j=0}^{2}L_{0j}&=a-a+0=0,\\
\sum_{j=0}^{2}L_{1j}&=-a+(a+b)-b=0,\\
\sum_{j=0}^{2}L_{2j}&=0-b+b=0.
\end{aligned}
$$

To see the obstruction, take $a=b=1$. The path has two unit-weight edges, and the theorem gives $(L^2)_{02}=1$. Squaring is an operation on real symmetric matrices since $(L^2)^{\mathsf T}=(L^{\mathsf T})^2=L^2$ for symmetric $L$. Every off-diagonal entry of a combinatorial Laplacian with nonnegative edge weights is $-W_{ij}\le 0$ because $D$ is diagonal. Thus $L^2$ for this path violates the required sign condition.

## Lean statements

- `OMA.S_mo_218665.L` defines the path matrix over the reals with row and column indices in `Fin 3`.
- `OMA.S_mo_218665.main` states the entry identity, its strict positivity, and the vanishing of every row sum of the original matrix for positive real weights. [Lean statement](statement.lean)
- `OMA.solution` proves that exact claim. It uses `Matrix.mul_apply` and `Fin.sum_univ_three` to expand the product entry, `mul_pos` for positivity, and `fin_cases`, simplification, and `ring` for the row sums. [Lean proof](proof.lean)
