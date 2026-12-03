# The scalar form of real skew-symmetric $2\times 2$ matrices and connectedness of the open half-lines

## Source and exact scope

The MathOverflow problem asks for the homotopy type of $\mathrm{GL}(2n,\mathbb R)/\mathrm{Sp}(2n)$, the space it identifies with symplectic structures on $\mathbb R^{2n}$. The catalogue credits Akerbeltz for the problem. [MathOverflow problem](https://mathoverflow.net/questions/438471)

The Lean statement comes from upstream commit `7f5e0bbdd1037c502ba75c1568f45719830447b6` (statement submitted by @Genbox). The matrix indices are $0$ and $1$, and the fixed matrix is $J=\begin{pmatrix}0&1\\-1&0\end{pmatrix}$. The real line has its usual topology.

The upper-right entry of a real skew-symmetric $2\times 2$ matrix determines the whole matrix and gives its determinant by squaring. The nonzero scalar parameters split by sign into two connected rays. A real alternating form in dimension two is represented by a skew-symmetric matrix, and the determinant formula says that such a form is nondegenerate exactly when its parameter is nonzero. This is a supporting result for the dimension-two setting of the problem. The topology and homotopy type of the quotient lie outside the theorem’s scope, including for $n=1$.

**Theorem.** For every real $2\times 2$ matrix $A$ with $A^{\mathsf T}=-A$, there exists $t\in\mathbb R$ such that $A=tJ$ and $\det A=t^2$. Both $(0,\infty)$ and $(-\infty,0)$ are connected subsets of $\mathbb R$, and

$$
(0,\infty)\cup(-\infty,0)=\{t\in\mathbb R\mid t\ne 0\}.
$$

## Proof

Let $A$ be a real $2\times 2$ matrix with $A^{\mathsf T}=-A$. The diagonal entries satisfy $A_{00}=-A_{00}$ and $A_{11}=-A_{11}$, so both vanish. Taking the $(0,1)$ entry of the transpose equation gives $A_{10}=-A_{01}$.

Set $t=A_{01}$. Lean checks the entrywise equality $A=tJ$ for every $(i,j)\in\{0,1\}\times\{0,1\}$. Both matrices have zero diagonal entries, upper-right entry $t$, and lower-left entry $-t$. The two-by-two determinant formula gives

$$
\det A=A_{00}A_{11}-A_{01}A_{10}=0\cdot 0-t(-t)=t^2.
$$

Lean applies Mathlib’s connectedness lemmas for open rays with endpoint $0$ in $\mathbb R$. In the usual real topology, both rays are nonempty, containing $1$ and $-1$ respectively. The line segment between any two points in either ray stays in that ray, so each ray is path connected and hence connected.

For the set equality, membership in the union means $0<t$ or $t<0$, and either inequality implies $t\ne 0$. Conversely, if $t\ne 0$, trichotomy gives $t<0$ or $0<t$. The union therefore consists exactly of the nonzero real numbers.

## Lean statements

- `OMA.S_mo_438471.Mat` is the type of real matrices indexed by $0,1$ in each coordinate, and `OMA.S_mo_438471.J` is the fixed matrix displayed above.
- `OMA.S_mo_438471.main` states the matrix and determinant assertion, connectedness of each open half-line, and their union identity. [Lean statement](statement.lean)
- `OMA.solution` proves the type of `OMA.S_mo_438471.main`. It uses `Matrix.det_fin_two` for the determinant and `isConnected_Ioi` and `isConnected_Iio` for the two real rays. [Lean proof](proof.lean)
