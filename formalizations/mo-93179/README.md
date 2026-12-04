# Can we find arbitrarily many elements of SU(2) generating a good copy of MAX(ℓ₁ⁿ) inside VN(SU(2)): formal statement

[Source problem](https://mathoverflow.net/questions/93179) (2012)

Does there exist $c\in (0,1]$ such that, for any $n$, there exist $g_1,\dots, g_n\in \SU(2)$ satisfying $$ \inf_{k\geq 1} \inf \left\{ {\left\Vert \sum_{i=1}^n a_i \otimes \lambda(g_i) \right\Vert}_{M_k\otimes\VN(\SU(2))} : a_1,\dots, a_n \in \U(k)\right\} \geq cn, $$ where the norm on $M_k\otimes\VN(\SU(2))$ is the usual (spatial) one?

## What the formal statement says

There is a single real constant $0<c\le1$ such that for every natural number $n$ there is a tuple $(g_i)_{i=1}^n$ in $\mathrm{SU}(2)$ for which $\|\sum_{i=1}^n a_i\otimes\lambda(g_i)\|_{\mathrm{spatial}}\ge cn$ for every positive integer $k$ and every tuple $a_i\in\mathrm U(k)$, where $\lambda$ is the left regular representation. The conclusion is limited to this norm bound, with the spatial norm expressed as the supremum of the operator norms of $\sum_i a_i\otimes\rho(g_i)$ over all continuous finite-dimensional unitary representations $\rho$ of $\mathrm{SU}(2)$.

## Scope notes

The constant and norms are real, and the matrices are complex. Tuple length n is natural, the n indices starting at zero indexes the tuple, and ℕ+ indexes positive matrix sizes. the special unitary group and the unitary group give SU(2) and the unitary groups. The left regular representation acts on complex L² for normalized Haar measure, and VN(SU(2)) is the von Neumann algebra it generates. Representations are group homomorphisms into unitary matrices, continuous in the usual finite-dimensional matrix topology. By Peter–Weyl, the spatial norm for the left regular representation is the supremum of the block operator norms over the continuous finite-dimensional unitary representations of SU(2). The blocks use the Kronecker product and the Euclidean operator norm from the matrix operator norm for the Euclidean vector norm. The two infima range over the positive coefficient matrix sizes and the unitary coefficient tuples of each size.

The following material from the source is outside the formal statement. The suggested equivalence to the title, the probabilistic speculation, the cb-Helson motivation, the two comparison results, and the exactness discussion and update.

## Status

LeftToSolve PR · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174171)

## Verification

Accepted by the official LeftToSolve checker at pin `729ec0329c72abbb63fde811255498a4f044705a`. The [Lean statement](statement.lean) has SHA-256 `8e15268a517806b22d1a364d4182192bdea2f98390fdb20cd5e38755ebab1bc6`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-93179)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
