# The Fredholm alternative for the weak Neumann problem

## Source and exact scope

[MathOverflow problem](https://mathoverflow.net/questions/434986) (2022).

**Theorem.** Let $\Omega$ be a bounded connected open subset of $\mathbb R^n$, $n\ge1$, with a Lipschitz graph chart at each boundary point. Suppose $\mu\in\mathbb R$ is a weak Neumann eigenvalue, so the homogeneous weak equation has a solution with nonzero $L^2(\Omega)$ class. For each real $f\in L^2(\Omega)$, the weak equation $-\Delta u=\mu u+f$ with homogeneous Neumann boundary conditions has a solution $u\in H^1(\Omega)$ exactly when $f$ is orthogonal in $L^2(\Omega)$ to every weak eigenfunction at $\mu$.

## Proof

The weak formulation asks that for every $v\in H^1$,

$$
\int \nabla u\cdot\nabla v-\mu\int uv=\int fv.
$$

Testing with an eigenfunction and using symmetry of the two left-hand forms proves necessity.

### Compactness of the inclusion

Give $H^1$ the inner product $a(u,v)=\int_\Omega\nabla u\cdot\nabla v+\int_\Omega uv$. The graph of the weak derivatives is a closed subspace of the finite product of $L^2$ spaces, because the defining integral identities pass to $L^2$ limits. Thus this inner product makes $H^1$ a Hilbert space.

The inclusion $J:H^1\to L^2$ is compact. For the checked Rellich argument, cover the closure of $\Omega$ by finitely many interior and boundary patches. Each boundary patch is small enough that shifting $x$ in its portion of $\Omega$ by $tv$ in the inward graph direction leaves a ball of radius $ct$ about $x+tv$ in $\Omega$, for a fixed $c>0$ and all sufficiently small $t>0$. This follows from the Lipschitz bound in the graph chart. Interior patches satisfy the same condition with $v=0$.

Average $u(x+w)$ against a nonnegative smooth kernel of integral one supported in the ball of radius $ct$ about $tv$. For each offset $w$ in the support, the segments $x+sw$, $0\le s\le1$, remain in $\Omega$ because the scaled offsets belong to the corresponding inward balls. The fundamental theorem of calculus and translation invariance give $\|u(\cdot+w)-u\|_{L^2(\mathrm{patch})}\le |w|\|\nabla u\|_{L^2(\Omega)}$. The bound for weak derivatives follows by interior mollification, first on compact subsets of the patch and then by exhaustion. Averaging the bound gives uniform approximation in $L^2$ on the $H^1$ unit ball as $t\downarrow0$. For fixed $t$, the averaged functions from this unit ball are uniformly bounded and equicontinuous on the closed patch by Cauchy–Schwarz and continuity of translations of the smooth kernel in $L^2$. Arzelà–Ascoli makes their restrictions precompact in $L^2$. Uniform approximation gives total boundedness on each patch, and the global squared $L^2$ norm is bounded by the sum of the patch norms squared. It follows that $J$ is compact.

### Reduction to a self-adjoint equation

Let $K=J^*J$, with adjoint taken using $a$ on $H^1$. Then $K$ is compact and self-adjoint, and the weak equation is equivalent to

$$
(I-(1+\mu)K)u=J^*f.
$$

The operator on the left has closed range. Indeed on the orthogonal complement of its kernel it is bounded below: otherwise unit vectors $u_j$ in that complement could have images tending to zero. Compactness makes $Ku_j$ converge along a subsequence. Since $u_j=(I-(1+\mu)K)u_j+(1+\mu)Ku_j$, the vectors themselves converge to a unit vector in both the kernel and its orthogonal complement. The lower bound makes the range closed, by lifting any convergent sequence of images to this complement. Self-adjointness identifies the range's orthogonal complement with the kernel. Thus its range is exactly the orthogonal complement of its kernel. The nonzero vectors in the kernel are exactly the weak eigenfunctions at $\mu$. A kernel vector of zero $L^2$ class has zero gradient by testing with itself, so it is zero in $H^1$. The pairing of $J^* f$ with an eigenfunction in the $a$-inner product is its $L^2$ pairing with $f$. The assumed orthogonality therefore puts the right-hand side in the range and yields a weak solution.

## Lean statements

- `OMA.S_mo_434986.main` states the problem. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030013/results/mo-434986/statement.lean).
- `OMA.solution` proves that statement. [Proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030013/results/mo-434986/proof.lean).
