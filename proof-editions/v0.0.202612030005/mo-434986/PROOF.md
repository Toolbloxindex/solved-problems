# The Fredholm alternative for the weak Neumann problem

On a bounded Lipschitz domain, the weak equation $-\Delta u=\mu u+f$ with homogeneous Neumann boundary conditions has a solution in $H^1$ exactly when $f\in L^2$ is orthogonal to the Neumann eigenspace for $\mu$. The official LeftToSolve checker verified the argument in Lean 4. [Original MathOverflow problem](https://mathoverflow.net/questions/434986)

The weak formulation asks that for every $v\in H^1$,

$$
\int \nabla u\cdot\nabla v-\mu\int uv=\int fv.
$$

Testing with an eigenfunction and using symmetry of the two left-hand forms proves necessity. For sufficiency, give $H^1$ the inner product $a(u,v)=\int\nabla u\cdot\nabla v+\int uv$. The inclusion $J:H^1\to L^2$ is compact by the Rellich theorem on bounded Lipschitz domains. Let $K=J^*J$, using $a$ on $H^1$. Then $K$ is compact and self-adjoint, and the weak equation is equivalent to

$$
(I-(1+\mu)K)u=J^*f.
$$

The operator on the left has closed range. Indeed on the orthogonal complement of its kernel it is bounded below: otherwise unit vectors in that complement with images tending to zero would have a convergent subsequence by compactness of $K$, and their limit would be a unit vector in the kernel and its orthogonal complement. Self-adjointness identifies the range's orthogonal complement with the kernel. Thus its range is exactly the orthogonal complement of its kernel. The kernel is the weak eigenspace at $\mu$, and the pairing of $J^* f$ with an eigenfunction in the $a$-inner product is its $L^2$ pairing with $f$. The assumed orthogonality therefore puts the right-hand side in the range and yields a weak solution.
