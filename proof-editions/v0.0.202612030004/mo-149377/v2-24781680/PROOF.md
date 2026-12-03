# A simple compact-operator algebra with the K-groups of the complex numbers and a faithful action of the homeomorphisms of even-dimensional real space

## Source and exact scope

[Ulrich Pennig's MathOverflow problem (2013)](https://mathoverflow.net/questions/149377) asks for a simple complex $C^*$-algebra with the K-theory of $\mathbb C$ whose automorphism group contains the homeomorphism group of $\mathbb R^{2n}$. The audited statement allows nonunital algebras. Simplicity means nonzero with no proper nonzero norm-closed two-sided ideal. The group homomorphism is an abstract group injection, with no topology imposed on the automorphism group in that claim. The introductory problem about a functorial construction on arbitrary commutative $C^*$-algebras is outside this theorem.

Write $K_d(A)$ for the formal presentation, for $d=0,1$. Its generators are finite matrices over the forced complex unitization $A^+$, idempotent for $d=0$ and invertible for $d=1$. Norm-continuous paths identify generators of fixed matrix size, block sum gives addition, and the classes of matrices from the scalar inclusion are killed.

**Theorem.** For every natural $n$ there exists a simple complex $C^*$-algebra $A$ with additive isomorphisms $K_d(A)\cong K_d(\mathbb C)$ for $d=0,1$, and an injective homomorphism $\operatorname{Homeo}(\mathbb R^{2n})\to\operatorname{Aut}_{\mathbb C,*}(A)$.

## Proof outline

The complete argument, including the perturbation and matrix calculations underlying the two K-groups, is in the checked Lean proof.

### The simple algebra and the action

Set $X=\mathbb R^{2n}$, $H=\ell^2(X)$ and $A$ equal to the norm closure of the finite-rank operators on $H$. A nonzero ideal contains a nonzero operator $a$. Choose vectors $u,v$ with $\langle v,au\rangle\ne0$. Multiplying $a$ on the left and right by rank-one operators then produces a nonzero multiple of any prescribed rank-one operator. The ideal contains all finite-rank operators by linearity and all of $A$ by closedness. The algebra is nonzero since $H$ has a coordinate vector even for $n=0$.

For a permutation $h$ of $X$, the unitary $U_h$ sends the basis vector at $x$ to that at $h(x)$. Conjugation by $U_h$ takes rank-one operators to rank-one operators and thus gives a star automorphism of $A$. Conjugations compose in the prescribed order, and their effect on the rank-one coordinate projection at $x$ identifies $h(x)$. The resulting permutation action is faithful, so its restriction to homeomorphisms is faithful.

### The groups in degree one

Every finite set of finite-rank entries is supported in a common finite-dimensional corner: take the span of the source and range vectors of all rank-one summands. Adding scalars and passing to a matrix algebra over its unitization gives a finite-dimensional algebra containing any matrix with finite-rank nonscalar entries. These matrices are norm-dense in each matrix algebra over $A^+$, and have finite spectrum there. An invertible such matrix $a$ can be joined to the identity by $1+z(a-1)$, with $z$ following a path from $0$ to $1$ in the complex plane avoiding the finitely many $z$ for which $-1/z$ is in the spectrum of $a-1$. Any invertible matrix is close to an invertible matrix of this kind inside an open ball of invertibles. Joining them by the line segment in that ball proves that every invertible generator is homotopic to a scalar identity, whose class is zero. For $\mathbb C^+$ the matrix algebras are already finite-dimensional, giving the same argument. Lean handles the two allowed degrees by checking that the finite two-element degree index is zero or one.

### Degree zero and the relative trace

The checked approximation lemma joins any idempotent to one with finite-rank nonscalar entries. It starts with a close matrix in a finite-dimensional corner and corrects its idempotent defect by iterating $b\mapsto3b^2-2b^3$. For sufficiently small initial defect the error decreases quadratically and the successive displacements are summable. The limit lies in the same closed corner. Close idempotents $p,q$ are joined by conjugation through invertibles near the identity, using the intertwiner $qp+(1-q)(1-p)$.

For an idempotent in a corner supported on $V\subset H$, the finite algebra splits into the scalar matrix given by the unitization projection and the operator matrix obtained by acting on $V$. The scalar matrix is a separate component even if $V=H$. If these idempotents have ranks $r$ and $s$ respectively, the relative trace is $s-\dim(V)r$, the sum of traces of the finite-rank parts of the diagonal entries. The latter description makes it independent of the chosen corner and additive under block sum. Sufficiently close finite-rank idempotents have equal relative trace: put both in a common corner, conjugate by the close-idempotent intertwiner there, and use trace invariance in both matrix factors. The resulting locally constant invariant extends from the dense finite-rank idempotents, so it is constant along paths. It vanishes on scalar matrices.

Within a common corner, equal scalar trace and equal relative trace give equal ranks in both factors. Idempotents of the same rank over $\mathbb C$ are conjugate by choosing bases of their images and kernels. Each finite-dimensional invertible intertwiner can be joined to the identity by the degree-one path argument, so the two idempotents are joined. If the relative trace of a representative $q$ is $b-a$ for nonnegative integers $a,b$, add $a$ copies of a rank-one projection and $b$ zero blocks to $q$. Compare with its scalar part plus $a$ zero blocks and $b$ copies of that rank-one projection. Both larger matrices have equal scalar and relative trace, so their classes coincide. Since scalar and zero blocks are killed, the class of $q$ is $(b-a)$ times the rank-one class. This generator has relative trace one, giving $K_0(A)\cong\mathbb Z$.

For the scalar algebra, use $\mathbb C^+\cong\mathbb C\times\mathbb C$ by $(\lambda,a)\mapsto(\lambda,\lambda+a)$. The difference of the two matrix ranks now plays the same role as the relative trace. The same block comparison gives a single generator of index one, and hence $K_0(\mathbb C)\cong\mathbb Z$. The two degree-wise computations give the asserted isomorphisms.

## Lean statements

`OMA.S_mo_149377.main` states simplicity, the two K-group isomorphisms, and the group embedding. `S66Compact.simple` and `S66Compact.homeo_embedding` establish the algebra and action. `S66Compact.compactKZeroCyclic` and `S66Compact.compactKOneSubsingleton` compute the compact-operator groups, with `S66KTheory.scalarKZeroCyclic` and `S66KTheory.scalarKOneSubsingleton` giving the scalar comparison. `OMA.solution` combines the conclusions. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030020/results/mo-149377/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030020/results/mo-149377/proof.lean)
