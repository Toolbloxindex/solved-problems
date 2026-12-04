# An invertible matrix over a reduced Noetherian commutative local ring complete at its maximal ideal is diagonalizable if it is triangularizable modulo every height-one prime and its residue is similar over the residue field to an upper triangular matrix with pairwise distinct diagonal entries

## Source and exact scope

The MathOverflow problem starts with a reduced Noetherian complete local algebra over the ring of integers of a finite extension of $\mathbb Q_p$. It assumes that an invertible matrix is triangularizable modulo every height-one prime and asks for conditions on the matrix, preferably on its reduction modulo the maximal ideal, that ensure triangularizability over the algebra. The catalogue credits Przemysław Chojecki for the problem. [MathOverflow problem 132400](https://mathoverflow.net/questions/132400)

The Lean statement comes from upstream repository commit `e74442e67de5bc7e672773b61b263c0303e3edb6` (statement credited to @marcusbuffett). It applies to commutative local rings complete for the maximal ideal, with no coefficient algebra structure required. For a ring $R$ with maximal ideal $\mathfrak m$, write $k=R/\mathfrak m$ and $\rho:R\to k$ for the residue map. Matrix reduction applies the quotient map entrywise. A matrix over a ring is triangularizable if conjugation by an invertible matrix over that ring makes it upper triangular.

For an invertible matrix of any size over a reduced Noetherian commutative local ring complete at its maximal ideal, the theorem gives a basis over the ring in which the matrix acts diagonally. The reductions modulo all height-one primes must be triangularizable over their quotient rings, and over the residue field there must be a basis in which the reduction at the maximal ideal is upper triangular without any repeated diagonal entry. This gives a sufficient condition on the residue matrix for triangularizability over the algebras in the problem.

**Theorem.** Let $R$ be any reduced Noetherian commutative local ring complete with respect to its maximal ideal $\mathfrak m$. For every nonnegative integer $n$ and every $M\in\mathrm{GL}_n(R)$, suppose that for each prime ideal $\mathfrak p\subset R$ of height one, the image of $M$ in $\mathrm{Mat}_n(R/\mathfrak p)$ is triangularizable over $R/\mathfrak p$. Suppose also that there are $P\in\mathrm{GL}_n(k)$ and an upper triangular $U\in\mathrm{Mat}_n(k)$ with pairwise distinct diagonal entries such that $\rho(M)=PUP^{-1}$. Then there exist $Q\in\mathrm{GL}_n(R)$ and $r=(r_1,\ldots,r_n)\in R^n$ such that
$$
M=Q\operatorname{diag}(r)Q^{-1}.
$$
For $n=0$, the matrices and the tuple have empty index sets, with the usual empty-product convention.

## Proof

### Lifting a simple root

For any ring homomorphism $\phi:R\to S$ of commutative rings and any $f\in R[X]$, write $\phi(f)$ for coefficientwise application of $\phi$. Then
$$
\phi(f)(\phi(x))=\phi(f(x)).
$$
This follows by applying $\phi$ to the sum of monomials defining $f(x)$. Coefficientwise mapping also commutes with formal differentiation, because the coefficient of $X^{j-1}$ in the derivative is $j$ times the original coefficient of $X^j$.

Suppose $a\in k$ satisfies $\rho(f)(a)=0$ and $\rho(f)'(a)\ne 0$. The constant and linear coefficients of $f(x+X)$ are $f(x)$ and $f'(x)$ by the binomial formula applied to each monomial. Subtracting $f(x)+f'(x)X$ therefore gives a multiple of $X^2$. Lean applies the coefficient criterion for divisibility by $X^2$ and checks both degrees $j\in\{0,1\}$. In each degree the coefficient of the difference vanishes identically for arbitrary $f$ and $x$, by the corresponding Taylor coefficient identity. Evaluating at $X=t$ gives, for some $c\in R$,
$$
f(x+t)=f(x)+f'(x)t+t^2c.
$$

Choose a lift $s_0$ of $a$. Since $\rho(f)(a)=0$, we have $f(s_0)\in\mathfrak m$. Given $s_j$ with residue $a$ and $f(s_j)\in\mathfrak m^{j+1}$, the residue of $f'(s_j)$ is $\rho(f)'(a)\ne 0$. An element of a local ring is a unit if its residue is nonzero, since the nonunits form the maximal ideal. Thus we can set
$$
t=-f(s_j)f'(s_j)^{-1},\qquad s_{j+1}=s_j+t.
$$
Here $t\in\mathfrak m^{j+1}\subseteq\mathfrak m$, so the residue stays equal to $a$. The correction cancels the constant and linear terms in the expansion, and $t^2c\in\mathfrak m^{2(j+1)}\subseteq\mathfrak m^{j+2}$. This gives the next approximation.

For $m\le n$, summing successive differences gives $s_m-s_n\in\mathfrak m^m$, since $s_j-s_{j+1}\in\mathfrak m^{j+1}$ for $j\ge m$. Adic completeness supplies $b\in R$ with $s_n-b\in\mathfrak m^n$ for every $n$. Taking $n=1$ gives $\rho(b)=a$. In $R/\mathfrak m^n$, polynomial evaluation at $b$ agrees with evaluation at $s_n$, and $f(s_n)$ vanishes there because it belongs to $\mathfrak m^{n+1}$. Hence $f(b)\in\mathfrak m^n$ for all $n$, and adic separatedness, also part of the completeness hypothesis, gives $f(b)=0$.

### Lifting the conjugation and constructing eigenvectors

A matrix over $R$ whose residue has nonzero determinant is invertible. The determinant commutes with entrywise reduction by its permutation formula, so the determinant of the original matrix has nonzero residue and is a unit. The determinant criterion for invertibility over a commutative ring then applies.

Lift the entries of $P$ to a matrix $B$ over $R$. Since $P$ is invertible, its determinant is nonzero in $k$, and the criterion just proved makes $B$ invertible. Reduction preserves products and the identity, so $\rho(B^{-1})=P^{-1}$. Set $A=B^{-1}MB$. The residue similarity hypothesis gives $\rho(A)=U$.

Write $u_i=U_{ii}$ and $f(X)=\det(XI-A)$. The characteristic polynomial commutes with reduction by the determinant formula. For an upper triangular matrix the determinant is the product of its diagonal entries, since the identity permutation is the only one that can contribute a nonzero term. Applied to $XI-U$, this gives
$$
\rho(f)(X)=\prod_j(X-u_j)=(X-u_i)\bar g_i(X),
\qquad
\bar g_i(X)=\prod_{j\ne i}(X-u_j).
$$
Thus $u_i$ is a root, and the product rule gives $\rho(f)'(u_i)=\bar g_i(u_i)=\prod_{j\ne i}(u_i-u_j)$. This product is nonzero in the field $k$ by the distinctness hypothesis. The simple-root argument produces $r_i\in R$ with $\rho(r_i)=u_i$ and $f(r_i)=0$.

The factor theorem over a commutative ring gives $f=(X-r_i)g_i$ for some $g_i\in R[X]$. Indeed, division by the monic polynomial $X-r_i$ has constant remainder $f(r_i)=0$. Reducing the factorization gives $(X-u_i)\rho(g_i)=(X-u_i)\bar g_i$. We can cancel the nonzero factor $X-u_i$ in the domain $k[X]$, so $\rho(g_i)=\bar g_i$.

Evaluate at $A$, interpreting scalar coefficients as scalar matrices. The Cayley–Hamilton theorem gives $f(A)=0$, and multiplicativity of polynomial evaluation gives
$$
(A-r_i I)g_i(A)=0.
$$
Form $V$ by taking its $i$-th column to be the $i$-th column of $g_i(A)$. The displayed identity says that multiplication by $A$ scales this column by $r_i$. Therefore $AV=V\operatorname{diag}(r)$.

### Invertibility of the eigenvector matrix

Matrix polynomial evaluation commutes with reduction. Entrywise reduction preserves matrix sums and products and sends each scalar matrix $cI$ to $\rho(c)I$. Consequently, the $i$-th column of $\rho(V)$ is the $i$-th column of
$$
\bar g_i(U)=\prod_{j\ne i}(U-u_jI).
$$
Each factor is upper triangular. The product of two upper triangular matrices is upper triangular, since a nonzero summand in entry $(a,b)$ requires an intermediate index $\ell$ with $a\le \ell\le b$. In a diagonal entry only $\ell=a=b$ can contribute, so the diagonal entries multiply. It follows that $\rho(V)$ is upper triangular and its $i$-th diagonal entry is $\bar g_i(u_i)$, which is nonzero. Its determinant is therefore nonzero, and the determinant criterion over $R$ makes $V$ invertible. For $n=0$ the determinant of the empty matrix is the empty product $1$.

Now $A=V\operatorname{diag}(r)V^{-1}$, so $Q=BV$ gives the claimed equality for $M$. The argument uses the maximal-ideal-adic completeness and the residue similarity hypothesis. Reducedness, Noetherianity, invertibility of $M$, and the height-one reduction hypothesis are retained in the theorem statement and are unused in the proof.

## Lean statements

- `OMA.S_mo_132400.Triangularizable` defines triangularizability by the existence of an invertible matrix whose conjugation makes a matrix upper triangular.
- `OMA.S_mo_132400.main` declares the theorem above. `OMA.solution` has that type and supplies the proof by lifting the residue change of basis and applying the diagonalization result.
- `OMA.Mo132400.unit_of_residue`, `OMA.Mo132400.eval_residue`, and `OMA.Mo132400.eval_add_remainder` give the unit criterion, compatibility of scalar polynomial evaluation with a ring homomorphism, and the first-order expansion. `OMA.Mo132400.lift_root` uses them to lift a simple root from the residue field.
- `OMA.Mo132400.map_aeval_matrix` gives compatibility of matrix polynomial evaluation with entrywise application of a ring homomorphism. `OMA.Mo132400.upper_mul_apply_diag` computes diagonal entries of an upper triangular product, and `OMA.Mo132400.aeval_prod_upper` gives upper triangularity and the diagonal formula for products of the factors used in the proof.
- `OMA.Mo132400.matrix_unit_of_residue` gives the matrix invertibility criterion. `OMA.Mo132400.diagonalize` proves diagonalizability when the residue matrix itself is upper triangular with pairwise distinct diagonal entries.

[Lean statement](statement.lean) · [Lean proof](proof.lean)

## References

[Source problem](<https://mathoverflow.net/questions/132400>) — Przemyslaw Chojecki  
Formal statement — credited to @marcusbuffett
