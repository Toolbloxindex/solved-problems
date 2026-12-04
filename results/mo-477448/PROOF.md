# Closed polynomial embeddings into real upper unitriangular matrices for nilpotent groups with polynomial multiplication and inversion on real affine space

## Source and exact scope

In 2024, Dmitri Scheglov asked whether a nilpotent algebraic group carried by $\mathbb R^n$ embeds in a real upper unitriangular matrix group, and whether such an embedding can be found by an explicit algorithm from the group law. [MathOverflow problem](https://mathoverflow.net/questions/477448)

On 23 August 2024, a comment answered the existence question affirmatively by identifying the group as unipotent. For real algebraic groups, unipotence gives a closed algebraic embedding into an upper unitriangular group. A later comment that day addressed polynomiality by stating that continuous homomorphisms between nilpotent groups with polynomial group laws on real affine spaces are polynomial. [Existence comment](https://mathoverflow.net/questions/477448#comment1241936_477448) · [Polynomiality comment](https://mathoverflow.net/questions/477448#comment1241965_477448)

Statement from LeftToSolve's open-math-agents repository (commit ddc2d27c5f9695c4af19c9e50c9d6582c510beab).

In every dimension, including zero, a nilpotent group on real affine space with polynomial multiplication and inversion can be realized as a group of real upper unitriangular matrices of a common positive size. Polynomial formulas send each point to its matrix, and polynomial formulas in the entries recover the point. The theorem addresses only the existence part of the problem.

**Theorem.** Let $n$ be any nonnegative integer and let $G$ be any nilpotent group with underlying set $\mathbb R^n$ and identity $e$. Suppose each coordinate of $xy$ is a real polynomial in the $2n$ coordinates of $(x,y)$ and each coordinate of $x^{-1}$ is a real polynomial in the $n$ coordinates of $x$. Then there exist a positive integer $m$, real polynomials $P_{ij}$ in $n$ variables for $1\le i,j\le m$, and real polynomials $R_i$ in $m^2$ variables for $1\le i\le n$, such that $A(x)=(P_{ij}(x))_{i,j=1}^m$ satisfies
$$
\begin{aligned}
A(x)_{ij}&=0 &&\text{for all }x\in G\text{ and }i>j,\\
A(x)_{ii}&=1 &&\text{for all }x\in G\text{ and }1\le i\le m,\\
A(e)&=I_m,\\
A(xy)&=A(x)A(y) &&\text{for all }x,y\in G,\\
R_i\bigl((A(x)_{kj})_{k,j=1}^m\bigr)&=x_i &&\text{for all }x\in G\text{ and }1\le i\le n.
\end{aligned}
$$
The identity $e$ may be any point of the affine space. The recovery identities give injectivity and a polynomial inverse on the image. They also give a Zariski-closed image. With $R=(R_1,\ldots,R_n)$, every $M=A(x)$ satisfies $M=A(R(M))$, and every solution of these entrywise polynomial equations belongs to the image by taking $x=R(M)$.

## Proof

### Polynomial dependence and right translations

Call a map into a real vector space $V$ regular if it is a finite sum of terms $p(x)v$, with $p$ a scalar polynomial and $v\in V$ fixed. This is the linear span of those terms. Its values lie in the finite-dimensional span of the vectors appearing in the sum. Applying a fixed linear map to the values replaces each $v$ by its image, and multiplying by a scalar polynomial multiplies each coefficient polynomial. Substituting a map with polynomial coordinates substitutes those polynomials into each $p$. In particular, scalar-valued regular maps are scalar polynomials. By the hypotheses on the group operations, pointwise products and inverses of polynomial maps from $\mathbb R^n$ to $G$ are again polynomial maps.

Write $c_i(x)=x_i$ and put
$$
V=\operatorname{span}_{\mathbb R}\bigl(\{1\}\cup\{x\mapsto c_i(xh):1\le i\le n,\ h\in G\}\bigr).
$$
For each $i$, expand the polynomial for $c_i(xh)$ as a finite sum $\sum_{\alpha,\beta} a_{\alpha\beta}x^\alpha h^\beta$, where $\alpha,\beta$ are multi-indices. As a function of $h$ with values in the space of functions of $x$, this is regular, since each $x^\alpha$ is a fixed vector in that function space. Thus all translates for that $i$ belong to a finitely generated linear span. Taking the union of the finitely many spanning sets and adjoining $1$ puts $V$ inside a finite-dimensional space. The constant $1$ has value $1$ at $e$, so $V$ has positive dimension even for $n=0$.

Define $\rho(g)f$ by $(\rho(g)f)(x)=f(xg)$. Right translation fixes the constant and takes the generator $x\mapsto c_i(xh)$ to $x\mapsto c_i(x(gh))$ by associativity. Consequently $\rho(g)$ acts linearly on $V$. Associativity also gives $(\rho(g)\rho(h)f)(x)=f((xg)h)=f(x(gh))$, and $\rho(e)$ is the identity. Thus $\rho$ is a representation, with $\rho(g^{-1})$ the inverse of $\rho(g)$.

For each fixed generator $x\mapsto c_i(xh)$, its orbit as a function of $g$ is the regular translate family just described evaluated at $gh$. The coordinates of $gh$ are polynomial in $g$, so the orbit is regular as a map into the ambient space of functions. The constant generator has constant orbit, and finite linear combinations give the same conclusion for each $f\in V$. Choose a linear projection from the ambient function space onto $V$ along a vector-space complement. Applying it preserves regularity and fixes the orbit values, so every orbit is regular as a map into $V$ itself.

### A polynomial family in the commutant

Consider any finite-dimensional real representation $\sigma$ of $G$ on a vector space $E$ for which $x\mapsto\sigma(x)v$ is regular for each $v\in E$. The map $x\mapsto\sigma(x)$ is then regular with values in $\operatorname{End}_{\mathbb R}(E)$. Indeed, for a basis $(b_j)$ and its coordinate functionals $b_j^*$,
$$
\sigma(x)v=\sum_j b_j^*(v)\sigma(x)b_j.
$$
The map taking a vector $w$ to the endomorphism $v\mapsto b_j^*(v)w$ is linear, so each summand in the endomorphism formula is regular.

Suppose now that $E\ne 0$ and $\sigma$ is irreducible, meaning it has only the invariant subspaces $0$ and $E$. A nonzero endomorphism $D$ commuting with every $\sigma(g)$ is invertible. Its kernel is invariant since $D\sigma(g)v=\sigma(g)Dv$, and the kernel is proper since $D\ne 0$. Thus the kernel is zero and finite dimensionality makes $D$ bijective.

Let $F,H$ be regular maps from $\mathbb R^n$ to $\operatorname{End}_{\mathbb R}(E)$ with $F(x)H(x)=I_E$ everywhere. Assume $F(x)$ commutes with every $\sigma(g)$ for each $x$. To compare $F(u)$ and $F(w)$, substitute the line $x=u+t(w-u)$ into the finite polynomial sums for $F$ and $H$. This gives polynomials $P,Q$ with endomorphism coefficients and a central indeterminate. Evaluating at a real scalar times $I_E$ therefore preserves products. If two such polynomials agree at every real $t$, each matrix entry of their difference is a real polynomial with infinitely many roots. All its coefficients are zero, and the matrix entries determine the endomorphism coefficients.

It follows that $PQ=1$, and that every coefficient of $P$ commutes with every $\sigma(g)$ by comparing $P(t)\sigma(g)$ with $\sigma(g)P(t)$. Both polynomials are nonzero since $E\ne 0$. The leading coefficient of $P$ is invertible by the kernel argument. Its product with the nonzero leading coefficient of $Q$ is therefore nonzero. This is the coefficient at degree $\deg P+\deg Q$ in $PQ$, so $PQ=1$ forces both degrees to be zero. Evaluating at $t=0,1$ gives $F(u)=F(w)$. Thus $F$ is constant.

### Nilpotence forces trivial irreducible actions

Continue with a nonzero irreducible $E$. Write $Z_k$ for the upper central series, with $Z_0=\{e\}$ and $Z_{k+1}/Z_k$ the center of $G/Z_k$. We show by induction that for $a\in Z_k$, the endomorphism $\sigma(a)$ commutes with every $\sigma(g)$. For $k=0$ this holds since $\sigma(e)=I_E$. If $a\in Z_{k+1}$, the commutator $f(x)=[a,x]=axa^{-1}x^{-1}$ belongs to $Z_k$ for every $x$ by the definition of the series. Both $f(x)$ and $f(x)^{-1}$ have polynomial coordinates by the hypotheses on multiplication and inversion. Hence $F(x)=\sigma(f(x))$ and $H(x)=\sigma(f(x)^{-1})$ are regular by substitution. They satisfy $F(x)H(x)=I_E$, and the induction hypothesis says $F(x)$ commutes with the whole representation. The preceding argument makes $F$ constant. Since $f(e)=e$, it follows that $\sigma([a,x])=I_E$ for every $x$. Applying the representation to $ax=[a,x]xa$ gives the required commutation at stage $k+1$.

Nilpotence gives $Z_k=G$ for some $k$, so every $\sigma(x)$ is in the commutant. Apply the same constancy argument to $F(x)=\sigma(x)$ and $H(x)=\sigma(x^{-1})$. The inverse map has polynomial coordinates, so both maps are regular, and the representation gives their product $I_E$. Hence $\sigma(x)=\sigma(e)=I_E$ for all $x$.

### A basis with unitriangular action

In any nonzero finite-dimensional representation with regular orbits, choose a nonzero invariant subspace $S$ of least dimension. Such a choice exists because the whole space is invariant. Restriction gives a representation on $S$, and its orbits are regular by projecting the original orbit maps onto $S$ along a complement. A proper nonzero invariant subspace of $S$ would also be an invariant subspace of the original representation and would have strictly smaller dimension. Thus the restriction is irreducible, and the preceding result makes every vector of $S$ fixed. Choose a nonzero fixed vector $v$.

We obtain a unitriangular basis by induction on the dimension of the representation space $E$. The zero space has the empty basis. In positive dimension, use the fixed vector $v$ and set $W=\mathbb R v$. Let $\pi:E\to E/W$ be the quotient map. Invariance makes the quotient action well defined and gives $\pi\sigma(g)z=\overline{\sigma}(g)\pi(z)$ for each $z$. Its orbits are regular because each is the projection by $\pi$ of a regular orbit of a representative. The quotient has dimension $\dim E-1$, so induction supplies an ordered basis $\bar b_1,\ldots,\bar b_s$ with unitriangular action.

Choose lifts $b_j$ of $\bar b_j$. The list $v,b_1,\ldots,b_s$ is a basis. Projecting any linear relation to the quotient makes all coefficients of the lifts zero, and $v\ne 0$ then makes its coefficient zero as well. To span $E$, express the class of any vector in the quotient basis and subtract the corresponding combination of lifts. The remainder is in $W$. Now $\sigma(g)v=v$, and $\overline{\sigma}(g)\bar b_j-\bar b_j$ belongs to the span of $\bar b_1,\ldots,\bar b_{j-1}$ by upper unitriangularity. Lifting this inclusion gives
$$
\sigma(g)b_j-b_j\in\operatorname{span}_{\mathbb R}(v,b_1,\ldots,b_{j-1}).
$$
With rows giving output coordinates and columns giving input basis vectors, these relations give zeros below the diagonal and ones on it.

### Polynomial matrix entries and coordinate recovery

Apply the basis construction to the right-translation representation on $V$, and write its resulting ordered basis as $b_1,\ldots,b_m$, with $m=\dim V>0$. Let $A(x)$ be the matrix of $\rho(x)$ in this basis. Each entry is a coordinate functional applied to the regular orbit $x\mapsto\rho(x)b_j$, so it is a polynomial $P_{ij}(x)$. The basis gives upper unitriangularity. The matrix of the identity is $I_m$, and matrices convert composition to multiplication, giving $A(e)=I_m$ and $A(xy)=A(x)A(y)$.

The coordinate function $c_i$ belongs to $V$ as the translate by $e$. Let $L:V\to\mathbb R$ be evaluation at $e$. Then $L(\rho(x)c_i)=c_i(ex)=x_i$. Write $c_i=\sum_j\gamma_{ij}b_j$ and let $\lambda_k=L(b_k)$. In matrix variables $M_{kj}$ define
$$
R_i(M)=\sum_{j=1}^m\gamma_{ij}\sum_{k=1}^m\lambda_k M_{kj}.
$$
At $M=A(x)$ the inner sum is $L(\rho(x)b_j)$, so the whole sum is $L(\rho(x)c_i)=x_i$. This gives every required recovery polynomial.

## Lean statements

- `OMA.S_mo_477448.PolynomialGroupLaw` specifies coordinate polynomials for the multiplication and inverse of the supplied group structure.
- `OMA.S_mo_477448.matrixMap` evaluates the entry polynomials, and `OMA.S_mo_477448.IsUnitriangular` requires upper triangularity and diagonal entries equal to one.
- `OMA.S_mo_477448.HasUnitriangularEmbedding` specifies the entry and recovery polynomials, the unitriangular condition, the identity and multiplication equations, and coordinate recovery. `OMA.S_mo_477448.main` asserts existence at some positive matrix size for every nilpotent group law with the stated polynomial operations. [Lean statement](statement.lean)
- In `OMA.Mo477448`, `translation_finite` and `translation_regular` establish finite dimensionality and regularity for the right-translation representation. `regular_commutant_const` proves constancy by restriction to lines. `irreducible_trivial` uses the upper central series to make irreducible regular actions trivial, `fixed_vector` obtains a nonzero fixed vector, and `ordered_basis` produces the unitriangular basis by passing to a quotient.
- `OMA.Mo477448.embedding_of_basis` constructs the polynomial entries and the recovery polynomials from the translation basis. `OMA.solution` proves the assertion stated by `OMA.S_mo_477448.main`. [Lean proof](proof.lean)
