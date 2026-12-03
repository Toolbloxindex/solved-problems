# Complex involutions and one product per pair give a basis in every admissible dimension

## Source and exact scope

Alex Meiburg’s 2019 MathOverflow problem takes the Pauli and gamma matrix bases as examples. It asks for 15 involutions in dimension $11$ and, more generally, for such a basis at every size and generator count allowed by the dimension equation. The upstream statement records Meiburg’s clarification that one multiplication order is chosen for each pair. [MathOverflow problem 341854](https://mathoverflow.net/questions/341854)

The Lean statement comes from upstream commit `7f5e0bbdd1037c502ba75c1568f45719830447b6` (statement credited to @lightsmite). The theorem answers the general existence question over $\mathbb C$, including the $11\times11$ case, and also covers the $1\times1$ case with no generators. The proof gives a form for the generators using parameters obtained by polynomial nonvanishing. [Lean statement](statement.lean)

Whenever the identity, the generators, and one product per distinct pair give a list of the right length for a basis, one can choose both complex matrices that square to the identity and an order of multiplication for each pair. Every complex matrix of that size then has a unique linear expansion in the identity, the chosen generators, and the chosen products.

**Theorem.** For all nonnegative integers $n$ and $k$ satisfying
$$
n^2=1+\frac{k(k+1)}2,
$$
there exist matrices $M_i\in M_n(\mathbb C)$ for $0\le i<k$ and choices $P_{ij}\in\{M_iM_j,M_jM_i\}$ for every $0\le i<j<k$ such that $M_i^2=I_n$ for every $i$ and the indexed family of $I_n$, all $M_i$, and all $P_{ij}$ is linearly independent over $\mathbb C$ and spans $M_n(\mathbb C)$. The division in the hypothesis is exact because $k$ and $k+1$ are consecutive integers.

## Proof

### Dimension and candidate matrices

Let $E$ be the set of unordered pairs of distinct generator indices. Each pair has a unique increasing listing, and $|E|=\binom{k}{2}$, so the hypothesis gives $n^2=1+k+|E|$. We have $n>0$. If $n=1$, then $k=0$ because $k\ge1$ would give $k(k+1)\ge2$. The sole matrix unit $I_1$ forms a basis in this case. For $n\ge2$, if $k<n$, then $k(k+1)\le n^2$, which would give $n^2\le1+n^2/2$ and hence $n^2\le2$, contrary to $n^2\ge4$. Thus $n\le k$ in the remaining case. The closed numerical facts used by Lean in these reductions are machine-checked. In the counting identity it tests $0<2$ in $\mathbb N$, which is true. In the branch $n=1$, it normalizes $1^2$ to $1$ and $1\cdot2$ to $2$ in $\mathbb N$.

Choose parameters $x$ consisting of columns $u_i\in\mathbb C^n$ and rows $v_i\in(\mathbb C^n)^*$, with independent coordinates for each column and row. Write $A_{ij}(x)=u_iv_j$ for the outer product and $c_{ij}(x)=v_i u_j=\sum_{r=0}^{n-1}v_i(r)u_j(r)$ for the ordinary matrix contraction. The fixed matrices are $I_n$ and the $A_{ii}(x)$. For $e=\{i,j\}\in E$, put $B_e(x)=\{A_{ij}(x),A_{ji}(x)\}$. For $S\subseteq E$, let $r_x(S)$ be the dimension of the span of the fixed matrices together with both candidates for each pair in $S$. We will choose $x$ with every $c_{ij}(x)\ne0$, then select one candidate per pair so that the selected and fixed matrices span.

### One parameter choice maximizes all the ranks

In the basis of matrix units, the fixed and candidate matrices have polynomial coordinates in $x$. To see why their ranks can be maximized simultaneously, consider any subfamily of the finite list indexed by the identity and all ordered pairs $(i,j)$. Suppose its vectors $w_t(x)$ are independent at a parameter value $a$. The linear map sending each $w_t(a)$ to the corresponding coordinate vector of $\mathbb C^m$, where $m$ is the number of vectors in the subfamily, is defined on their span by independence. Extend it to a linear map $L$ on the whole matrix space by extending a basis of that span and assigning zero on the additional basis vectors.

Form the square matrix with rows $L(w_t(x))$. Its determinant is a polynomial and evaluates to $1$ at $a$, where the matrix is the identity. Whenever the determinant is nonzero, the rows are independent by invertibility, so the original vectors $w_t(x)$ are independent as well. This gives one nonzero polynomial for every subfamily that is independent somewhere. For a subfamily that is independent nowhere, use the constant $1$.

Each polynomial $c_{ij}$ is also nonzero, since setting all coordinates to $1$ gives $c_{ij}=n\ne0$ in $\mathbb C$. Multiply the finitely many determinant polynomials and the contractions. Their product is nonzero because the polynomial ring over $\mathbb C$ is an integral domain. The infinite-field polynomial identity theorem ensures that this product has a nonzero evaluation. Here the number of variables is finite and $\mathbb C$ is infinite. The identity theorem follows by induction on the number of variables, choosing values for the other variables where a nonzero coefficient in the last variable survives, then avoiding the finitely many roots of the resulting univariate polynomial. At the resulting $x$, every contraction is nonzero and every subfamily that is independent somewhere is independent at $x$. For any $S$ and any parameter value $y$, select from the matrices defining $r_y(S)$ a basis of their span. Such a basis is obtained by taking a maximal independent subfamily, since any vector outside its span could be added. The same indices still give independent matrices at $x$, so $r_x(S)\ge r_y(S)$.

Two parameter assignments now give the ranks needed at $x$.

- For the rank with all pairs present, use $n\le k$ to assign the first $n$ columns and rows to the coordinate columns and the corresponding coordinate rows, and set all remaining columns and rows to zero. Their outer products are all $n^2$ matrix units. The diagonal ones occur among the fixed matrices and the others occur among the candidates for $E$. Hence $r_x(E)=n^2$.
- For the rank with no pairs present, choose $k$ distinct positions other than $(0,0)$ in an $n\times n$ matrix. This is possible because $1+k\le n^2$. For a position $(a,b)$ assigned to $i$, take $u_i$ and $v_i$ to be the coordinate column at $a$ and coordinate row at $b$, so that $A_{ii}$ is the matrix unit $E_{ab}$. To verify independence with $I_n$, apply the linear map $F(A)=A+A(0,0)(I_n-E_{00})$ to $E_{00}$ and the chosen matrix units. The map sends $E_{00}$ to $I_n$ and fixes the other units. It is injective because it preserves entry $(0,0)$, so equality of images gives equality of the terms $A(0,0)(I_n-E_{00})$ and then equality of the original matrices. The original units are independent, so their images are independent. Thus $r_x(\varnothing)=1+k$, since there are only $1+k$ fixed matrices.

Write $r=r_x$ and let $T$ be the span of the fixed matrices. For any permutation $\pi$ of the generators, define $x^\pi$ by giving index $i$ the column and row formerly at $\pi(i)$. The fixed matrices are permuted among themselves, and the candidates for $S$ at $x^\pi$ are the candidates for $\pi S$ at $x$. Therefore $r(\pi S)=r_{x^\pi}(S)\le r(S)$. Applying the same inequality with the inverse permutation to $\pi S$ gives equality.

### Selecting one candidate per pair

We first show that $r(S)\ge\dim T+|S|$ for every $S\subseteq E$, and then prove that these inequalities suffice for selection.

In any finite-dimensional space, let $H_S$ be the sum of a fixed subspace $T$ and the span of all vectors in the candidate sets indexed by $S$. Then $H_{S\cup U}=H_S+H_U$ and $H_{S\cap U}\subseteq H_S\cap H_U$. By the dimension formula for the sum and intersection of two subspaces and monotonicity of dimension under inclusion,
$$
\dim H_{S\cup U}+\dim H_{S\cap U}\le\dim H_S+\dim H_U.
$$
Since $|S\cup U|+|S\cap U|=|S|+|U|$, the integer-valued function $d(S)=\dim H_S-|S|$ satisfies the same inequality. On the subsets of any fixed finite index set, take a minimizer $D$ of $d$ of largest cardinality. If $A$ is another minimizer, both $A\cup D$ and $A\cap D$ have values at least the minimum, and their sum is at most twice that minimum. Hence $A\cup D$ is a minimizer and its cardinality is at most $|D|$, so $A\subseteq D$.

For our matrices, $d(S)=r(S)-|S|$ is invariant under permutations of generator indices. If the largest minimizer $D$ on $E$ contains a pair $e$, then any pair $f$ is the image of $e$ under some permutation. Such a permutation exists by sending the two endpoints of $e$ to the two endpoints of $f$ and extending the bijection to the remaining indices. Its image of $D$ is a minimizer and therefore lies in $D$, which puts $f$ in $D$. Thus $D$ is empty or all of $E$. Both have value $1+k=\dim T$, using $r(E)=n^2=1+k+|E|$. This proves the claimed inequalities.

For sufficiency, consider candidate sets $B_j$ indexed by a finite set $J$ in a finite-dimensional space, with fixed subspace $T$, and suppose $\dim H_S\ge\dim T+|S|$ for all $S\subseteq J$. We prove by induction on $|J|$ that one can choose a vector in each $B_j$ such that their span together with $T$ has dimension at least $\dim T+|J|$. For $J=\varnothing$, this is immediate. Otherwise fix $i\in J$, put $U=J\setminus\{i\}$, and choose the largest minimizer $D$ of $d$ on the subsets of $U$. The hypothesis and the value at the empty set show that this minimum is $\dim T$. Thus $\dim H_D=\dim T+|D|$, and every subset $S\subseteq U$ with equality in the hypothesis lies in $D$.

There is a vector $b\in B_i$ outside $H_D$. If all of $B_i$ lay in $H_D$, adding $i$ to $D$ would keep the dimension at $\dim T+|D|$, violating the hypothesis for $D\cup\{i\}$. Put $T'=T+\mathbb C b$. Since $b\notin H_D$ and $T\subseteq H_D$, the dimension of $T'$ is $\dim T+1$. For any subset $S$ of $U$ with equality in the original inequality, $H_S\subseteq H_D$, so adding $b$ increases its dimension by one. For every other subset, $\dim H_S$ already exceeds $\dim T+|S|$ by at least one, and adding $b$ preserves that lower bound. Therefore the required inequalities hold on $U$ with $T'$ as the fixed subspace. Apply induction there and include $b$ for index $i$. The resulting span has dimension at least $\dim T'+|U|=\dim T+|J|$, completing the induction.

Apply this selection to the $B_e(x)$ with index set $E$. It produces a matrix $b_e\in B_e(x)$ for each $e$, and their span together with $T$ has dimension at least $1+k+|E|=n^2$. By the dimension of the ambient matrix space, this span is all of $M_n(\mathbb C)$.

### Involutions and the product basis

Use the chosen parameter value $x$ and omit it from the notation. Put $a_i=-2/c_{ii}$ and $M_i=I_n+a_i A_{ii}$. All $a_i$ are nonzero. The closed test $-2\ne0$ in $\mathbb C$ is machine-checked and holds, and $c_{ii}\ne0$ by the parameter choice. Matrix multiplication gives $A_{ii}A_{jj}=c_{ij}A_{ij}$ by factoring out the row and column of the outer product. In particular,
$$
M_i^2=I_n+(2a_i+a_i^2c_{ii})A_{ii}=I_n,
$$
since $a_ic_{ii}=-2$. For $i<j$, choose $P_{ij}=M_iM_j$ if $b_{\{i,j\}}=A_{ij}$, and choose $P_{ij}=M_jM_i$ otherwise. In the second case membership in $B_{\{i,j\}}(x)$ gives $b_{\{i,j\}}=A_{ji}$.

Let $W$ be the span of the identity, the generators, and the chosen products. It contains every $A_{ii}$ because $M_i-I_n=a_i A_{ii}$ with $a_i\ne0$. For any chosen order $(i,j)$, the expansion is
$$
M_iM_j=I_n+a_i A_{ii}+a_j A_{jj}+a_i a_j c_{ij} A_{ij}.
$$
Subtracting the first three terms and dividing by $a_i a_j c_{ij}\ne0$ puts the selected $A_{ij}$ in $W$. This works for either order because all ordered contractions are nonzero. Thus $W$ contains $T$ and all $b_e$, so $W=M_n(\mathbb C)$. The family has exactly $1+k+|E|=n^2$ indices. A spanning family with as many indices as the dimension is independent, by applying rank-nullity to its coefficient-to-matrix map. This proves the theorem.

## Lean statements

- `OMA.S_mo_341854.Idx` indexes the identity, the generators, and the increasing listings of the unordered pairs. `OMA.S_mo_341854.products` evaluates that family using a Boolean order choice on each pair. `OMA.S_mo_341854.main` states the existence of involutions and order choices giving an independent spanning family. [Lean statement](statement.lean)
- In namespace `OMA.Mo341854`, `idx_count` gives the family size under the dimension equation, and `dimension_cases` separates the identity-only case from the range $0<n\le k$. `edgeOf_bijective` identifies increasing listings with unordered pairs.
- `certificate` produces a nonzero determinant polynomial that certifies independence. `simultaneous_nonzero` finds a common nonzero evaluation for a finite family of nonzero polynomials, and `generic_columns` uses these facts to maximize all subfamily ranks while keeping the extra polynomials nonzero. `crossPoly_ne_zero` verifies that the contractions qualify as extra polynomials. `eval_entry` identifies the evaluated polynomial columns with the matrices, `rank_columns` identifies their subset ranks with the corresponding span dimensions, and `shift_columns` identifies the relabeled column sets.
- `full_witness` exhibits a parameter assignment at which all candidate and fixed matrices together span. `fixed_witness` exhibits an assignment at which the fixed matrices are independent.
- `reach_submod` gives the subspace dimension inequality, `largest_min` gives the minimizer containing every other minimizer, and `symmetric_hall` uses transitivity and the full rank bound to prove the inequalities for every subset. `choose_spanning` proves that these inequalities allow one vector to be chosen per index with the stated dimension increase.
- `reflection_expansion` computes the product of two identity-plus-outer-product matrices. `reflection_involution` proves the square identity at the chosen coefficient, and `span_reflections` transfers the spanning property to the selected products. `existence_large` combines the parameter choice, symmetry, selection, and product construction for $0<n\le k$. `OMA.solution` proves the type of `OMA.S_mo_341854.main`, including the identity-only case and the final dimension argument for linear independence. [Lean proof](proof.lean)
