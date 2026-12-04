# Shortest CNOT circuits for nonzero scalar multiplication in any basis of a degree-$n$ extension of $\mathbb F_2$ use fewer than $2^{n^2}$ gates and at least $n$ when the scalar differs from $1$

## Source and exact scope

Joseph Van Name's 2017 MathOverflow problem asks for bounds on the minimum CNOT count $t_{p(x),\mathbf r}$ for multiplication by a fixed nonzero scalar in $\mathbb F_2[x]/(p)$, where $p$ is irreducible of degree $n$ and coordinates are taken in the polynomial basis. The broader question asks whether such scalar multiplication generally takes far fewer gates than arbitrary invertible binary linear transformations. [MathOverflow problem](https://mathoverflow.net/questions/286960)

Statement credited to @marcusbuffett. The Formal Conjectures revision is `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and the upstream commit is `ddc2d27c5f9695c4af19c9e50c9d6582c510beab`.

We use column vectors indexed by $0,\ldots,n-1$. A CNOT with source $s$ and target $t$, where $s\ne t$, adds coordinate $s$ to coordinate $t$ over $\mathbb F_2$ and leaves the other coordinates unchanged. Its matrix is $I+E_{ts}$, where $E_{ts}$ has a single $1$ in row $t$, column $s$. For a list $L=(g_1,\ldots,g_k)$, write $M(L)=G_{g_1}\cdots G_{g_k}$ for the product of its gate matrices, with the empty product equal to $I$. On a column vector the rightmost matrix acts first. Reversing the list converts this product convention to chronological gate order and preserves the gate count.

Choose any basis of a finite extension of the two-element field and fix a nonzero multiplier. A shortest circuit for multiplication by that scalar always exists and uses fewer gates than there are binary matrices of that size. If the multiplier differs from $1$, the gate count is at least the number of basis coordinates. In the polynomial basis these bounds apply to $t_{p(x),\mathbf r}$. They are a supporting result for the problem and leave its broader comparison unresolved.

Earlier comments in the source thread report stronger upper bounds for general invertible binary matrices, which also apply to these scalar maps. On November 25, 2017, Van Name cites a bound of $n^2+n-2$. On December 3, 2017, a commenter cites a bound of $\frac{n^2}{\log_2 n}(1+o(1))$. [November 25 comment](https://mathoverflow.net/questions/286960#comment709656_286960) · [December 3 comment](https://mathoverflow.net/questions/286960#comment711649_286960)

**Theorem.** Let $n\in\mathbb N$, let $F$ be a field equipped with an $\mathbb F_2$-algebra structure, and let $b=(b_j)_{j\in\{0,\ldots,n-1\}}$ be an $\mathbb F_2$-basis of $F$. For every $r\in F$ with $r\ne 0$, write $A_r$ for the matrix of $x\mapsto rx$ in basis $b$. There exists a finite list $L$ of CNOT gates on the $n$ coordinates with $M(L)=A_r$ and $|L|<2^{n^2}$. Its length satisfies $|L|\le |W|$ for every gate list $W$ with $M(W)=A_r$. If $r\ne 1$, then $n\le |L|$.

## Proof

### Existence of a shortest gate list

Multiplication by $r$ is $\mathbb F_2$-linear by distributivity and compatibility with the scalar action of $\mathbb F_2$ on $F$. Since $r\ne 0$, multiplication by $r^{-1}$ is defined and $r(r^{-1}x)=x$ for every $x\in F$. Matrix multiplication represents composition in the basis $b$, so $A_r A_{r^{-1}}=I$. Taking determinants gives $\det(A_r)\det(A_{r^{-1}})=1$, hence $\det(A_r)\ne 0$.

Apply Mathlib's diagonal and transvection induction to $A_r$ with the property “is the product of a gate list.” This matrix elimination result reduces the property for a square matrix over a field to checking the property for diagonal matrices with the same determinant as the given matrix and for transvections $I+cE_{ts}$ with $t\ne s$, and checking that it is closed under multiplication. Here the index set has $n$ elements and the coefficient field is $\mathbb F_2$, so the result applies.

Lean's finite computation decides $\forall a\in\operatorname{Fin}(2),\ a=0\lor a=1$. The disjunction is true for each of the two elements $0$ and $1$, which represent the elements of $\mathbb F_2$. For a diagonal matrix with determinant $\det(A_r)$, the product of its diagonal entries is nonzero. A zero entry would force this product to vanish, so every diagonal entry is $1$. Thus the diagonal matrix is the identity, represented by the empty list. A transvection $I+cE_{ts}$ is the identity if $c=0$ and is represented by the single gate with source $s$ and target $t$ if $c=1$. Finally, concatenating a list for a matrix $B$ with a list for a matrix $C$ gives a list for $BC$, by associativity and the definition of the list product. This proves that $A_r$ has a gate list.

The set of lengths of gate lists representing $A_r$ is therefore a nonempty subset of the natural numbers. It has a least element, and by the definition of that set some list $L$ attains it. In particular $M(L)=A_r$, and $|L|\le |W|$ for every list $W$ representing $A_r$.

### Upper bound by counting suffix products

Put $k=|L|$. For each $i\in\{0,\ldots,k\}$, let $S_i$ be the product of the suffix of $L$ obtained by dropping its first $i$ gates, and let $P_i$ be the product of the first $i$ gates. Splitting the original list at $i$ gives $P_i S_i=A_r$, including the two endpoints by the empty-product convention.

If $S_i=S_j$ for $i<j$, the list consisting of the first $i$ gates followed by the suffix after the first $j$ gates would have product $P_iS_j=P_iS_i=A_r$. Its length would be $i+(k-j)=k-(j-i)<k$, contradicting minimality. Thus there are $k+1$ distinct suffix products. An $n\times n$ matrix over $\mathbb F_2$ has $n^2$ entries with two choices each, giving $2^{n^2}$ possible matrices. It follows that $k+1\le 2^{n^2}$, so $k<2^{n^2}$.

### Lower bound for a scalar other than $1$

Assume $r\ne 1$. For a coordinate $j$, let $e_j$ be the column with a $1$ at $j$ and zeros elsewhere. The $j$-th column of $I+E_{ts}$ is $e_j$ whenever $s\ne j$, since the added entry is in column $s$. Thus each gate whose source differs from $j$ fixes $e_j$. If no gate in a list has source $j$, its product also fixes $e_j$, since the identity fixes it and multiplying by one further matrix that fixes it preserves this property.

If $A_r e_j=e_j$, the vectors $rb_j$ and $b_j$ have the same coordinates in $b$, so $rb_j=b_j$. The basis vector $b_j$ is nonzero. Cancelling it in $rb_j=1\cdot b_j$ gives $r=1$, contrary to the hypothesis. Therefore every coordinate occurs as a source in any list representing $A_r$. Each gate supplies one source, so the number $n$ of distinct required sources is at most the length of the list. In particular $n\le |L|$.

## Lean statements

- `OMA.S_mo_286960.Gate` is the type of ordered pairs of distinct coordinates. In `OMA.S_mo_286960.gateMatrix` the first coordinate is the target and the second is the source. `OMA.S_mo_286960.scalarMatrix` is the matrix of multiplication by the supplied scalar in the supplied basis. [Lean statement](statement.lean)
- `OMA.S_mo_286960.main` states the existence of the shortest gate list and the two bounds. `OMA.solution` proves that exact statement. [Lean statement](statement.lean) · [Lean proof](proof.lean)
- The private lemmas `mo286960_binary`, `mo286960_generate`, and `mo286960_scalar_det` establish the binary coefficient fact, gate generation for matrices with nonzero determinant using `Matrix.diagonal_transvection_induction`, and the nonzero determinant of the scalar matrix, respectively. The solution uses `Nat.find_spec` and `Nat.find_min'` to attain the least circuit length and compare it with every candidate length. [Lean proof](proof.lean)
- The private lemma `mo286960_upper` bounds a shortest list by counting its distinct suffix products. The private lemmas `mo286960_gate_fixes_column`, `mo286960_circuit_fixes_column`, and `mo286960_scalar_fixed_column` give the coordinate-fixing argument used by `mo286960_lower` to count the required sources. [Lean proof](proof.lean)
