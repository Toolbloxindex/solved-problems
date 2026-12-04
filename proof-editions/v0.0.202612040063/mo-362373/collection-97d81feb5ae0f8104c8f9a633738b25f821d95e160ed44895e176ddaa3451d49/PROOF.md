# Kronecker products preserve multiplication and respect nonzero scalar rescaling

## Source and exact scope

In “Central simple algebras via cohomology,” user50139 asks why, under the identification with Galois cohomology, tensoring central simple $k$-algebras split by $K$ corresponds to the cohomology map induced by tensoring invertible matrices. The problem cites Section 2.4 of the second edition of *Central Simple Algebras and Galois Cohomology* by Gille and Szamuely. [MathOverflow problem](https://mathoverflow.net/questions/362373)

The Lean statement submitted by @Genbox comes from `OMAStatements.S_mo_362373` at repository commit `e64984ddb6ade56cb8eb44a3ff1022865d73c735`.

For a field $K$, write $M_d(K)$ for the square matrices with rows and columns indexed by $I_d=\{0,\ldots,d-1\}$, with $I_0=\varnothing$. The Kronecker product $A\otimes B$ has rows and columns indexed by $I_m\times I_n$, with entry $A_{ij}B_{uv}$ at row $(i,u)$ and column $(j,v)$. Scalar multiplication acts entrywise.

The checked theorem applies to arbitrary square matrices over a field, including singular matrices and matrices of size zero. Under its two nonzero-scalar hypotheses, multiplying within each size before taking the Kronecker product gives the same matrix as multiplying the two Kronecker products. Scaling the input matrices by those scalars rescales their Kronecker product by a nonzero factor. These identities are a supporting result for the source problem. They supply the multiplication formula and compatibility with change of scalar representatives needed for the projective construction. The theorem's scope ends at the matrix identities, before the construction on projective linear groups and the identification of the induced cohomology map.

**Theorem.** For every field $K$, every $m,n\in\mathbb N$, all $A,A'\in M_m(K)$ and $B,B'\in M_n(K)$, and all $a,b\in K$ with $a\ne 0$ and $b\ne 0$, one has

$$
(AA')\otimes(BB')=(A\otimes B)(A'\otimes B').
$$

There also exists $c\in K$ with $c\ne 0$ such that

$$
(aA)\otimes(bB)=c(A\otimes B).
$$

## Proof

For the multiplication identity, Lean uses the imported lemma `Matrix.mul_kronecker_mul`. The identity follows entrywise by expanding matrix multiplication. At row $(i,u)$ and column $(j,v)$, the right-hand side has entry

$$
\sum_{(r,s)\in I_m\times I_n}(A_{ir}B_{us})(A'_{rj}B'_{sv})
=\left(\sum_{r\in I_m} A_{ir}A'_{rj}\right)
 \left(\sum_{s\in I_n} B_{us}B'_{sv}\right).
$$

Commutativity in $K$ allows the two factors indexed by $r$ to be grouped together, and distributivity factors the sum over pairs. The resulting product is $(AA')_{ij}(BB')_{uv}$, the corresponding entry of the left-hand side. The index sets are finite, and if either is empty the product matrices have no entries to compare.

For the rescaling identity, set $c=ab$. The hypotheses $a\ne 0$ and $b\ne 0$ give $c\ne 0$ because a field has no zero divisors, as expressed by `mul_ne_zero`. The lemmas `Matrix.smul_kronecker` and `Matrix.kronecker_smul` pull the scalars out of the first and second factors, respectively. In the entry formula, $(aA_{ij})B_{uv}=a(A_{ij}B_{uv})$ by associativity, and $A_{ij}(bB_{uv})=b(A_{ij}B_{uv})$ by associativity and commutativity. Thus

$$
(aA)\otimes(bB)=a\bigl(A\otimes(bB)\bigr)
=a\bigl(b(A\otimes B)\bigr)=(ab)(A\otimes B),
$$

where `smul_smul` combines the two successive scalar multiplications. This gives the required identity with the nonzero witness $c$.

## Lean statements

- `OMA.S_mo_362373.main` states the conjunction of the matrix multiplication identity and the existence of a nonzero rescaling factor for field carriers in Lean’s `Type`. [Lean statement](statement.lean)
- `OMA.solution` proves that exact statement, taking the rescaling factor to be $ab$. [Lean proof](proof.lean)
