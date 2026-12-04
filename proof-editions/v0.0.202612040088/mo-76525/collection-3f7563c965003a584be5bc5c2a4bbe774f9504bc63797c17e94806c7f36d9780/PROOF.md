# A determinant criterion for Jacobson radical membership in group algebras over prime fields for finite groups with decidable equality

## Source and exact scope

In the 2011 MathOverflow problem *Radical of group algebra*, student asked for a simple way to compute the radical of $\mathbb F_p[G]$ for a finite group $G$ of order $p^a r$. In a follow-up, student asked whether the augmentation-ideal description has an analogue when the $p$-subgroup is nonnormal. [Problem](https://mathoverflow.net/questions/76525) · [Follow-up comment](https://mathoverflow.net/questions/76525#comment195337_76525)

A September 2011 comment described the normal Sylow case via the quotient group algebra and discussed reduction by the largest normal $p$-subgroup. A December 2011 answer pointed to the difficulty of computing dimensions of absolutely irreducible modules in characteristic $p$. A January 2012 comment identified the normal Sylow case as Wallace’s theorem. [September comment](https://mathoverflow.net/questions/76525#comment195341_76525) · [December answer](https://mathoverflow.net/a/84660) · [January comment](https://mathoverflow.net/questions/76525#comment217788_76525)

The theorem proves the statement from LeftToSolve's open-math-agents repository (commit f1ed72bf6de0ad647955bde740bfd5f03774a60e). For a prime $p$ and a group $G$ with a finite enumeration and decidable equality, take any element $x$ of $\mathbb F_p[G]$. To test radical membership, form $yx+1$ for each element $y$ of the same algebra and use its coefficients to build the matrix of left multiplication in the group basis. The element $x$ belongs to the Jacobson radical exactly when every such matrix has nonzero determinant. This exhaustive test over $p^{|G|}$ possible multipliers for each $x$ is a supporting result for the source problem’s request for a simple calculation and its follow-up about a nonnormal subgroup.

Write $A=\mathbb F_p[G]$, let $J(A)$ denote its Jacobson radical, and let $a_g$ denote the coefficient of the basis element $e_g$ in $a\in A$. The symbol $1$ in $A$ denotes $e_{1_G}$.

**Theorem.** For every prime natural number $p$, every finite group $G$ with decidable equality, and every $x\in A=\mathbb F_p[G]$,

$$
x\in J(A)\quad\Longleftrightarrow\quad
\forall y\in A,\quad \det\bigl((\,(yx+1)_{gh^{-1}}\,)_{g,h\in G}\bigr)\ne 0.
$$

## Proof

### The matrix of left multiplication

Since $p$ is prime, $\mathbb Z/p\mathbb Z$ is the field $\mathbb F_p$. The basis $(e_g)_{g\in G}$ makes $A$ a finite-dimensional vector space over this field. Write $M(a)$ for the matrix of the linear map $L_a\colon u\mapsto au$ in this basis, with both rows and columns indexed by $G$. Column $h$ records the coefficients of $ae_h$. In the expansion $ae_h=\sum_{k\in G} a_k e_{kh}$, the unique term that contributes to row $g$ is indexed by $k=gh^{-1}$. Thus $M(a)_{g,h}=a_{gh^{-1}}$.

### Nonzero determinants and left inverses

The argument here applies to any unital algebra over a field with a finite basis. If $\det M(a)\ne 0$, the determinant of $L_a$ is nonzero, so its kernel is zero and $L_a$ is injective. The domain and codomain are the same finite-dimensional vector space, so $L_a$ is also surjective. Taking a preimage $z$ of $1$ gives $az=1$. Associativity yields

$$
a(za)=(az)a=a=a\cdot 1.
$$

Injectivity then gives $za=1$.

Conversely, suppose $za=1$. Since $L_z\circ L_a=L_{za}=L_1$, the corresponding matrices satisfy $M(z)M(a)=I$. Taking determinants gives $\det M(z)\det M(a)=1$, so $\det M(a)\ne 0$.

### The Jacobson radical criterion

Mathlib’s `Ideal.jacobson_bot` identifies the Jacobson radical of a unital ring with the ideal Jacobson radical of the zero ideal. Lean then applies `Ideal.mem_jacobson_iff` at the zero ideal. Membership in the zero ideal reduces to equality with zero, and distributivity and associativity put the condition in the form

$$
x\in J(A)\quad\Longleftrightarrow\quad \forall y\in A,\ \exists z\in A,\ z(yx+1)=1.
$$

Apply the determinant equivalence to $a=yx+1$ for each $y\in A$. The entry formula identifies its matrix with the one in the theorem.

## Lean statements

- `OMA.S_mo_76525.main` states the equivalence between Jacobson radical membership and the universal coefficient determinant test. [Lean statement](statement.lean)
- `mo76525_leftMulMatrix_eq` identifies the left multiplication matrix in the group basis over a field. `mo76525_det_ne_zero_iff_left_inverse` identifies nonvanishing of the left multiplication determinant with existence of a left inverse for an algebra with a finite basis over a field. [Lean proof](proof.lean)
- `OMA.solution` proves the type of `OMA.S_mo_76525.main` by applying these two lemmas to Mathlib’s Jacobson radical membership criterion. [Lean proof](proof.lean)
