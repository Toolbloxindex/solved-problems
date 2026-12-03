# A counterexample to vanishing second homology in a finite presentation complex

## Source and exact scope

The 2013 MathOverflow problem asks whether a finitely presented group $G$ with $H_2(G;\mathbb F_p)=0$ for a prime $p$ has a finite presentation whose presentation complex also has zero second homology over $\mathbb F_p$. A presentation complex has one vertex, an edge for every generator, and a $2$-cell for every indexed relator. Its second boundary is the matrix of signed exponent sums of the generators in the relators, taken modulo $p$. There are no $3$-cells, so its second cellular homology is the kernel of that matrix. [MathOverflow 126588](https://mathoverflow.net/questions/126588)

**Counterexample.** The finitely presented group $G=C_2\times C_2$ has $H_2(G;\mathbb F_3)=0$, but $H_2(K;\mathbb F_3)\ne0$ for the complex $K$ of every finite presentation of $G$.

## Proof

### Vanishing group homology

The group is finite and hence finitely presented, for example by taking its multiplication table as relations. The trivial representation $k=\mathbb F_3$ of $G$ is projective. To see the required lifting property, let $E\to Q$ be a surjective map of representations, and $k\to Q$ a map of representations sending $1$ to $q$. Lift $q$ to $x\in E$. The element $y=\sum_{g\in G}gx$ is fixed by $G$, since left multiplication permutes the terms. Its image is $4q=q$ in characteristic three. Thus the linear map sending $1$ to $y$ is an equivariant lift. Group homology with trivial coefficients is the derived tensor product with the trivial representation, so projectivity makes the positive-degree groups vanish, including degree two.

### A bound on the number of relators

Identify $G$ with the additive group $V=\mathbb F_2^2$. For $c=(c_1,c_2,c_3)\in\mathbb F_2^3$ define
$$
B_c(x,y)=c_1x_1y_1+c_2x_2y_2+c_3x_1y_2.
$$
Give $V\times\mathbb F_2$ the multiplication $(x,a)(y,b)=(x+y,a+b+B_c(x,y))$. Bilinearity gives $B_c(x,y)+B_c(x+y,z)=B_c(y,z)+B_c(x,y+z)$, proving associativity. The identity is $(0,0)$ and the inverse of $(x,a)$ is $(-x,-a-B_c(-x,x))$. Projection onto $V$ is a group map.

Fix a presentation with $m$ generators and $n$ relators. Let $F$ be the free group and $F\to V$ the quotient map followed by the chosen isomorphism. Fix words $w_1,w_2$ mapping to the standard basis vectors $e_1,e_2$. For each $c$ and each $a\in\mathbb F_2^m$, lift the generator $i$ to the pair formed from its image in $V$ and the coordinate $a_i$. The free group gives a homomorphism to the group with multiplication defined by $B_c$. For any fixed word its first coordinate is its image in $V$, independent of $(c,a)$. Its second coordinate is linear in $(c,a)$. This follows by induction from the coordinates of the generators and the formulas for products and inverses, since $B_c(x,y)$ is linear in $c$ for fixed $x,y$.

Record the second coordinates of the $n$ relators and of $w_1,w_2$. If two parameter choices have the same record, their difference has zero record by linearity. In the lift for this difference, every relator maps to the identity, since its first coordinate also vanishes. The lift descends to a homomorphism $s:V\to V\times\mathbb F_2$ over $V$ with $s(e_i)=(e_i,0)$. The relations $2e_i=0$ force $B_c(e_i,e_i)=0$, so $c_1=c_2=0$. Commutativity of $s(e_1)$ and $s(e_2)$ then forces $B_c(e_1,e_2)=B_c(e_2,e_1)$, giving $c_3=0$. The second coordinate of $s$ is now zero on both generators and hence throughout $V$. In particular all $a_i$ are zero. The record is therefore injective.

There are $2^{m+3}$ choices and $2^{n+2}$ records. Thus $m+3\le n+2$, giving $n>m$. Lean checked the finite identities that $x+x=0$ in $\mathbb F_2$, that $e_1,e_2$ square to the identity and that $V$ consists of $0,e_1,e_2,e_1+e_2$. It also checked that $3$ is prime and that $4=1$ in $\mathbb F_3$.

### Nonvanishing presentation homology

The second boundary is a linear map $\mathbb F_3^n\to\mathbb F_3^m$. Since $n>m$, it has nonzero kernel. The second homology of the presentation complex is this kernel for every finite presentation, which completes the counterexample.

## Lean statements

`OMA.S_mo_126588.main` states the proposed implication, and `presentationBoundary` and `presentationH2` specify the boundary and its kernel. The lemmas `S64Presentation.homology_zero` and `S64Presentation.relators_gt` prove the two parts of the example. `OMA.disproof` negates the proposed implication. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030012/results/mo-126588/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030012/results/mo-126588/proof.lean)
