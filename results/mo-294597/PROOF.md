# Finite block sums for completely positive maps between unital star-ordered complex $C^*$-algebras, an order-zero row identity for orthogonal positive pairs, and a contractive completely positive counterexample to order zero from $\mathbb C\times\mathbb C$ to $\mathbb C$

## Source and exact scope

Targaryen’s 2018 MathOverflow problem asks where order zero is used in Wilhelm Winter and Joachim Zacharias’s proof of additivity for the Cuntz semigroup map induced by a completely positive contractive order-zero map. The problem observes that entrywise amplification commutes with the block sum of two elements. [MathOverflow problem](https://mathoverflow.net/questions/294597)

A comment on 8 March 2018 already confirms the block-sum identity in the problem for every completely positive contractive map. It explains that order zero is used to obtain a well-defined map on Cuntz classes, since general completely positive contractive maps can fail to preserve Cuntz equivalence or subequivalence. The questioner acknowledges the clarification on 9 March 2018. [Clarification](https://mathoverflow.net/questions/294597#comment731498_294597) · [Acknowledgment](https://mathoverflow.net/questions/294597#comment731746_294597)

Statement credited to @marcusbuffett in the upstream repository at commit `599c216fe6b02824823e8b3fb1496e8675352b4c`.

We use unital complex $C^*$-algebras with partial orders given by the star order. In that order, $s\le t$ means $t-s$ is a finite sum of elements of the form $z^*z$. Complete positivity means that entrywise amplification preserves positivity on square matrices of every finite size. A map has order zero if it preserves orthogonality of positive elements, where $a$ and $b$ are orthogonal when $ab=0$. We write $X\oplus Y$ for the block-diagonal matrix and $R^*$ for the conjugate transpose.

Applying a completely positive map entry by entry to a finite block-diagonal matrix keeps the two blocks separate, for any pair of algebras as above. If the map has order zero and the inputs are two orthogonal positive elements, a single row of length two factors both the image of their sum and the diagonal matrix of their separate images. The theorem also gives a contractive completely positive map from $\mathbb C\times\mathbb C$ to $\mathbb C$ that sends a pair of orthogonal positive elements to elements with nonzero product.

This is a supporting result for the source problem. The row provides the finite-matrix factorization used to compare an ordinary sum with a block sum in Cuntz comparison.

**Theorem.** Let $A$ and $B$ be arbitrary unital complex $C^*$-algebras with partial orders satisfying the star-order axioms, and let $\varphi\colon A\to B$ be any completely positive map.

1. For all $m,n\in\mathbb N$, $X\in M_m(A)$ and $Y\in M_n(A)$, including empty matrices, entrywise application gives
   $$
   \varphi_{m+n}(X\oplus Y)=\varphi_m(X)\oplus\varphi_n(Y),
   $$
   with the block indices understood as the disjoint union of the two index sets.
2. If $\varphi$ has order zero, then for every $a,b\in A$ with $0\le a$, $0\le b$ and $ab=0$, there is an $R\in M_{1,2}(B)$ such that
   $$
   RR^*=[\varphi(a+b)],\qquad R^*R=
   \begin{pmatrix}\varphi(a)&0\\0&\varphi(b)\end{pmatrix}.
   $$

Moreover, there exists a completely positive map $\psi\colon\mathbb C\times\mathbb C\to\mathbb C$ with $\|\psi(z)\|\le\|z\|$ for every $z\in\mathbb C\times\mathbb C$ and with $\psi$ failing to have order zero. The product algebra has coordinatewise operations and order and the maximum norm.

## Proof

### Block sums

A completely positive map is complex-linear, so $\varphi(0)=0$. Index the rows and columns of $X\oplus Y$ by the disjoint union of the index sets of $X$ and $Y$. When both indices belong to the first set, the corresponding entry after application of $\varphi$ is the entry of $\varphi_m(X)$. When both belong to the second, it is the entry of $\varphi_n(Y)$. In each of the two mixed cases it is $\varphi(0)=0$. This gives the claimed equality. Lean checks the entry identity in all four cases, according to which index set each index belongs to.

### The row for orthogonal positive images

Assume $\varphi$ has order zero and take $a,b\ge 0$ with $ab=0$. Put $u=\varphi(a)$ and $v=\varphi(b)$. Lean uses positivity of $\varphi$, which follows from complete positivity at matrix size one, to get $u,v\ge 0$. Order zero gives $uv=0$. Let $x=u^{1/2}$ and $y=v^{1/2}$. The continuous functional calculus gives positive square roots with $x^2=u$ and $y^2=v$. In particular, $x$, $y$ and $v$ are self-adjoint.

The $C^*$-identity $\|w^*w\|=\|w\|^2$ implies that $w^*w=0$ forces $w=0$. First,
$$
(xv)^*(xv)=v x^2 v=v(uv)=0,
$$
so $xv=0$. Next,
$$
(yx)^*(yx)=x y^2 x=(xv)x=0,
$$
so $yx=0$. Taking adjoints gives $xy=0$.

Set $R=[x\ \ y]$. Lean checks $RR^*$ at the sole index pair $(0,0)$, where the entry is $xx^*+yy^*=u+v=\varphi(a+b)$ by linearity. For $R^*R$ it checks all four index pairs in $\{0,1\}\times\{0,1\}$. The entries in row order are $x^*x=u$, $x^*y=0$, $y^*x=0$ and $y^*y=v$.

### The averaging map

Define the complex-linear map $\psi(z_1,z_2)=(z_1+z_2)/2$. The coordinate projections $p,q\colon\mathbb C\times\mathbb C\to\mathbb C$ are complex-linear $*$-algebra homomorphisms. At every square matrix size their entrywise maps preserve addition, matrix multiplication and adjoints by the entry formulas for those operations. They therefore preserve positivity by sending each term $T^*T$ to the corresponding term for the image of $T$ and preserving finite sums. Lean uses the positivity lemma for these amplifications. For each size $n\in\mathbb N$, the amplification of $\psi$ sends each positive matrix $M$ to
$$
\tfrac12\bigl(p_n(M)+q_n(M)\bigr).
$$
Here the scalar is the nonnegative real $1/2$, so closure of the positive cone under addition and nonnegative real scaling gives positivity for every $n$. The equality between the complex scalar $1/2$ and the real scalar $1/2$ embedded in $\mathbb C$, and the nonnegativity test $0\le 1/2$ in $\mathbb R$, are machine-checked.

For any $(z_1,z_2)\in\mathbb C\times\mathbb C$, the triangle inequality gives
$$
|\psi(z_1,z_2)|\le \tfrac12(|z_1|+|z_2|)
\le \max(|z_1|,|z_2|)=\|(z_1,z_2)\|.
$$
Lean machine-checks the scalar norm $\|1/2\|=1/2$ for the complex scalar. The second inequality follows by bounding each of the two summands by their maximum.

The coordinatewise order makes $e=(1,0)$ and $f=(0,1)$ positive, and coordinatewise multiplication gives $ef=0$. Both images equal $1/2$, and their product is $1/4$. For this pair in $\mathbb C\times\mathbb C$, Lean reduces the alleged zero product to a false scalar equality in $\mathbb C$. Thus $\psi$ is contractive and completely positive and fails to have order zero.

## Lean statements

- `OMA.S_mo_294597.PreservesOrthogonality` requires the images of every positive pair with zero product to have zero product.
- `OMA.S_mo_294597.main` states the block-sum identity, the rectangular row identities under orthogonality preservation, and the existence of the contractive completely positive counterexample.
- `mo294597_eq_zero_of_star_mul_self` derives vanishing from $w^*w=0$. `mo294597_row` constructs the row from the square roots of two orthogonal positive elements.
- `mo294597_starAlgHom_map_nonneg` gives positivity of the finite matrix amplifications of a $*$-algebra homomorphism. `mo294597_average` defines the average of the coordinate projections and proves its complete positivity.
- `OMA.solution` proves the type of `OMA.S_mo_294597.main`, including contractivity and failure of orthogonality preservation for the average.

[Lean statement](statement.lean) · [Lean proof](proof.lean)
