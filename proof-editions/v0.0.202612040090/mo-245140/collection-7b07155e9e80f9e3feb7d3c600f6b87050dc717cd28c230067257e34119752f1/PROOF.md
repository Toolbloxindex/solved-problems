# Complex weighted cyclic Sylvester equations in positive dimensions give a determinant test, a product formula from supplied displacement factors under noncollision, and a column identity and recovery from the initial column and the columns after zero right-shift weights. With both shifts zero, deterministic entry access correct on every matrix needs at least $mn$ reads on the zero input for the all-ones product

## Source and exact scope

The 2016 MathOverflow problem asks for a quasilinear algorithm for multiplying by a complex matrix with low-rank displacement under two diagonally weighted cyclic shifts. It also asks which general Sylvester coefficient matrices permit fast matrix-vector multiplication. Statement credited to @davidNbreslauer in the upstream repository at commit `3e76d417c9f939fd63e52ddfcbe03eb427fdcda4`. The catalogue credits Diego Ruiz for the source problem. [MathOverflow problem](https://mathoverflow.net/questions/245140)

On 26 July 2016, one commenter identified the cited paper as treating quadratic-time Gaussian elimination. Another pointed to a reference on fast products for familiar structured matrix classes and noted that the weighted-shift question was still unanswered there. [First comment](https://mathoverflow.net/questions/245140#comment604244_245140) · [Second comment](https://mathoverflow.net/questions/245140#comment604272_245140)

All matrices and vectors below are complex. Row and column indices start at zero and wrap modulo their positive dimensions. For a weight vector $w$ of length $q$, the shift $W(w)$ sends $e_j$ to $w_j e_{j+1}$. In the source's shifts $Z_1D_1$ and $Z_{-1}D_2$, the weights are the respective diagonal entries, with the last weight of the second shift negated. Zero weights are allowed. The dot products in the product formula are bilinear.

The theorem tests whether the left shift raised to the column dimension minus the right cycle product times the identity is invertible. It does so by comparing powers of the products of the weights around the two cycles. When these powers differ, the theorem expresses the product of any solution matrix with any vector using the supplied outer-product factors of its displacement. For every solution with known displacement, it also relates each column, multiplied by the weights along its path, to the initial column and the displacement columns. The reconstruction needs the initial column and the solution column immediately following each zero weight of the right shift. When both shifts are zero, every matrix has zero displacement. A deterministic procedure that accesses the matrix through its entries and correctly computes the product with the all-ones vector for every such matrix must inspect every entry of the zero matrix.

This is a supporting result for the weighted-shift problem. The product formula is an algebraic identity. A quasilinear operation bound for evaluating it and a criterion for fast multiplication with general Sylvester coefficients are outside the theorem's scope. The zero-shift lower bound is specific to the stated entry-access model.

**Theorem.** For every pair of integers $m,n\ge 1$, the following statements hold. In cyclic expressions, subscripts are reduced modulo the corresponding dimension. Write $I_m$ for the $m$-dimensional identity and $M_{:,j}$ for column $j$ of a matrix $M$.

1. Let $0_m$ and $0_n$ be the zero weight vectors of lengths $m$ and $n$, respectively. Every $X\in\mathbb C^{m\times n}$ then has displacement $W(0_m)X-XW(0_n)=0$. Let $T$ be any deterministic entry-access tree, whose nodes either return a fixed vector or read an entry and choose a subtree from the complex value returned. If $T$ returns $X\mathbf 1_n$ on every $X$ of zero displacement for these shifts, then the list of reads on $X=0$, counting repetitions, has length at least $mn$. Here $\mathbf 1_n$ is the vector of $n$ ones.

2. For every $w\in\mathbb C^m$ and $z\in\mathbb C^n$, put
   $$
   A=W(w),\qquad B=W(z),\qquad d=\gcd(m,n),\qquad h=m/d,\qquad
   \beta=\prod_{j=0}^{n-1}z_j,\qquad
   \gamma=\left(\prod_{i=0}^{m-1}w_i\right)^{n/d},\qquad C=A^n.
   $$
   Define
   $$
   P(C)=\frac{1}{\gamma-\beta^h}\sum_{a=0}^{h-1}\beta^{h-1-a} C^a
   $$
   when $\gamma-\beta^h\ne 0$. Call this inequality the noncollision condition.

   - The determinant of $C-\beta I_m$ is nonzero if and only if $\gamma-\beta^h\ne 0$.
   - For every integer $r\ge 0$, every family $g_\ell\in\mathbb C^m$, $f_\ell\in\mathbb C^n$ indexed by $0\le \ell<r$, every $X\in\mathbb C^{m\times n}$ and every $x\in\mathbb C^n$, if $AX-XB=\sum_{\ell=0}^{r-1}g_\ell f_\ell^{\mathsf T}$ and $\gamma-\beta^h\ne 0$, then
     $$
     Xx=P(C)\sum_{j=0}^{n-1}\sum_{\ell=0}^{r-1}
         \bigl(f_\ell^{\mathsf T}B^j x\bigr) A^{n-1-j}g_\ell.
     $$
     The sum for $r=0$ is zero.
   - For all $X,F\in\mathbb C^{m\times n}$ and all families $s_j\in\mathbb C^m$ indexed by $0\le j<n$, suppose $AX-XB=F$, $s_0=X_{:,0}$, and $s_{j+1}=X_{:,j+1}$ whenever $z_j=0$. Define $u_0=s_0$ and, for $k\ge 0$,
     $$
     u_{k+1}=
     \begin{cases}
     s_{k+1}, & z_k=0,\\
     z_k^{-1}(Au_k-F_{:,k}), & z_k\ne 0,
     \end{cases}
     $$
     with subscripts on $s,z$ and columns taken modulo $n$. Then $u_k=X_{:,k}$ for every integer $k\ge 0$.
   - For all $X,F\in\mathbb C^{m\times n}$ with $AX-XB=F$ and every integer $k\ge 0$, put $p_k=\prod_{t=0}^{k-1}z_{t\bmod n}$, with $p_0=1$. Then
     $$
     p_k X_{:,k}=A^k X_{:,0}-\sum_{j=0}^{k-1}p_j A^{k-1-j} F_{:,j}.
     $$

## Proof

### Shift powers and the determinant test

For a shift $W(v)$ of dimension $q\ge 1$, its $k$th power sends $e_j$ to
$$
\left(\prod_{t=0}^{k-1} v_{(j+t)\bmod q}\right)e_{j+k}.
$$
For $k=0$ this is the identity by the empty product convention. Applying one more shift multiplies the coefficient by $v_{(j+k)\bmod q}$ and advances the index by one. This proves the formula by induction. At $k=q$, addition by $j$ permutes the residues modulo $q$, so the product is the full cycle product. Thus $B^n=\beta I_n$ and $A^m=(\prod_i w_i) I_m$. Since $nh=m(n/d)$, we get $C^h=(A^m)^{n/d}=\gamma I_m$.

For any complex scalar $b$, put $Q_b=\sum_{a=0}^{h-1}b^{h-1-a}C^a$. The checked argument uses the geometric-sum identity for commuting ring elements, applied to $C$ and $bI_m$, which commute because $bI_m$ is scalar. In this case expansion gives successive terms $b^{h-1-a}C^{a+1}-b^{h-a}C^a$. Their sum is
$$
Q_b(C-bI_m)=C^h-b^h I_m=(\gamma-b^h)I_m.
$$
With $b=\beta$ and $\gamma-\beta^h\ne 0$, division gives $P(C)(C-\beta I_m)=I_m$. Multiplicativity of the determinant makes the product of the two determinants equal to $1$, so $\det(C-\beta I_m)\ne 0$.

For the converse, suppose $\det(C-\beta I_m)\ne 0$ and $\gamma=\beta^h$. Over $\mathbb C$, a square matrix with nonzero determinant is invertible, so $D=C-\beta I_m$ is invertible. If $\beta=0$, then $D=C$ and $C^h=0$ because $h\ge 1$. A power of an invertible matrix is invertible, whereas the zero matrix in positive dimension is singular. This contradicts invertibility of $C^h$.

If $\beta\ne 0$, the geometric-sum identity gives $Q_{\beta} D=0$. Multiplying on the right by $D^{-1}$ gives $Q_{\beta}=0$. To compute its $(0,0)$ entry, observe that $C^a=A^{na}$ can have a nonzero $(0,0)$ entry only if $m\mid na$, by the shift power formula. Since $m/d$ and $n/d$ are coprime, $m\mid na$ implies $m/d\mid a$ by cancellation of $d$ and the coprime divisibility rule. For $1\le a<h$ this is impossible. The $a=0$ term therefore gives $(Q_{\beta})_{0,0}=\beta^{h-1}\ne 0$, another contradiction. This proves the equivalence.

### The product from displacement factors

Suppose first that $AX-XB=F$. For any integer $k\ge 0$, consecutive terms of the sequence $G_j=A^{k-j}XB^j$ for $0\le j\le k$ satisfy
$$
G_j-G_{j+1}=A^{k-1-j}(AX-XB)B^j=A^{k-1-j}FB^j
\qquad (0\le j<k).
$$
All displayed powers have nonnegative exponents on these ranges. Summing the differences gives $A^kX-XB^k=\sum_{j=0}^{k-1}A^{k-1-j}FB^j$. At $k=n$, the equality $B^n=\beta I_n$ identifies the left side with $(C-\beta I_m)X$.

Under the noncollision hypothesis, multiply this identity on the left by $P(C)$ and apply both sides to $x$. For each displacement factor and any vector $y$, $(g_\ell f_\ell^{\mathsf T})y=(f_\ell^{\mathsf T}y)g_\ell$, since its $i$th component is $\sum_t (g_\ell)_i(f_\ell)_t y_t$. Use $y=B^j x$ for the $j$th summand and distribute the remaining multiplication by $A^{n-1-j}$. This yields the stated formula.

### Recovery and the unrolled column identity

Column $j$ of $XB$ is $X(Be_j)=z_j X_{:,j+1}$. Thus the displacement equation gives
$$
z_j X_{:,j+1}=AX_{:,j}-F_{:,j}.
$$
For the recurrence, the initial condition gives $u_0=X_{:,0}$. If $u_k=X_{:,k}$ and $z_k=0$, then the supplied column gives $u_{k+1}=s_{k+1}=X_{:,k+1}$. If $z_k\ne 0$, divide the column equation by $z_k$ and substitute $u_k=X_{:,k}$. Induction now gives the recovery claim.

For the unrolled identity, multiply the column equation at $j=k\bmod n$ by $p_k$. Since $p_{k+1}=p_kz_k$, this gives
$$
p_{k+1}X_{:,k+1}=A(p_kX_{:,k})-p_kF_{:,k}.
$$
At $k=0$ the unrolled formula is $X_{:,0}=I_m X_{:,0}$. In the induction step the displayed recurrence multiplies the previous expression by $A$, raising each exponent by one, and subtracts $p_kF_{:,k}$. This last term is exactly the summand with $j=k$ and exponent zero in the new sum. The induction applies even when some $p_k=0$, since it uses multiplication only.

### The lower bound on entry reads

The two zero weight vectors give zero matrices, so every $X$ satisfies the displacement condition. If two matrices agree at every position queried during the run on the first matrix, the tree follows the same branches on both. Indeed, at a read node the equal values select the same subtree, and agreement holds at every position queried in that subtree on the first run. Induction on the tree then gives the same output, with a fixed return vector at a stop node.

Suppose that the run on the zero matrix omits a position $(i,j)$. Let $E$ have entry $1$ at $(i,j)$ and zeros elsewhere. Then $E$ agrees with the zero matrix at every read on the zero run, so the outputs coincide. Correctness instead gives the zero vector on the zero matrix and $E\mathbf 1_n=e_i$ on $E$. Coordinate $i$ distinguishes the outputs. Thus every position appears on the zero run. There are $mn$ distinct positions, and each occupies at least one place in the list of reads, as required.

## Lean statements

- `OMA.S_mo_245140.main` states the conjunction for all positive dimensions. `OMA.solution` proves that exact type, using `shiftZeroDisplacement` and `shiftQueryBound` for the first two conjuncts and the weighted-shift results for the remaining ones. [Lean statement](statement.lean) · [Lean proof](proof.lean)
- `weighted` encodes the cyclic shift, `arcWeight` gives the product along a cyclic sequence of steps, and `resolventPoly` defines the polynomial with the scalar inverse factor. `weightedPower` gives the entry formula for shift powers, `weightedCycle` gives a full turn, `shiftPowerClosed` gives $C^h=\gamma I_m$, and `shiftNoReturn` excludes a return to the starting index under $C^a$ for $0 < a < h$.
- `shiftGeometric` states the polynomial identity for any square matrix and scalar. `shiftResolve` gives a left inverse when the scalar difference is nonzero, and `shiftSpectrum` gives the determinant criterion, expressed using units of $\mathbb C$.
- `shiftTelescope` states the displacement identity for powers. `shiftOuter` computes the action of an outer product on a vector, and `shiftKrylov` gives the resulting product formula.
- `col` selects a column and `columnFrom` defines the recurrence from supplied columns. `shiftColumnRight` computes a column of $XB$, `shiftColumnStep` gives the one-step displacement equation, `shiftAnchored` proves recovery, and `shiftUnroll` proves the product-weighted column identity.
- `Access` describes deterministic entry-access trees, and `Access.output` and `Access.queries` give the output and the list of reads. `shiftZero` gives the zero shift, `shiftZeroDisplacement` gives zero displacement for every matrix under those shifts, `shiftAccessAgree` proves the agreement property, and `shiftQueryBound` gives the lower bound on reads.
