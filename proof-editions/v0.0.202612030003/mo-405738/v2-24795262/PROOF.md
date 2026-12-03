# Adjoining a reflection while keeping the subgroup finite in an affine Coxeter group

## Source and exact scope

[MathOverflow problem](https://mathoverflow.net/questions/405738) (2021). A reflection means a conjugate of a simple generator.

**Theorem.** Let $W$ be a Coxeter group of rank $n\ge3$ whose Coxeter diagram is connected and whose real Coxeter Gram matrix is positive semidefinite and singular. Let $t_1,\ldots,t_n$ be distinct reflections generating $W$. If $H=\langle t_1,\ldots,t_{n-2}\rangle$ is finite, then there exists a reflection $r\in\langle t_{n-1},t_n\rangle$ such that $\langle H,r\rangle$ is finite.

## Proof

### The linear representation and its radical

Let $V=\mathbb R^n$ have the simple root basis $e_1,\ldots,e_n$ and let $B$ be the symmetric form given by the Coxeter Gram matrix. The standard geometric representation $\rho$ sends each simple reflection to $x\mapsto x-2B(e_i,x)e_i$. It preserves $B$ and fixes its radical pointwise.

The radical is a line spanned by a vector $\delta$ with strictly positive coordinates. To see this, take a nonzero vector in the kernel of the Gram matrix. Replacing its coordinates by their absolute values cannot increase its quadratic form, since all off-diagonal entries are nonpositive. Positive semidefiniteness then puts the resulting nonnegative vector in the kernel as well. If it has a zero coordinate, the kernel equation forces every coordinate at an adjacent diagram vertex to be zero. Connectedness would force all its coordinates to vanish. Thus it gives a strictly positive $\delta$. Subtracting a multiple of $\delta$ from any vector in the kernel makes one coordinate vanish, and the same absolute-value argument shows that this difference is zero.

### Choosing one of the last reflections

For each $t_i$, choose a root $a_i$ obtained by applying $\rho$ of a conjugating element to the corresponding simple root. Then $\rho(t_i)a_i=-a_i$ and $\rho(t_i)x-x$ is always a multiple of $a_i$. The span of the $a_i$ contains every displacement $\rho(g)x-x$, since such displacements for products add after changing the input and the $t_i$ generate $W$. In particular it contains $-2e_j$, the displacement of $e_j$ under its simple reflection. Therefore the $n$ vectors $a_i$ form a basis of $V$.

Average a simple-coordinate functional over the finite group $H$ to obtain an $H$-invariant functional $L$. It has $L(\delta)>0$ because $\delta$ is fixed, and $L(a_i)=0$ for $i\le n-2$ because $t_i$ reverses $a_i$. Hence at least one of the last two coordinates of $\delta$ in the basis $(a_i)$ is nonzero. Call that index $k$ and let $F$ be the $k$th coordinate functional in this basis. Each $t_i$ with $i\ne k$ preserves $F$, since its displacements are multiples of $a_i$ and $F(a_i)=0$. Take $r$ to be the other of the last two reflections. Then $J=\langle H,r\rangle$ preserves $F$, and $F(\delta)\ne0$.

### Finiteness of the resulting subgroup

The quadratic form $x\mapsto B(x,x)+F(x)^2$ is positive definite because $F$ is nonzero on the one-dimensional radical. Let $\|\cdot\|$ be the resulting norm. The group $J$ acts by isometries of this norm. Write $\lambda$ for the sum of the simple-root coordinates. In the geometric representation, any nonidentity element $g$ takes some simple root $e_i$ to a negative root. This is the Coxeter root-sign criterion. A last simple reflection in a reduced word for $g$ is a right descent, so its simple root has nonpositive coordinates after applying $g$. In particular $\lambda(\rho(g)e_i)\le0$, whereas $\lambda(e_i)=1$.

The tuples $(\rho(g)e_i)_{i=1}^n$ for $g\in J$ lie in a bounded set. They are uniformly separated. For distinct $g,h\in J$, apply the preceding sign criterion to $g^{-1}h$ to choose $i$. Then $|\lambda(\rho(g^{-1}h)e_i-e_i)|\ge1$. Because $g$ is an isometry, this implies $\|\rho(h)e_i-\rho(g)e_i\|\ge 1/\|\lambda\|$, where $\|\lambda\|$ is the operator norm. A bounded set in a finite-dimensional normed space contains only finitely many uniformly separated tuples, since its closure can be covered by finitely many balls of smaller diameter than their separation. Thus $J$ is finite.

## Lean statements

- `OMA.S_mo_405738.main` states the problem. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030012/results/mo-405738/statement.lean).
- `OMA.solution` proves that statement. [Proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030012/results/mo-405738/proof.lean).
