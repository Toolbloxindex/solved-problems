# Counterexample to the modeled vertical-tensor identity with common rational weights on contact generators of horizontal degree zero at the base origin for the trivial scalar bundle over $\mathbb R^2$ with sole nonzero connection coefficient $\Gamma^0_{11}=x_0$

## Source and exact scope

David Saunders’s problem in *Lepage Equivalents and the Variational Bicomplex* asks whether global vertical tensors can be used to define global homotopy operators. This supporting result concerns the coefficient identity for one coordinate model of a vertical-tensor series, evaluated at the origin for the bundle and connection below. [Source problem](https://arxiv.org/abs/2309.01594)

Statement from LeftToSolve's open-math-agents repository (commit 64ac41e570e1bd2b504c06b02c1f314cff7ab6cc).

The trivial scalar bundle over $\mathbb R^2$ has base coordinates $x_0,x_1$. The coefficient $\Gamma^0_{11}=x_0$ is smooth everywhere, and the connection is symmetric because its only nonzero coefficient has equal lower indices. Each $I=(i_0,i_1)\in\mathbb N^2$ labels a contact generator $\theta_I$ of horizontal degree zero, with order $|I|=i_0+i_1$.

Every choice of rational weights shared by all the generators gives a wrong coefficient at the origin for at least one input and output pair. This applies in particular to the displayed weight sequence in the Lean statement.

**Counterexample.** Use the trivial scalar bundle over $\mathbb R^2$ with sole nonzero connection coefficient $\Gamma^0_{11}=x_0$. Let $c_{I,J,r}$ be the coefficient at the origin of $\theta_J$ in term $r$ of the modeled series applied to the horizontal differential of $\theta_I$, before weighting. For every $a\colon\mathbb N\to\mathbb Q$, there exist indices $I,J\in\mathbb N^2$ of contact generators of horizontal degree zero such that

$$
\sum_{r=0}^{|I|}a(r)c_{I,J,r}\ne\delta_{I,J},
$$

where $\delta_{I,J}$ is $1$ for $I=J$ and $0$ otherwise. In particular this holds for $a(r)=(-1)^r/((r+2)r!)$.

## Proof

### Computing the coefficients at the origin

Let $e_0=(1,0)$ and $e_1=(0,1)$ as indices. A term has a contact index, a symmetric tensor monomial in the coordinate vectors, a horizontal factor (either absent or $dx^j$), and a rational monomial in $x_0$. All the operations below extend by linearity.

For a lower index $K=(k_0,k_1)$ of order $s+1$, let $C_s^h(K)$ be the symmetrized connection jet with upper direction $h$. In order one, $C_0^h(K)$ is $1$ for $K=e_h$ and $0$ otherwise. The recurrence for $|K|=s+2$ is

$$
C_{s+1}^h(K)=
\sum_{\substack{j\in\{0,1\}\\ k_j>0}}
\frac{k_j}{s+2}
\left(
\partial_{x_j}C_s^h(K-e_j)
+\sum_{k=0}^1\Gamma^h_{jk}C_s^k(K-e_j)
\right).
$$

The factor $k_j/(s+2)$ is the fraction of the lower slots in direction $j$. Differentiation in $x_1$ gives zero, and the sole connection multiplication is by $x_0$ when $(h,j,k)=(0,1,1)$.

Write $V$ for the vertical operation, $D$ for the covariant horizontal differential, and $B$ for contraction. The coefficient calculation uses the following rules.

- On a term with contact index $L=(\ell_0,\ell_1)$, $V$ sums over nonzero $K\le L$ coordinatewise and over output directions $h$. The summand changes the contact index to $L-K$, inserts a coordinate vector in direction $h$, and multiplies the coefficient by $\binom{\ell_0}{k_0}\binom{\ell_1}{k_1} C_{|K|-1}^h(K)$. The binomial factors count the choices of contact indices to remove in the two directions.
- On a term of horizontal degree zero, $D$ adds the horizontal factor $dx^j$ in each direction $j$. For each direction it contributes the shift of the contact index by $e_j$, the derivative of the coefficient in $x_j$, and the connection action on every tensor slot. Each vector in direction $k$ contributes a replacement by a vector in direction $h$ multiplied by $\Gamma^h_{jk}$.
- On a term with $dx^j$, $B$ removes that factor and one tensor vector in direction $j$, multiplying by the number of such vectors. If there are no such vectors, the contribution is zero.

Starting from $\theta_I$ with coefficient $1$ and no tensor or horizontal factors, apply $D$, then $V$ a total of $r+1$ times, then $B$, and finally apply $B\circ D$ a total of $r$ times. The first contraction leaves tensor degree $r$. Each subsequent $B\circ D$ reduces the tensor degree by one and returns the horizontal degree to zero. The coefficient $c_{I,J,r}$ sums the constant terms for contact index $J$ after all these operations. The first $D$ raises the contact order to $|I|+1$, and every application of $V$ lowers it by at least one, so only $0\le r\le |I|$ can contribute.

### Four incompatible identities

Lean evaluates the nine rational coefficients in the table. The domain of the computation is precisely the four listed pairs $(I,J)$ with $0\le r\le |I|$ for each pair.

| $I$ | $J$ | $r=0$ | $r=1$ | $r=2$ |
| --- | --- | ---: | ---: | ---: |
| $(0,0)$ | $(0,0)$ | $2$ | — | — |
| $(1,0)$ | $(1,0)$ | $3$ | $6$ | — |
| $(2,0)$ | $(2,0)$ | $4$ | $16$ | $48$ |
| $(0,2)$ | $(0,0)$ | $1/3$ | $10$ | $48$ |

For example, the off-diagonal entry at $r=0$ comes from deleting the whole contact index after the first $D$. The two resulting terms of $D\theta_{(0,2)}$ have contact indices $(1,2)$ and $(0,3)$ with horizontal factors $dx^0$ and $dx^1$, respectively. Contraction therefore selects $C_2^0((1,2))$ and $C_2^1((0,3))$, each with binomial factors equal to one. The recurrence gives $C_1^0((0,2))=x_0$ and $C_1^1(K)=0$ for every $K$ of order two. Thus $C_2^0((1,2))=\frac13\partial_{x_0}x_0=1/3$, and $C_2^1((0,3))=0$.

Suppose the identity holds for all input and output indices. These four pairs belong to its domain. Expanding their finite sums using the table and evaluating $\delta_{I,J}$ gives the following equations, with $a_r=a(r)$. Lean checked this normalization at each of the four pairs.

$$
\begin{aligned}
2a_0&=1,\\
3a_0+6a_1&=1,\\
4a_0+16a_1+48a_2&=1,\\
\tfrac13 a_0+10a_1+48a_2&=0.
\end{aligned}
$$

The first three equations successively force $a_0=1/2$, $a_1=-1/12$, and $a_2=1/144$. Substitution gives $1/6-5/6+1/3=-1/3$ on the left of the fourth equation. This contradicts its required value of zero. Lean closes the proof by linear arithmetic on these same four equations. The displayed sequence $(-1)^r/((r+2)r!)$ takes the forced values for $r=0,1,2$, so its weighted coefficient for $(I,J)=((0,2),(0,0))$ is $-1/3$ at the origin.

## Lean statements

- `OMA.S_arxiv_2309_01594.connectionJet` defines the symmetrized connection jets for this connection. The definitions `vertical`, `horizontalDifferential`, `contract`, and `atOrigin` in the same namespace implement the operations and the evaluation at the origin. The definition `coefficient` combines them to give $c_{I,J,r}$.
- `OMA.S_arxiv_2309_01594.IsHomotopyOnContactGenerators` is the all-indices coefficient identity for a given weight sequence. The type of `OMA.S_arxiv_2309_01594.main` asserts that the identity holds with `proposedWeight`, the displayed sequence $(-1)^r/((r+2)r!)$. [Lean statement](statement.lean)
- `arxiv_2309_01594_no_weights` derives a contradiction from the identity for any rational weight sequence. `OMA.disproof` applies this result to `proposedWeight` to negate the type of `main`. [Lean proof](proof.lean)
