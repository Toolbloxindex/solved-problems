# Closed-walk formula for nonnegative integer moments of $D^H T D$ with finite deterministic complex square matrix $T$ and i.i.d. centered circular complex Gaussian diagonal $D$ of nonnegative variance

## Source and exact scope

On 9 November 2013, John Stark asked how to compute the matrix moments $\mathbb E[(D^H T D)^k]$ for a circulant Toeplitz matrix $T$ and a diagonal matrix $D$ with independent, identically distributed centered circular complex Gaussian entries. He asked whether the moments have a formula in the spectrum of $T$. [MathOverflow problem](https://mathoverflow.net/questions/147419)

The Lean statement comes from the upstream repository at commit `8a5995342b329b7b31eefe4bb7efc9bc9d5a011f` (statement credited to @DanielSiwecki). The theorem is a supporting result for the problem. Its entrywise formula applies to the circulant Toeplitz matrices in the problem and leaves the requested spectral formulation unresolved.

Take any finite deterministic complex square matrix. Scale its columns by independent centered circular complex Gaussians of the same nonnegative variance and its rows by the corresponding conjugates. The expectation of every nonnegative integer power of the resulting matrix is diagonal. To obtain a diagonal entry, sum over closed walks of the specified length starting at its index. Multiply the matrix entries along each walk, with one variance factor per step and, for each vertex, the factorial of the number of departures from that vertex.

**Theorem.** For all integers $d,k\geq 0$, let $V=\{i\in\mathbb Z:0\leq i<d\}$, let $T$ be any fixed complex matrix indexed by $V\times V$, and let $v\geq 0$ be real. Draw the $2d$ real coordinates $(X_\ell,Y_\ell)_{\ell\in V}$ from the product of $2d$ copies of $N(0,v/2)$, parametrized by variance. At $v=0$ each coordinate law is the point mass at zero. Set $Z_\ell=X_\ell+\mathrm i Y_\ell$, so $\mathbb E|Z_\ell|^2=v$, and set $D=\operatorname{diag}(Z_\ell)_{\ell\in V}$. With $D^H$ denoting the conjugate transpose of $D$, for every $i,j\in V$,
$$
\mathbb E\!\left[((D^H T D)^k)_{ij}\right]=
\begin{cases}
v^k\displaystyle\sum_{\substack{a=(a_0,\ldots,a_k)\in V^{k+1}\\a_0=a_k=i}}
\left(\prod_{q=0}^{k-1} T_{a_q,a_{q+1}}\right)
\left(\prod_{\ell\in V} m_\ell(a)!\right), & i=j,\\
0, & i\ne j,
\end{cases}
$$
where $m_\ell(a)=\#\{q:0\le q<k,\ a_q=\ell\}$. A walk is any sequence of vertices with the prescribed endpoints, with repetitions allowed. The conventions are $A^0=I$, $v^0=1$ also at $v=0$, $0!=1$, an empty product is $1$, and an empty sum is $0$.

## Proof

### Moments of one Gaussian pair

Let $(X,Y)$ have the product law of two copies of $N(0,v/2)$, write $Z=X+\mathrm iY$, and put $M_{m,n}=\mathbb E[\overline{Z}^{\,m}Z^n]$ for $m,n\geq 0$. All these monomials are integrable. The real Gaussian absolute moment theorem gives $\mathbb E|X|^r,\mathbb E|Y|^r<\infty$ for each positive integer $r$ at variance $v/2$. For $r=m+n>0$ the absolute value of the monomial is bounded by
$$
|Z|^r\le (|X|+|Y|)^r
\le 2^r\bigl(|X|^r+|Y|^r\bigr).
$$
The second bound follows by taking the larger of $|X|$ and $|Y|$. At $r=0$ the monomial is constant, and the law is a probability measure.

Negation preserves the centered real Gaussian law, and simultaneous negation of the two coordinates therefore preserves their product law. Under this transformation the monomial is multiplied by $(-1)^{m+n}$. When $m+n$ is odd, invariance of the integral gives $M_{m,n}=-M_{m,n}$, so $M_{m,n}=0$.

For equal exponents the monomial is the real quantity $(X^2+Y^2)^m$ embedded in $\mathbb C$. At $v=0$ the product law is the point mass at $(0,0)$, so the expectation is $1$ at $m=0$ and $0$ at $m>0$. Suppose now that $v>0$. The one-dimensional Gaussian density formula applies since $v/2>0$. If $C$ is the square of that density at zero, then the joint density is $C\exp(-(x^2+y^2)/v)$ by multiplication of the two densities. The densities are measurable and finite everywhere, so integration against the product law can be written as integration against this density with respect to planar Lebesgue measure. Its dependence on $x^2+y^2$ also gives the circular symmetry in the source convention.

The polar-coordinate integral formula uses $r>0$ and $-\pi<\theta<\pi$, omitting only a Lebesgue-null ray in the plane, and supplies the Jacobian factor $r$. Since $(r\cos\theta)^2+(r\sin\theta)^2=r^2$, the product integral in radius and angle gives
$$
\mathbb E[(X^2+Y^2)^m]
= C B\int_0^\infty r^{2m+1} e^{-r^2/v}\,dr,
\qquad B=\int_{-\pi}^{\pi}1\,d\theta.
$$
The angular integral is finite, and the radial integral is finite by the following evaluation. The map $r\mapsto r^2$ is injective on $(0,\infty)$ and maps it onto itself, with inverse given by the positive square root. Its derivative there is $2r>0$, so change of variables yields
$$
\int_0^\infty r^{2m+1}e^{-r^2/v}\,dr
=\tfrac12\int_0^\infty t^m e^{-t/v}\,dt
=\tfrac12 v^{m+1}m!.
$$
The second equality uses the Gamma integral with shape $m+1>0$ and rate $1/v>0$, and $\Gamma(m+1)=m!$. The product Gaussian law has total mass one, so setting $m=0$ in the polar formula gives $CBv/2=1$. Substituting this normalization gives $v^m m!$ for the real moment. The real-to-complex linear inclusion commutes with the integral of this integrable real function, and hence $M_{m,m}=v^m m!$ for all $v\geq 0$.

### Expansion and factorization over vertices

For any complex matrix $A$ on $V$, $(A^k)_{ij}$ is the sum of the edge products $\prod_{q=0}^{k-1} A_{a_q,a_{q+1}}$ over $a_0=i$, $a_k=j$. At $k=0$ there is exactly one walk if $i=j$ and none otherwise, which gives the identity matrix. For the induction step, expand $(A^{k+1})_{ij}=\sum_{b\in V}A_{ib}(A^k)_{bj}$ and apply the formula to $(A^k)_{bj}$. Prepending $i$ to a walk from $b$ to $j$ gives a walk of length $k+1$ from $i$ to $j$, and removing the first vertex recovers the term uniquely.

For a walk $a$, define its arrival count $n_\ell(a)=\#\{q:0\le q<k,\ a_{q+1}=\ell\}$ and its deterministic weight $w(a)=\prod_{q=0}^{k-1}T_{a_q,a_{q+1}}$. Since $D$ is diagonal, the entry $(D^H T D)_{ij}$ is $\overline{Z_i}\,T_{ij} Z_j$. Thus each step contributes a conjugate Gaussian at the departure vertex and a Gaussian at the arrival vertex. Commutativity of complex multiplication lets us group the factors by vertex to obtain the walk term
$$
w(a)\prod_{\ell\in V}\overline{Z_\ell}^{\,m_\ell(a)} Z_\ell^{\,n_\ell(a)}.
$$
Grouping the $2d$ coordinates into pairs gives the product of the pair laws over vertices. To see the measure identity, take a measurable coordinate rectangle in the original sample space with coordinate sets $S_{\ell,0},S_{\ell,1}$. Its preimage under the inverse grouping map is the rectangle with vertex sets $S_{\ell,0}\times S_{\ell,1}$. The pair product law assigns it the product of all $2d$ individual Gaussian probabilities, which is the defining mass under the original coordinate product law. The grouping and its inverse are measurable by their coordinate formulas, and measurable rectangles determine the product probability measure.

Each walk term is integrable because the individual monomials are integrable in their vertex variables and a finite product of such functions is integrable under the product law. Finite-sum linearity therefore moves the expectation through the walk sum. The product integral formula for the independent vertex pairs gives the walk's expected contribution as
$$
w(a)\prod_{\ell\in V} M_{m_\ell(a),n_\ell(a)}.
$$

### Endpoint counts

Counting all positions $0,\ldots,k$ in two ways gives
$$
m_\ell(a)+\mathbf 1_{a_k=\ell}=n_\ell(a)+\mathbf 1_{a_0=\ell}.
$$
If $i\ne j$, a walk from $i$ to $j$ has $m_i(a)=n_i(a)+1$, so $m_i(a)+n_i(a)=2n_i(a)+1$ is odd. Its expected contribution vanishes by the odd moment at vertex $i$. Thus the entire off-diagonal sum is zero, including when there are no walks.

If $i=j$, the endpoint indicators agree for every vertex, so $m_\ell(a)=n_\ell(a)$. The equal-exponent formula now gives the factor $v^{m_\ell(a)}m_\ell(a)!$ at each vertex. Every departure position contributes to exactly one count, so $\sum_{\ell\in V}m_\ell(a)=k$. The product of the variance powers is therefore $v^k$, which is common to the closed walks. This gives the stated diagonal formula.

## Lean statements

- `OMA.S_mo_147419.Samples`, `OMA.S_mo_147419.sampleMeasure`, `OMA.S_mo_147419.z`, and `OMA.S_mo_147419.scaled` define the sample space, Gaussian product law, complex coordinate, and matrix $D^H T D$. `OMA.S_mo_147419.closedWalkMoment` defines the closed-walk sum with its variance and factorial weights.
- `mo147419_pair`, `mo147419_c`, and `mo147419_monomial` define the law of one real coordinate pair, its complex value, and the mixed monomial. `mo147419_integrable` proves integrability, and `mo147419_odd` proves the odd-total-degree vanishing. `mo147419_pdf` factors the planar density into its constant and radial parts, `mo147419_radial` evaluates the radial integral, and `mo147419_realMoment_pos`, `mo147419_realMoment`, and `mo147419_even` give the radial moments at positive variance, at all nonnegative variances, and in complex monomial form, respectively.
- `mo147419_walk_expand` expands a matrix power. `mo147419_count` counts occurrences of a vertex, `mo147419_count_shift` relates departure and arrival counts, `mo147419_count_sum` sums the counts over vertices, and `mo147419_prod_counts` groups products by those counts. `mo147419_equiv` and `mo147419_preserving` give the measurable regrouping of coordinates and its measure identity. `mo147419_walk_factor` factors a scaled walk term into its deterministic weight and its vertex monomials.
- `OMA.S_mo_147419.main` states the entrywise moment identity. `OMA.solution` proves that same statement using the declarations above.

In `mo147419_equiv`, Lean checks coordinate recovery at both values of the coordinate index in $\operatorname{Fin}(2)$. At $0$ the inverse retrieves the first entry of the pair and at $1$ it retrieves the second. The numeral checks establish $2\ne 0$ in $\mathbb N$, $\mathbb R$, $\mathbb C$, and the nonnegative reals.

[Lean statement](statement.lean) · [Lean proof](proof.lean)
