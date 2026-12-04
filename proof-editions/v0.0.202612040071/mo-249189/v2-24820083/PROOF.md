# Constructing abstract Wiener measure by Prokhorov's theorem

## Source and exact scope

The MathOverflow problem asks for a construction of abstract Wiener spaces that applies Prokhorov's theorem directly. The problem text comes from the LeftToSolve API, which credits Alex M. for the problem. The Lean formulation comes from the upstream repository at commit `2f1913ab295b81b19a1b0abef910f8bd41528582` (statement credited to @romechenko). [MathOverflow problem](https://mathoverflow.net/questions/249189)

Write $i:H\to B$ for a continuous linear map from a real Hilbert space to a real Banach space, and equip $B$ with its Borel measurable structure. For a finite family $u=(u_j)_{j=1}^d$ in $H$, let $\gamma_i(u)$ be the law on $B$ of $\sum_{j=1}^d Z_j i(u_j)$, where the $Z_j$ are independent real standard Gaussians. The empty family gives the point mass at zero. Write $N(0,s)$ for the centered real Gaussian with **variance** $s\ge0$, with $N(0,0)$ the point mass at zero. The dual $B^*$ consists of continuous real linear functionals, and dual norms are operator norms.

The measurable-norm condition on $i$ means that for every $\varepsilon>0$ there is a finite orthonormal family $u$ in $H$ such that every finite orthonormal family $v$ perpendicular to each vector in $u$ satisfies
$$
\gamma_i(v)\{b\in B:\|b\|_B>\varepsilon\}\le\varepsilon.
$$

Given a continuous linear injection with dense range from a separable real Hilbert space into a separable real Banach space, the theorem assumes that the injection satisfies the measurable-norm condition. It chooses nested finite-dimensional subspaces that approximate the Hilbert space and control Gaussian tails on their orthogonal complements. Their Gaussian laws are uniformly tight and have compact weak closure. They converge weakly to the unique Borel probability measure under which each continuous linear functional has a centered Gaussian law with variance equal to the square of its operator norm after restriction along the injection.

This gives the construction requested in Gross's measurable-norm setting. When a separable Hilbert space is completed in a continuous measurable norm, the canonical injection is continuous and has dense range. The image of a countable dense subset of the Hilbert space is dense in the completion, so the target separability hypothesis holds. The specified marginals give the canonical cylindrical Gaussian law on every finite list of functionals, since its joint characteristic function is obtained by applying the marginal formula to their linear combinations.

**Theorem.** Let $H$ be a separable real Hilbert space and $B$ a separable real Banach space with its Borel measurable structure. For every continuous linear injection $i:H\to B$ with dense range satisfying the measurable-norm condition above, there exist dimensions $d_n\in\mathbb N$ and orthonormal families $u_n=(u_{n,j})_{j=1}^{d_n}$ for all $n\in\mathbb N$, including $n=0$, with the following properties. Put $S_n=\operatorname{span}_{\mathbb R}\{u_{n,j}:1\le j\le d_n\}$ and $\mu_n=\gamma_i(u_n)$.

- The subspaces $S_n$ are increasing and $\bigcup_n S_n$ is dense in $H$.
- For every $\varepsilon>0$ there is an $n$ such that for every $m\in\mathbb N$ and every orthonormal family $v=(v_j)_{j=1}^m$ in $S_n^\perp$,
  $\gamma_i(v)\{b\in B:\|b\|_B>\varepsilon\}\le\varepsilon$.
- The laws $\mu_n$ are uniformly tight, meaning that for every $\eta>0$ there is a compact $K\subseteq B$ with $\mu_n(B\setminus K)\le\eta$ for all $n$. The closure of $\{\mu_n:n\in\mathbb N\}$ in the space of Borel probability measures with the weak topology is compact.
- There is exactly one Borel probability measure $\mu$ on $B$ such that for every $L\in B^*$,
  $$
  L_*\mu=N\bigl(0,\|L\circ i\|_{H^*}^2\bigr).
  $$
  The sequence $(\mu_n)$ converges weakly to every Borel probability measure satisfying this identity.

## Proof

### An exhaustion with controlled tails

By separability choose a dense sequence $(a_k)_{k\ge0}$ in $H$. For each $k$ use the measurable-norm hypothesis at $2^{-k}$ to choose a witnessing orthonormal family $e_k$. Let $S_n$ be the span of the points $a_k$ and all the vectors of $e_k$ for $k<n$. These are increasing finite-dimensional subspaces, with $S_0=\{0\}$ and dense union because $a_k\in S_{k+1}$. Each finite-dimensional inner product space has an orthonormal basis, which gives the required family $u_n$ in $H$.

Given $\varepsilon>0$, take $k$ with $2^{-k}<\varepsilon$. A family perpendicular to the basis of $S_{k+1}$ is perpendicular to all of $S_{k+1}$ by linearity of the inner product, hence to $e_k$. The event that the norm exceeds $\varepsilon$ is contained in the event that it exceeds $2^{-k}$. The latter has probability at most $2^{-k}$ by the choice of $e_k$. This proves the claimed tail bound.

### Gaussian laws on nested subspaces

For a probability measure $\rho$ on $B$, define its characteristic function on the dual by
$$
\widehat\rho(L)=\int_B \exp(\mathrm i L(b))\,d\rho(b),\qquad L\in B^*,
$$
where $\mathrm i$ is the imaginary unit. The map defining $\gamma_i(u)$ is continuous, so its pushforward of the product Gaussian measure is a Borel probability measure. Integrating against the product law, linearity of $L$ writes the integrand as a product of the one-coordinate exponentials. The product integral formula and the standard real Gaussian characteristic function $t\mapsto\exp(-t^2/2)$ give
$$
\widehat{\gamma_i(u)}(L)=\exp\left(-\tfrac12\sum_j L(i(u_j))^2\right).
$$
For two probability measures, the characteristic function of their product pushed forward by addition is the product of their characteristic functions. Indeed, addition is continuous, and $\exp(\mathrm i L(b+c))$ factors into the two coordinate exponentials. All the integrands in these product formulas are bounded. We use the characteristic-function uniqueness theorem on a separable Banach space with its Borel structure. It says that two probability measures with equal characteristic functions at every continuous real linear functional are equal. Here $B$ is complete and separable as required.

Fix $L\in B^*$. The Riesz representation theorem applies to $L\circ i$ on the real Hilbert space $H$. It gives $x\in H$ with $L(i(y))=\langle x,y\rangle$ for all $y\in H$ and $\|x\|_H=\|L\circ i\|_{H^*}$. For a finite-dimensional subspace $S$ with orthonormal basis $u$, the orthogonal projection $P_Sx$ is $\sum_j\langle x,u_j\rangle u_j$. Indeed, the sum lies in $S$ and its difference from $x$ is perpendicular to the basis and therefore to $S$. A vector in $S$ with this property is unique since the difference of two candidates belongs to $S\cap S^\perp=\{0\}$. Orthonormality gives
$$
\sum_j L(i(u_j))^2=\|P_Sx\|_H^2.
$$

If $S\subseteq T$ are finite-dimensional, let $W=T\cap S^\perp$. The difference $P_Tx-P_Sx$ lies in $T$ and is perpendicular to $S$, because both projections have the same inner products as $x$ with vectors in $S$. Subtracting this difference from $x$ gives $(x-P_Tx)+P_Sx$, which is perpendicular to $W$. Thus $P_Tx-P_Sx=P_Wx$. The two terms in $P_Tx=P_Sx+P_Wx$ are orthogonal, so the squared norms add.

Now take $n\le m$ and let $w$ be an orthonormal basis of $W=S_m\cap S_n^\perp$, finite-dimensional as a subspace of $S_m$. Put $\nu_{n,m}=\gamma_i(w)$. The projection identity shows that the exponent for $\mu_m$ is the sum of those for $\mu_n$ and $\nu_{n,m}$ at every $L$. By the product formula and uniqueness, $\mu_m$ is the law of the sum of independent vectors with laws $\mu_n$ and $\nu_{n,m}$. In particular, for each $r>0$ the exhaustion's tail bound gives a single $n$ such that for every $m\ge n$ this representation has
$$
\nu_{n,m}\{b:\|b\|_B>r\}\le r.
$$

### Uniform tightness

Fix $r>0$ and choose $n$ as above. Every Borel probability measure on the complete separable metric space $B$ is tight. For each $j\le n$, choose a compact $K_j\subseteq B$ with $\mu_j(B\setminus K_j)\le r$. The union $D=\bigcup_{j=0}^n K_j$ is compact. Cover it by finitely many open balls of radius $r$, and let $C_r$ be the union of the closed balls of radius $2r$ at the same centers. If $b\in D$ and $\|c\|_B\le r$, the triangle inequality gives $b+c\in C_r$. Thus for $m\le n$, $\mu_m(B\setminus C_r)\le r$. For $m>n$, a pair whose sum lies outside $C_r$ has first coordinate outside $D$ or second coordinate of norm greater than $r$. Under the product law these events have probabilities $\mu_n(B\setminus D)\le r$ and $\nu_{n,m}\{b:\|b\|_B>r\}\le r$. The union bound gives
$$
\mu_m(B\setminus C_r)\le 2r\qquad\text{for all }m.
$$

For any finite $\eta>0$ take $r_k=(\eta/4)2^{-k}$ for $k\ge0$ and form $K=\bigcap_{k\ge0}C_{r_k}$. Each $C_{r_k}$ is closed as a finite union of closed balls, so $K$ is complete as a closed subset of $B$. For every $\delta>0$, choose $k$ with $2r_k<\delta$. The finitely many centers for $C_{r_k}$ cover $K$ by open balls of radius $\delta$, so $K$ is totally bounded. A complete, totally bounded metric space is compact. Countable subadditivity now gives
$$
\mu_m(B\setminus K)\le\sum_{k\ge0}2r_k
=\frac{\eta}{2}\sum_{k\ge0}2^{-k}=\eta
$$
for every $m$. Lean also permits infinite tolerance, for which the empty compact set suffices.

Prokhorov's theorem now applies to the uniformly tight family of Borel probability measures on the complete separable metric space $B$. It gives compactness of the family's closure in the weak topology on probability measures.

### Identification of the weak limit

For every $x\in H$, $P_{S_n}x\to x$ in norm. Given $\delta>0$, choose $y$ in the dense union within $\delta$ of $x$. If $y\in S_N$, then $y\in S_n$ for every $n\ge N$. Orthogonal projection minimizes the distance to $S_n$, since the residual is perpendicular to $P_{S_n}x-y$, so $\|x-P_{S_n}x\|_H\le\|x-y\|_H<\delta$ for those $n$. Consequently, for the Riesz representative of $L\circ i$ the formula for $\widehat\mu_n$ gives
$$
\widehat\mu_n(L)\longrightarrow\exp\bigl(-\|L\circ i\|_{H^*}^2/2\bigr).
$$

For fixed $L$, the integrand defining $\widehat\rho(L)$ is continuous and has modulus one. Its integral is therefore continuous for weak convergence, by the bounded continuous test function characterization applied to its real and imaginary parts. Compactness of the weak closure gives a cluster point of the sequence, by intersecting the nested closed closures of its tails inside that compact set. For each $L$, continuity makes the characteristic-function value at a cluster point a cluster value of the scalar sequence. That sequence converges, so the value equals the displayed limit. Characteristic-function uniqueness gives exactly one probability measure with these values. If the sequence failed to converge to it, infinitely many terms would lie outside some open neighborhood of it. Those terms would have a cluster point in the closed complement within the compact closure. This would also be a cluster point of the original sequence, contradicting uniqueness.

Finally, write $q(L)=\|L\circ i\|_{H^*}^2$. The real characteristic function of $L_*\mu$ at $t\in\mathbb R$ equals $\widehat\mu(tL)$ by integration under the pushforward. Since $(tL)\circ i=t(L\circ i)$, the norm gives $q(tL)=t^2q(L)$. Thus this real characteristic function is $\exp(-t^2q(L)/2)$, which is that of $N(0,q(L))$, including $q(L)=0$. Uniqueness of characteristic functions on $\mathbb R$ gives the required pushforward identities. Conversely, if these identities hold for a probability measure, evaluating the real characteristic function of each pushforward at $1$ yields the specified values on the dual. Hence the existence, uniqueness, and convergence established through characteristic functions give exactly the conclusions of the theorem.

## Lean statements

- `OMA.S_mo_249189.finiteGaussian` defines the finite Gaussian law by pushing a product of standard real Gaussian measures forward under the finite linear sum.
- `OMA.S_mo_249189.HasMeasurableNorm` states the finite orthonormal witness condition for every positive tolerance.
- `OMA.S_mo_249189.main` states existence of the orthonormal exhaustion with the tail bound, uniform tightness and compact weak closure of its laws, and existence, uniqueness, and weak convergence for the specified Gaussian marginals. [Lean statement](statement.lean)
- `wiener_basis` and `wiener_exhaustion` supply finite orthonormal bases and construct the increasing dense exhaustion with its tail bound.
- `wiener_charFun`, `wiener_charFun_map`, `wiener_charFun_add`, `wiener_charFun_spec`, and `wiener_charFun_unique` give the finite Gaussian formula, the pushforward and addition rules, the equivalence with Gaussian marginals, and uniqueness from values on the dual.
- `wiener_projection_coeff`, `wiener_projection_unique`, `wiener_variance`, `wiener_variance_split`, and `wiener_projection_tendsto` establish the projection identities and convergence used to compute variances. `wiener_gaussian_split` and `wiener_gaussian_charFun_tendsto` deduce the independent increment law for a pair of nested subspaces and the limiting characteristic functions.
- `wiener_coupling_bound`, `wiener_finite_cover`, and `wiener_tight` give the tail estimate for a sum, the uniform finite ball cover at each radius, and the compact set estimate. `wiener_continuous_charFun` and `wiener_weak_limit` identify the weak limit through the dual characteristic functions.
- `OMA.solution` proves the type of `OMA.S_mo_249189.main`, applying Prokhorov's theorem between the tightness estimate and the weak limit argument. [Lean proof](proof.lean)
