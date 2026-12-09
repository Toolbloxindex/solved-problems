# The nondegeneracy conjecture for networks with one conservation law and few reactants

**Theorem 1.** Let a mass-action network on $n\ge2$ species have stoichiometric rank $n-1$ and at most $n+1$ distinct reactant complexes. If its positive steady-state capacity is finite, then it equals its nondegenerate positive steady-state capacity.

**Theorem 2.** For every integer $n\ge2$, there is a mass-action network on $n$ species with $n$ directed reactions and stoichiometric rank $n-1$ whose positive and nondegenerate positive steady-state capacities are both $n$. The reactant molecularities can all be bounded by $2n$.

## 2. Positive flux ratios and class intersections

For each directed reaction with reactant $a\in\mathbb Z_{\ge0}^n$ and product $b\in\mathbb Z_{\ge0}^n$, write its contribution to the vector field as $k x^a(b-a)$, where $k>0$ and $x^a=\prod_i x_i^{a_i}$. Let $S$ be the span of the reaction vectors. In our setting $S=\ker\ell$ for some nonzero row vector $\ell$ and a positive class is a nonempty intersection of $\ell x=c$ with $x>0$. The positive and nondegenerate capacities are the respective suprema of the counts over all positive rates and all nonempty positive classes. Counts are of distinct points. A finite supremum is attained since the counts are nonnegative integers. We use $Df(x)|_S\colon S\to S$ to test nondegeneracy.

Fix a rate vector that has positive equilibria. Group its reactions by reactant and let $a_1,\ldots,a_m$ be the distinct reactants. Let $B_j$ be the sum of the rate-weighted reaction vectors with reactant $a_j$. The original family includes all fields
$$
f_k(x)=B\,(k_j x^{a_j})_{j=1}^m,\qquad k_j>0,
$$
by multiplying every original rate in group $j$ by $k_j$. The chosen original field has all multipliers equal to one.

If $\operatorname{rank}B<n-1$, consider the smooth map
$$
(w,x)\longmapsto ((w_j/x^{a_j})_{j=1}^m,\ell x),
\qquad w\in\ker B\cap\mathbb R_{>0}^m,\quad x\in\mathbb R_{>0}^n .
$$
Its nonempty domain has dimension $m-\operatorname{rank}B+n>m+1$. On a neighborhood of a point of maximum derivative rank, the constant-rank theorem produces a positive-dimensional fibre. Within a fibre, $x$ determines $w$, so the fibre gives infinitely many equilibria at one allowed rate vector and class. Hence under the finiteness hypothesis, the grouped matrix of any chosen field with a positive equilibrium has rank $n-1$. Its positive kernel then requires $m\ge n$.

Let $T\colon\mathbb R^n\to\mathbb R^{m-1}$ have rows $a_j-a_1$ for $j=2,\ldots,m$. Normalize the flux to have sum one. The equilibria at fixed $k$ correspond exactly to pairs $(w,x)$ satisfying
$$
 w\in P=\{w>0:Bw=0,\ \textstyle\sum_j w_j=1\},\qquad
 T\log x=\bigl(\log(w_j/w_1)-\log(k_j/k_1)\bigr)_{j=2}^m .
\tag{1}
$$
This follows by taking ratios of the monomial rates, and the normalized flux is uniquely determined by $x$. If $\operatorname{rank}T\le n-2$, one consistent $w$ in (1) gives a smooth manifold in $x$ of dimension at least two. The restriction of $\ell x$ to it either is locally constant everywhere or has a point with nonzero derivative. In both cases some compatibility class has infinitely many positive equilibria. Thus $\operatorname{rank}T$ is $n-1$ or $n$.

We record the differential of this description. At an equilibrium, put $v=(k_jx^{a_j})_j$ and let $W(x)=v/\sum_j v_j$. Since $Bv=0$, a perturbation $dx$ lies in $\ker Df_k(x)$ exactly when $dW$ lies in the tangent space of $P$. The map from the positive simplex to log ratios is a diffeomorphism, and its derivative sends $dW$ to $T\,d\log x$. Thus $\ker Df_k(x)$ in log coordinates is the preimage under $T$ of the tangent space of the log-ratio image of $P$. Whenever this kernel has dimension one, a class intersection is nondegenerate exactly when the derivative of $\ell x$ along the equilibrium curve is nonzero. Indeed, the kernel of $Df_k(x)|_S$ is $\ker Df_k(x)\cap\ker\ell$.

## 3. Two one-variable arguments

**Lemma 3.** Let $g$ be a nonconstant real analytic function on an open interval. If some level has at least $p$ distinct preimages for a positive integer $p$, then arbitrarily close levels have at least $p$ distinct regular preimages.

**Proof.** Choose pairwise disjoint neighborhoods of the $p$ points. A zero of odd order of $g-y$ contributes at least one nearby preimage for levels $y+\varepsilon$ and $y-\varepsilon$. A zero of even order contributes at least two nearby preimages on the side specified by the sign of its first nonzero term. In each neighborhood the derivative has no other zero after shrinking it. For all sufficiently small $\varepsilon>0$, the sum of the counts at the two perturbed levels is at least $2p$, and the counted preimages are regular. $\square$

Suppose next that $\operatorname{rank}T=n-1$ and choose a primitive integer generator $q$ of $\ker T$. For each consistent $w$, (1) describes a curve $x_i=A_i z^{q_i}$, with $A_i>0$ and $z>0$. A diagonal rescaling $x_i\mapsto d_i x_i$ is realized in the same reaction network by replacing each rate with reactant $a_j$ by its value divided by $d^{a_j}$. Its normalized flux is unchanged.

**Lemma 4.** For a fixed $q$ and $\ell$, write the class equation of a monomial curve as
$$
 \sum_e C_e z^e=0,\qquad
 C_e=\sum_{q_i=e}\ell_i A_i\ (e\ne0),\qquad
 C_0=\sum_{q_i=0}\ell_i A_i-c .
\tag{2}
$$
Ignore nonzero exponents with no nonzero $\ell_i$. For every other nonzero exponent, allow its coefficient the signs of the nonzero $\ell_i$ in that group. Allow both signs at exponent zero. Let $V$ be the largest number of sign changes in increasing exponent order among these choices. Every nonidentically zero class equation (2) has at most $V$ positive roots counted with multiplicity. For any finite collection of these monomial curves, one common positive diagonal rescaling and one class level give exactly $V$ distinct simple positive roots on each curve.

**Proof.** If the coefficients of a group have one allowed sign, that is the actual sign. Mixed groups can also cancel, and the constant coefficient can vanish. Inserting a sign at a zero position cannot reduce the number of sign changes. Multiplying by a power of $z$ gives an ordinary polynomial, so Descartes' rule gives the stated upper bound on the number of positive roots, counted with multiplicity.

Choose a sign pattern with $V$ variations. For each nonzero exponent group, rescale species of the chosen sign by one and the other species by a common small positive factor. Because there are finitely many curves and all $A_i$ are positive, the resulting coefficient has the chosen sign on each curve. Choose a common $c$ of sufficiently large magnitude and the appropriate sign to give the prescribed constant sign on each curve. Denote the resulting coefficients for curve $h$ by $D_{h,e}$. Now additionally multiply species in exponent group $e$ by $R^{-e^2}$, where $R>1$. The constant group and $c$ stay fixed. At $z=R^{2e}$, the ratio of the absolute value of any term of exponent $f\ne e$ to the absolute value of the $e$ term is
$$
 \left|D_{h,f}/D_{h,e}\right|R^{-(f-e)^2}.
$$
For sufficiently large $R$, the sign at each such test point on every curve is the prescribed sign. Each sign change gives a distinct positive root between consecutive test points. The bound counting multiplicity ensures that all these roots are simple. $\square$

## 4. Proof of Theorem 1

The zero-capacity case follows from $0\leq \mathrm{cap}_{\mathrm{nondeg}}\leq \mathrm{cap}_{\mathrm{pos}}$. Take a maximizing rate vector and class if the positive capacity is nonzero. Such a choice exists because the capacity is a finite integer. Form the grouped matrix $B$ of that field as in §2. We have $m\in\{n,n+1\}$, $\dim P=m-n$ and $\operatorname{rank}T\in\{n-1,n\}$.

If $m=n$, the normalized flux $P$ consists of one point and (1) gives a monomial curve. The differential description in §2 shows that $\ker Df_k(x)$ is one-dimensional and tangent to this curve. Finiteness excludes an identically zero class equation. Lemma 4 gives a rate vector and class with at least the maximizing count of simple intersections, all nondegenerate.

If $m=n+1$ and $\operatorname{rank}T=n$, the set $P$ is parametrized by an open interval with $w(t)$ affine in $t$, and (1) determines an analytic parametrization $x(t)$. The normalized flux recovers $t$ from $x$, so the parametrization is injective with nonzero derivative. The differential description gives $\ker Df_k(x)$ equal to the curve's tangent. The function $g(t)=\ell x(t)$ is nonconstant by finiteness. Lemma 3 produces at least the maximizing number of nondegenerate intersections by changing only the class.

Finally suppose $m=n+1$ and $\operatorname{rank}T=n-1$. Choose a nonzero affine relation $u$ on the reactants, so $\sum_j u_j=0$ and $\sum_j u_j a_j=0$. Equation (1) is consistent at $t$ exactly when
$$
 H(t)=\sum_j u_j\log w_j(t)=\sum_j u_j\log k_j .
\tag{3}
$$
The right-hand side can take any real value by changing a multiplier with $u_j\ne0$. At each solution of (3) the corresponding equilibria form a monomial curve with the same exponent vector $q$. Distinct solutions give disjoint curves because the normalized flux is unique. If $H$ is constant, choose multipliers for its value. Solving (1) by a fixed linear right inverse on the image of $T$, and adding arbitrary multiples of $q$, gives a two-dimensional smooth equilibrium surface. Its parametrization is an immersion because normalized flux recovers $t$ and varying the kernel coordinate gives a nonzero tangent at fixed $t$. As in §2, some class then contains infinitely many equilibria. Hence $H$ is nonconstant.

If the maximizing class meets $p$ of these curves, then it has at most $pV$ equilibria by (2). Apply Lemma 3 to the $p$ associated points of (3). Choose multipliers for the nearby level with at least $p$ regular flux solutions. At any such solution the tangent to the log-ratio image of $P$ has nonzero pairing with the affine relation, since its pairing is $H'(t)$. Its intersection with $\operatorname{im}T$ is therefore zero. By §2 the ambient field kernel is exactly the tangent of the monomial curve. Apply Lemma 4 to these $p$ curves. The common diagonal rescaling preserves their normalized flux parameters and (3), since $\sum_j u_j a_j=0$. Thus the $pV$ simple intersections are nondegenerate and the maximizing count is achieved. $\square$

For exactly $n$ directed reactions and rank $n-1$, the same argument gives a direct classifier of finite and infinite capacity. If there is no positive flux in the stoichiometric kernel, both capacities are zero. With positive flux, the equilibrium log space at one choice of rates has dimension $n-\operatorname{rank}T$, where now $T$ uses the directed reactions in order, even if a reactant repeats. Rank below $n-1$ forces infinite positive capacity. At rank $n-1$, every positive base point is attainable by choosing rates for the positive kernel ray. An identically zero class equation can occur exactly when each nonzero exponent group has either no nonzero $\ell_i$ or has coefficients of both signs. The necessity follows by linear independence of powers. For sufficiency, choose positive base coordinates that cancel in each group separately and use $c$ to cancel the constant. In all remaining cases the two capacities equal $V$.

## 5. Proof of Theorem 2

Let $P_n(z)=\prod_{i=1}^{n}(z-i)$, and for $1\le i\le n$ let $A_i>0$ and $\ell_i\in\{-1,1\}$ be the magnitude and sign of its $z^i$ coefficient. Put $q=(1,2,\ldots,n)$. Write $e_i$ for the standard coordinate vectors. For $1\le j<n$, define reaction vectors $v_j=e_{j+1}-(\ell_{j+1}/\ell_1)e_1$, and put $v_n=-\sum_{j<n}v_j$. These vectors span $\ker\ell$, their sum is zero, and none vanishes.

Let $h=(1,\ldots,1,2)$, $a_1=h$, and $a_j=h+j e_1-e_j$ for $2\le j\le n$. Use the reactions $a_j\to a_j+v_j$. Each reactant and product is nonnegative. For $j<n$, the vector $v_j$ subtracts at most one unit from coordinate $1$ and only adds to coordinate $j+1$. In $v_n$ the first entry is $0$ or $-1$ because the signs alternate, and every other entry is $-1$. The extra unit in the last coordinate of $h$ makes the last product nonnegative as well. The largest reactant molecularity is $2n$.

The source differences span $q^\perp$, since each is orthogonal to $q$ and they are linearly independent. At rates $k_j=A^{-a_j}$ the positive equilibria are exactly $x_i=A_i z^i$ because the kernel of the stoichiometric matrix is spanned by the all-ones vector. In the class $\ell x=-P_n(0)$ the equation is $P_n(z)=0$. Its $n$ positive roots are simple and hence give nondegenerate intersections by §2. For every choice of rates, (2) has degree $n$ with nonzero leading coefficient because the exponents are $1,\ldots,n$ and $\ell_n\ne0$. This gives the capacity upper bound $n$. $\square$

See the accompanying paper for the primary-source references and [REPLAY.md](REPLAY.md) for verification.
