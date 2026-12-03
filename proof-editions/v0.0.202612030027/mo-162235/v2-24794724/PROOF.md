# A counterexample to Parseval’s integral identity for Laplace transforms on the open right half-plane

## Source and exact scope

In MathOverflow problem 162235, “Parseval's theorem,” out of orbit asks whether the two operational-calculus Parseval integrals must be equal if both converge, in the setting where one or both Laplace transforms are described as analytic only on the open right half-plane. [MathOverflow problem 162235](https://mathoverflow.net/questions/162235)

The Lean statement credited to @max-otc asserts that the two Parseval integrals are equal if both converge, for locally Lebesgue integrable originals on $[0,\infty)$ whose Laplace integrals converge at every parameter in the open right half-plane. The formal hypothesis leaves analytic continuation across the boundary unspecified. The two Parseval integrals evaluate the transforms at positive real arguments, and their lower and upper cutoffs tend independently to $0$ from above and to $\infty$. The counterexample satisfies all the convergence hypotheses absolutely. The boundary argument below establishes in prose that both transforms are holomorphic on the open right half-plane and that one has a singularity at $0$. The same witnesses therefore answer the source problem.

**Counterexample.** There exist functions $f,\varphi\colon\mathbb R\to\mathbb C$ that are locally Lebesgue integrable on $[0,\infty)$, transforms $F,\Phi\colon\mathbb C\to\mathbb C$, and $I,J\in\mathbb C$ such that for every $p\in\mathbb C$ with $\operatorname{Re}p>0$,

$$
\lim_{T\to\infty}\int_0^T f(x)e^{-px}\,dx=F(p),
\qquad
\lim_{T\to\infty}\int_0^T \varphi(x)e^{-px}\,dx=\Phi(p),
$$

and

$$
\lim_{\substack{\varepsilon\to0^+\\ T\to\infty}}
\int_{\varepsilon}^{T} f(x)\Phi(x)\,dx=I,
\qquad
\lim_{\substack{\varepsilon\to0^+\\ T\to\infty}}
\int_{\varepsilon}^{T} \varphi(x)F(x)\,dx=J,
\qquad I\ne J.
$$

The witnesses below satisfy $I=J+1$.

## Proof

### The two families of intervals

For every integer $i\ge0$, put

$$
c_i=(i+1)^2,\qquad d_i=2i+1,\qquad r_i=e^{-2i-2},
\qquad s_i=d_i e^{i^2},\qquad t_i=e^{-c_i}.
$$

Use intervals $S_i=(s_i,s_i(1+r_i)]$ and $U_i=(t_i,t_i(1+r_i)]$. They lie in $(0,\infty)$ and have positive lengths. Each family is pairwise disjoint. Indeed, for $i<j$ we have $j^2-i^2\ge1$ and $d_i<d_j$. Using $1+r_i\le2\le e$ gives $s_i(1+r_i)\le 2d_i e^{i^2}<d_j e^{j^2}=s_j$. Also,

$$
c_j-c_i=(j-i)(i+j+2)\ge i+j+2>1,
$$

so $t_j(1+r_j)\le2e^{-c_j}\le e^{1-c_j}<t_i$.

On each $S_i$ give Lebesgue measure the constant density $1/|S_i|$, where $|S_i|=s_i r_i$ is the interval length, and give it density zero outside their union $S$. Write $d\mu(x)=\rho_S(x)\,dx$ for this measure. Define $d\nu(y)=\rho_U(y)\,dy$ analogously on $U=\bigcup_j U_j$, with $|U_j|=t_jr_j$. The densities are measurable since the intervals are Borel and disjoint. Each measure is a countable sum of probability measures, one on each interval, and is sigma finite since the intervals have mass one and the complement has mass zero. For any integrable function with respect to either measure, integrating it against that measure is equivalent to multiplying it by the corresponding density and integrating with respect to Lebesgue measure. Integrability transfers because the integrals of the norms agree by the same density formula.

Set $a_i=(-1)^i e^{c_i}$ and $b_j=(-1)^j e^{-c_j}$. Define the originals by

$$
f(x)=
\begin{cases}
a_i/|S_i| & x\in S_i,\\
0 & x\notin S,
\end{cases}
\qquad
\varphi(y)=
\begin{cases}
b_j/|U_j| & y\in U_j,\\
0 & y\notin U.
\end{cases}
$$

Write $i(x)$ and $j(y)$ for the indices of the respective intervals, assigning index zero off the respective unions. Both index maps are measurable, since each index fiber is an interval, with the complement of the union added to the fiber of zero.

### Approximating the product kernel

Put $W_{ij}(x,y)=e^{c_i-c_j-xy}$ for real $x,y$. For $x\in S_i$ and $y\in U_j$, the kernel with respect to $\mu$ and $\nu$ is

$$
K(x,y)=a_i b_j e^{-xy}=(-1)^{i+j}W_{ij}(x,y).
$$

Define $M(x,y)=\mathbf 1_{i(x)=j(y)}-\mathbf 1_{i(x)=j(y)+1}$ and $E=K-M$, using the index maps to define $K$ on all pairs as well. These functions are measurable, since the indices are measurable with countable ranges and the factor $e^{-xy}$ is continuous. We prove that on $S_i\times U_j$,

$$
|E(x,y)|\le 8e^{-(i+j)/2}.
$$

Multiplying by the sign $(-1)^{i+j}$ reduces this to bounding the distance of $W_{ij}$ from $1$ when $i=j$ or $i=j+1$, and its distance from $0$ elsewhere.

The interval bounds and the definitions give

$$
s_it_j\le xy\le s_it_j(1+r_i)(1+r_j),\qquad
s_it_j=d_i e^{i^2-c_j},\qquad c_i-i^2=d_i.
$$

We use $e^u\ge 1+u$, in particular $0\le1-e^{-u}\le u$ for $u\ge0$. This also gives $d_i\le2e^i$, hence $d_i e^{-2i}\le2e^{-i}$.

- If $i=j$, then $s_it_i=d_i e^{-d_i}$, so $xy\le 4d_i e^{-2i}\le8e^{-i}$. Thus $|W_{ii}-1|=1-e^{-xy}\le8e^{-i}$.
- If $i=j+1$, then $c_j=i^2$, so $s_it_j=c_i-c_j=d_i$. Both $r_i$ and $r_j$ are at most $e^{-2i}$, and $r_ir_j\le r_i$ since $r_j\le1$. Therefore $(1+r_i)(1+r_j)\le1+3e^{-2i}$ and $0\le xy-d_i\le3d_i e^{-2i}\le6e^{-i}$. This gives $|W_{ij}-1|=1-e^{-(xy-d_i)}\le6e^{-i}\le8e^{-(i+j)/2}$.
- If $i<j$, then $c_j-c_i\ge i+j+2$ and $xy>0$. This gives $W_{ij}\le e^{-(i+j)/2}$.
- If $i>j+1$, put $A=i^2-c_j=c_{i-1}-c_j$. The separation inequality gives $A\ge i+j+1$, in particular $A\ge i+j$. Since $d_i\ge2$, we have

  $$
  xy\ge d_i e^A\ge d_i(1+A)\ge d_i+2A.
  $$

  As $c_i-c_j=d_i+A$, the exponent of $W_{ij}$ is at most $-A\le -(i+j)/2$.

### The two iterated integrals

The function $x\mapsto e^{-i(x)/2}$ is integrable for $\mu$, with integral $\sum_{i\ge0}e^{-i/2}$ by the countable sum of the interval measures. The series converges because its ratio is $e^{-1/2}<1$. The same holds for $y\mapsto e^{-j(y)/2}$ under $\nu$. The bound for $E$ holds almost everywhere under $\mu\times\nu$, and its right side is a product of integrable nonnegative functions. Tonelli's theorem gives the integral of this product as the product of the two finite integrals times $8$. Thus $E$ is absolutely integrable on the product. For every $y\in U$ the same bound also gives integrability of $E(\cdot,y)$ with respect to $\mu$.

For fixed $y$ with index $j$, the function $M(\cdot,y)$ agrees $\mu$-almost everywhere with $\mathbf 1_{S_j}-\mathbf 1_{S_{j+1}}$. Its integral is zero, since both intervals have mass one. For fixed $x$ with index $i>0$, the function $M(x,\cdot)$ agrees $\nu$-almost everywhere with $\mathbf 1_{U_i}-\mathbf 1_{U_{i-1}}$, also of integral zero. If $i=0$, the function instead agrees with $\mathbf 1_{U_0}$ and has integral one. All these sections of $M$ are integrable.

Use Lean's convention that a whole-space integral has value zero when its integrand is nonintegrable. Define

$$
L_0(x)=\int K(x,y)\,d\nu(y),\qquad R_0(y)=\int K(x,y)\,d\mu(x).
$$

Fubini's theorem applies to $E$ by its measurability and absolute integrability on the product. It gives integrable marginals for $E$, with equal integrals in the two orders. From $K=E+M$ and the section calculations, the marginal $L_0$ equals the corresponding marginal of $E$ plus $\mathbf 1_{S_0}$, $\mu$-almost everywhere, and $R_0$ equals its corresponding marginal of $E$, $\nu$-almost everywhere. Consequently both marginals of $K$ are integrable and

$$
\int L_0\,d\mu=\int R_0\,d\nu+1.
$$

For later use, every section $K(\cdot,y)$ with $y\in U$ is integrable because both $E(\cdot,y)$ and $M(\cdot,y)$ are integrable.

### Existence of the Laplace transforms

Fix $p\in\mathbb C$ with $\sigma=\operatorname{Re}p>0$. On $U_j$ the modulus of $b_j e^{-py}$ is $e^{-c_j-\sigma y}\le e^{-j/2}$, since $y>0$ and $(j+1)^2\ge j/2$. This gives integrability against $\nu$ by the geometric series above.

For the other original, choose $y\in U$ with $y<\sigma$. Such a $y$ exists because $e^{c_j}\ge1+c_j\ge j+1$ and the right endpoint of $U_j$ is at most $2/(j+1)$, which is less than $\sigma$ for any $j$ with $j+1>2/\sigma$. If this $y$ is in $U_j$, then for $x\in S_i$,

$$
|a_i e^{-px}|=e^{c_i-\sigma x}\le e^{c_i-xy}
=e^{c_j}|K(x,y)|.
$$

The right side is integrable against $\mu$ by the section property just proved. The density formula now gives Lebesgue integrability of $f(x)e^{-px}$ and $\varphi(x)e^{-px}$ on $\mathbb R$. Taking $p=1$ and multiplying by the continuous, locally bounded function $e^x$ gives local integrability of both originals, including at the origin.

Define $F(p)=\int_{\mathbb R} f(x)e^{-px}\,dx$ and $\Phi(p)=\int_{\mathbb R}\varphi(x)e^{-px}\,dx$, using the same convention as for the marginals. Only values with $\operatorname{Re}p>0$ occur in the hypotheses on their transforms. For such $p$ the integrands vanish on $(-\infty,0]$, and restricting them to $(0,T]$ gives pointwise convergence to the full integrand with its absolute value as an integrable bound. Dominated convergence gives the required Laplace limits.

### Identification of the Parseval integrals

At real $x\in S_i$, the density formula for $\Phi(x)$ gives

$$
f(x)\Phi(x)
=\rho_S(x)\int a_i b_{j(y)}e^{-xy}\,d\nu(y)
=\rho_S(x)L_0(x).
$$

At real $y\in U_j$, the density formula for $F(y)$ gives $\varphi(y)F(y)=\rho_U(y)R_0(y)$, using $e^{-yx}=e^{-xy}$. Each equality also holds off its respective union because both sides are zero there. The integrability of the marginals gives absolute Lebesgue integrability of both products, with integrals $\int L_0\,d\mu$ and $\int R_0\,d\nu$.

For either product, its restriction to $(\varepsilon,T]$ is bounded in absolute value by the integrable absolute value of the full product. For each positive argument the indicators of these intervals are eventually one as the cutoffs tend independently to $0^+$ and $\infty$. For nonpositive arguments the product vanishes. The interval integral equals the integral of the restriction once $\varepsilon<T$, which holds eventually since $\varepsilon<1\le T$ eventually. Dominated convergence gives the joint limit since the cutoff filter has a countable base, for example $0<\varepsilon<1/n$ and $T\ge n$ for positive integers $n$. The two limits are therefore the whole-line Lebesgue integrals, whose difference is $1$ by the marginal calculation.

### Analyticity and the singularity at zero

For either original, the weighted integrability proved above supplies a uniform integrable bound on each compact subset of the open right half-plane. Indeed, if the real parts on that subset are at least $\eta>0$, then for $x\ge0$ the absolute value of the integrand is bounded by the absolute value of the original times $e^{-\eta x}$. This gives continuity by dominated convergence. It also permits interchanging the Laplace integral with a contour integral around any triangle in the half-plane. The contour integral of $p\mapsto e^{-px}$ is zero for each $x$, so Morera's theorem gives holomorphy of both transforms.

To examine $F$ at zero, set $p_j=2t_j$ and $q_j=t_j(1+r_j)\in U_j$. Then $q_j\le p_j$ and $p_j\to0^+$. By absolute convergence and the density formula,

$$
(-1)^j e^{-c_j}F(p_j)
=\sum_{i\ge0}(-1)^{i+j}\int_{S_i} W_{ij}(x,p_j)\,d\mu(x).
$$

For $i\notin\{j,j+1\}$, monotonicity in the positive second argument gives $W_{ij}(x,p_j)\le W_{ij}(x,q_j)\le 8e^{-(i+j)/2}$. Since each interval has mass one, the sum of the absolute values of these terms is bounded by $8e^{-j/2}\sum_{i\ge0}e^{-i/2}$, which tends to zero.

On $S_j$ we have $0\le xp_j\le4s_jt_j=4d_j e^{-d_j}\le8e^{-j}$. Thus $W_{jj}(x,p_j)=e^{-xp_j}$ tends uniformly to $1$, and its integral over $S_j$ tends to $1$. On $S_{j+1}$ we have $xp_j\ge2s_{j+1}t_j=2d_{j+1}$ and $c_{j+1}-c_j=d_{j+1}$. The integrand in that term is bounded by $e^{-d_{j+1}}$, so the term tends to zero. Together these estimates give $(-1)^j e^{-c_j}F(p_j)\to1$. Hence $|F(p_j)|\to\infty$, ruling out a holomorphic extension through $p=0$.

## Lean statements

- `OMA.S_mo_162235.HasLaplace` expresses local integrability on $[0,\infty)$ and the truncated Laplace limit at every $p$ with positive real part. `OMA.S_mo_162235.HasImproperIntegral` expresses the independent two-cutoff limit. `OMA.S_mo_162235.main` is the universal equality under these hypotheses whose type is refuted. [Lean statement](statement.lean)
- In `OMA.P_mo_162235`, `sBoxes`, `tBoxes`, and `Boxes.original` specify the intervals and their weighted originals. `Boxes.mass_cell` gives each interval mass one, and `Boxes.mass_eq_density` identifies the sum of interval measures with the measure given by the corresponding density. [Lean proof](proof.lean)
- `weight_estimate` bounds the unsigned kernel on every interval pair. `error_bound` transfers this estimate to the signed error, and `error_integrable` proves absolute integrability of that error on the product. `row_model` and `column_model` compute the model's section integrals. `marginal_results` establishes integrability of the two kernel marginals and the difference of one between their integrals. [Lean proof](proof.lean)
- `a_weighted` and `b_weighted` prove weighted integrability throughout the open right half-plane. `has_transform` gives the Laplace hypotheses. `left_formula` and `right_formula` identify the Parseval products with the marginals multiplied by the densities. `interval_limit` proves the truncation limit by dominated convergence, and `has_improper` specializes it to independent cutoffs. The final declaration `OMA.disproof` applies these facts to negate the type of `OMA.S_mo_162235.main`. [Lean proof](proof.lean)
