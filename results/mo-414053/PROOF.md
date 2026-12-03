# A counterexample to nontrivial Fourier type for asymptotic-$\ell_2$ Banach spaces

## Source and exact scope

The MathOverflow problem asks whether asymptotic-$\ell_2$ estimates with respect to a normalized basis force Fourier type $p$ for at least one $1<p<2$. The problem allows conditional and unconditional bases. The source problem is credited in the catalogue to JWP_HTX. [MathOverflow problem 414053](https://mathoverflow.net/questions/414053)

The declaration proved here is the statement from LeftToSolve's open-math-agents repository (commit 7f5e0bbdd1037c502ba75c1568f45719830447b6). It gives a single complex Banach space with a normalized Schauder basis in which the norm of a sum of $n$ successive blocks is comparable to the Euclidean norm of their individual norms whenever the blocks start at index at least $n$. The comparison constants are independent of $n$ and the blocks. In that same space, at each exponent strictly between $1$ and $2$, the Fourier transform fails to be bounded from $L_p$ to $L_{p'}$ even on integrable inputs. This answers the problem in the negative.

The basis is indexed by $\mathbb N=\{0,1,\ldots\}$. A normalized Schauder basis $(b_k)$ has $\|b_k\|=1$ for every $k$, and each vector has a unique sequence of complex coefficients whose initial partial sums converge to it. Blocks use consecutive half-open intervals of integer indices and allow zeros. For a usual successive block sequence, one may take the left endpoints of the blocks as interval starts, put any gaps into the intervals with zero coefficients, and end the last interval just after the final support. In the other direction, deleting zero blocks leaves both sums unchanged. If any blocks remain, the first remaining support starts at an index at least as large as the original number of blocks, so the shorter sequence still satisfies the source’s start-index condition.

For $1<p<2$, write $p'=p/(p-1)$ for the Hölder conjugate. On the real line with Lebesgue measure, the Lean definition tests the estimate $\|\widehat f\|_{L_{p'}}\leq C\|f\|_{L_p}$ for Bochner integrable $f\in L_p(\mathbb R;X)$, using $\widehat f(s)=\int_{\mathbb R}e^{-\mathrm{i}st}f(t)\,dt$ and allowing extended norms. A bounded Fourier transform on all of $L_p(\mathbb R;X)$ would give the same estimate on $L_1\cap L_p$, so failure there suffices for the source problem.

**Counterexample.** There exist a complex Banach space $X$, a normalized Schauder basis $(b_k)_{k\in\mathbb N}$ of $X$, and constants $C_1,C_2>0$ satisfying the following estimates. For every $n\in\mathbb N$, every nondecreasing $m\colon\mathbb N\to\mathbb N$ with $n\leq m(0)$, and every $c\colon\mathbb N\to\mathbb C$, set $z_j=\sum_{m(j)\leq k<m(j+1)}c(k)b_k$ for $0\leq j<n$. Then

$$
C_1\left(\sum_{j<n}\|z_j\|^2\right)^{1/2}
\leq \left\|\sum_{j<n}z_j\right\|
\leq C_2\left(\sum_{j<n}\|z_j\|^2\right)^{1/2}.
$$

For the same $X$, every real $p$ with $1<p<2$ and every finite real $C\geq0$ admit a Bochner integrable $f\in L_p(\mathbb R;X)$ with $\|\widehat f\|_{L_{p'}} > C\|f\|_{L_p}$.

## Proof

### Uniform copies of $\ell_1^n$ obstruct Fourier type

Suppose a complex Banach space contains, for every $n\geq1$, vectors $x_0,\ldots,x_{n-1}$ with $\|x_i\|\leq D$ for a fixed $D\geq0$ and

$$
\left\|\sum_{i<n}a_i x_i\right\|\geq\sum_{i<n}|a_i|
\qquad(a_i\in\mathbb C).
$$

Fix $p>1$ and assume the Fourier bound holds with constant $C$. Define $f(t)=x_j$ on $[j,j+1)$ for $0\leq j<n$, and set $f(t)=0$ elsewhere. The intervals are measurable, disjoint, and of length one, so this simple function belongs to $L_1\cap L_p$ and $\|f\|_{L_p}\leq D n^{1/p}$ by comparison with the scalar function $D\mathbf{1}_{[0,n)}$.

Linearity of the Bochner integral gives $\widehat f(s)=\sum_{j<n}\alpha_j(s)x_j$, where $\alpha_j(s)=\int_j^{j+1}e^{-\mathrm{i}st}\,dt$. The scalar integrand is continuous and bounded on each interval. For $0\leq s<1$, factor out $e^{-\mathrm{i}sj}$, which has modulus one. On $[j,j+1)$ the real part of the remaining integrand is $\cos(s(t-j))\geq 1-(s(t-j))^2/2\geq 1/2$. Integrating the real part and using that it is at most the modulus gives $|\alpha_j(s)|\geq 1/2$. The lower $\ell_1$ estimate then gives $\|\widehat f(s)\|\geq n/2$ on the unit interval $[0,1)$. Comparing the output pointwise with the scalar function $(n/2)\mathbf{1}_{[0,1)}$ and applying the assumed bound gives

$$
\frac n2\leq C D n^{1/p}.
$$

This would imply $n^{1-1/p}\leq 2CD$ for every positive integer $n$. Since $1-1/p>0$, any integer $n>(2CD+1)^{1/(1-1/p)}$ contradicts the inequality. We construct the space with $D=2$.

### A norm defined by finite trees

Let $W_l(k)\geq0$ be a family of weights indexed by $l,k\in\mathbb N$. We first leave the weights arbitrary. For a finite set $A\subseteq\mathbb N$, a complex sequence $x$, and a weight $v$, write

$$
E_v(A,x)=\frac{\left(\sum_{k\in A}\sqrt{v(k)}\,|x(k)|\right)^2}{\sum_{k\in A}v(k)},
$$

with value zero when the denominator vanishes. Define the value $F_T(A,x)$ of a finite tree $T$ recursively.

- A coordinate node at $k$ gives $|x(k)|^2$ if $k\in A$, and zero otherwise.
- A weight leaf with label $l$ gives $E_{W_l}(A,x)$.
- A cut node with interval $I=[a,b)\cap\mathbb N$ and child $T'$ gives $F_{T'}(A\cap I,x)$.
- A join node uses a nondecreasing $m\colon\mathbb N\to\mathbb N$ and $n\leq m(0)$. For the intervals $I_j=[m(j),m(j+1))\cap\mathbb N$ and children $T_j$, it gives $\frac14\sum_{j<n}F_{T_j}(A\cap I_j,x)$.

On the finitely supported sequences $c_{00}(\mathbb N;\mathbb C)$ put

$$
\|x\|^2=\sup_{(T,r)} F_T([0,r)\cap\mathbb N,x),
$$

where $T$ ranges over the trees just defined and $r$ ranges over $\mathbb N$. All values are nonnegative and at most $\sum_{k\in A}|x(k)|^2$. The weight-leaf bound is Cauchy–Schwarz, and the join bound uses disjointness of the child intervals and the factor $1/4$. The coordinate and cut bounds follow from the definition. Thus the supremum is finite. Each square root of a value is a seminorm. At a coordinate or weight leaf this follows from the complex triangle inequality, since the square root at a weight leaf divides a nonnegative weighted sum of moduli by the square root of the total weight on $A$ when that weight is positive. It is zero when the total weight is zero. At a cut it follows from the child's seminorm. At a join it follows from the finite Euclidean triangle inequality on the list of children's square-root values. The norm is the supremum of these seminorms, since square root preserves suprema of bounded nonnegative sets. This gives the triangle inequality and absolute homogeneity. Coordinate nodes give $|x(k)|\leq\|x\|$ for each $k$, so this is a norm. The coordinate bound together with the sum-of-squares upper bound gives $\|e_k\|=1$ for the unit coordinate vectors.

Let $X$ be the norm completion, with $b_k$ the image of $e_k$. The completion is a complex Banach space and the canonical linear inclusion is isometric with dense range. The coordinate evaluations extend continuously to $X$ by the bound just proved and the completeness of $\mathbb C$. Each value is monotone in the coordinate moduli, directly at the two kinds of leaves and by recursion at cuts and joins. Hence each initial partial-sum operator $P_N$, formed using the first $N$ coordinate evaluations and basis vectors, is contractive on $c_{00}$ and, by continuity and density, on $X$. For a finitely supported $y$, $P_N y=y$ once $[0,N)$ contains its support. Then $\|P_N x-x\|\leq2\|x-y\|$, which gives convergence by density. Applying the continuous $k$th coordinate to any convergent basis expansion recovers its $k$th coefficient, since all partial sums with $N>k$ have that coordinate. Thus $(b_k)$ is a normalized Schauder basis.

### The two-sided block estimate

We use two properties of $F_T$. First, shrinking $A$ by removing coordinates on which $x$ vanishes can only increase the value. At a weight leaf the numerator stays fixed and the denominator decreases. If the smaller denominator is zero, the unchanged numerator is zero as well. The coordinate case is immediate, and intersections and nonnegative sums propagate the inequality through cuts and joins.

Second, if disjoint finite sets $P_j$ cover $A$, then

$$
F_T(A,x)\leq\sum_j F_T(A\cap P_j,x).
$$

For a weight leaf let $u_j=\sum_{k\in A\cap P_j}\sqrt{W_l(k)}|x(k)|$ and $v_j=\sum_{k\in A\cap P_j}W_l(k)$. Terms with $v_j=0$ have $u_j=0$ and contribute zero. Cauchy–Schwarz applied to $\sqrt{v_j}$ and $u_j/\sqrt{v_j}$ for $v_j>0$ gives $(\sum_j u_j)^2\leq(\sum_j v_j)(\sum_{v_j>0}u_j^2/v_j)$. If all $v_j=0$, the leaf bound is zero on both sides. A coordinate node counts its coordinate in exactly one piece if present. At cuts and joins the same partition applies to each intersected domain, giving the result by induction.

Take $n,m$ as in the counterexample and $x_j$ supported on $I_j=[m(j),m(j+1))\cap\mathbb N$. Write $z=\sum_{j<n}x_j$. Its coefficients agree with those of $x_j$ on $I_j$, and vanish outside their union. In any test $(T,r)$ for $z$, remove coordinates outside the union, then apply the partition inequality for the $I_j$. Each term is the value of $x_j$ on $[0,r)\cap I_j$. This interval value is at most $\|x_j\|^2$, since a cut node realizes it in the norm supremum. Taking the supremum gives $\|z\|^2\leq\sum_j\|x_j\|^2$.

For the other direction, for any $\eta>0$ choose tests $(T_j,r_j)$ with value at least $\|x_j\|^2-\eta$. Use the join with intervals $I_j$ and children obtained by cutting $T_j$ to $[0,r_j)$. Test the join on $[0,m(n))\cap\mathbb N$, which contains every $I_j$. Each child evaluates $z$ on $[0,r_j)\cap I_j$, where it equals $x_j$. Removing the other coordinates from the original test of $x_j$ can only increase its value. The join therefore gives $\|z\|^2\geq\frac14\sum_j(\|x_j\|^2-\eta)$. Letting $\eta$ decrease to zero and taking square roots gives the block estimate with $C_1=1/2$ and $C_2=1$. The isometric inclusion carries this estimate to the blocks of $(b_k)$ in $X$.

### Weights giving little mass to sparse sets

For a nondecreasing $g\colon\mathbb N\to\mathbb N$, define families $\mathcal S_h(g)$ of finite sets recursively. At depth zero they consist of the sets of size at most two. At depth $h+1$, a set $S$ belongs if there exist $q\in\mathbb N$ and $q$ sets in $\mathcal S_h(g)$ covering $S$, with $q\leq g(k)$ for every $k\in S$. Each family is closed under taking subsets, by the cardinality bound at depth zero and by retaining the same witnesses at larger depths. If $g\geq1$, sets of size at most two belong at every depth by using a single covering set at each step. Also, if $g(k)\leq g'(\phi(k))$ for all $k$, the image under $\phi$ of a depth-$h$ set for $g$ is a depth-$h$ set for $g'$. This follows by induction, using that images do not increase cardinality and that the images of the covering sets give a cover with the same $q$.

For any depth $h$, start $L\in\mathbb N$, and $\varepsilon>0$, there is a nonnegative probability weight $w$ supported on a finite interval $[L,U)\cap\mathbb N$ such that $\sum_{k\in S}w(k)\leq\varepsilon$ for all $S\in\mathcal S_h(g)$. At depth zero, use the uniform weight on $M$ consecutive indices starting at $L$, with $M>2/\varepsilon$. For the induction step put $\delta=\varepsilon/2$ and choose an integer $M>1/\delta$. Starting at $A_0=L$, use the depth-$h$ assertion to choose probability weights $w_j$ on successive intervals $[A_j,A_{j+1})$, $0\leq j<M$, with depth-$h$ mass bound $\delta/(g(A_j)+1)$. Use their average as the new weight.

Let $S\in\mathcal S_{h+1}(g)$ have a cover by $q$ depth-$h$ sets. If $S$ meets none of the supports then its mass is zero. Otherwise let $j_0$ be the first support it meets and choose $i_0$ in that intersection. The contribution from $w_{j_0}$ before averaging is at most one. For each later support, $i_0<A_j$ gives $q\leq g(i_0)\leq g(A_j)$. By nonnegativity the mass of $S$ under $w_j$ is at most the sum of the masses of its $q$ covering sets, hence at most $q\delta/(g(A_j)+1)\leq\delta$. The earlier masses vanish. The average is at most $1/M+\delta<\varepsilon$. It has total mass one and the required support, completing the induction.

### The choice of weights and vectors

Set $L_0=0$. For each label $l\geq0$ put $d=l+1$ and choose a probability weight $w_l$ supported on $[L_l,U_l)\cap\mathbb N$ using the preceding result with $g(j)=(j+1)d$, depth $d$, and $\varepsilon=1/(4d)$. These parameters meet the hypotheses since $d>0$ and $g$ is nondecreasing. Define $L_{l+1}=dU_l$. In the norm construction take

$$
W_l(jd+i)=w_l(j)/d\qquad(j\geq0,\ 0\leq i<d).
$$

Thus the cell of indices $[jd,(j+1)d)$ has total weight $w_l(j)$, and $W_l$ has total mass one. A positive entry has $j\geq L_l$ and $j<U_l$, hence $L_l\leq jd+i<dU_l=L_{l+1}$. These support intervals are disjoint because the $L_l$ are nondecreasing.

For a fixed label $l$, write $\mu=W_l$. For $0\leq i<d$ define the finitely supported vector $x_i$ by

$$
x_i(k)=
\begin{cases}
d\sqrt{\mu(k)} & k\equiv i\pmod d,\\
0 & \text{otherwise}.
\end{cases}
$$

In the test on $[0,dU_l)$ using the weight leaf $l$, the denominator is one. For $z=\sum_{i<d}a_i x_i$, the numerator before squaring has summand $w_l(j)|a_i|$ at $k=jd+i$. Summing gives $\sum_{i<d}|a_i|$, because the $w_l(j)$ sum to one. Hence $\|z\|\geq\sum_{i<d}|a_i|$.

We now bound $\|x_i\|$ uniformly. Fix $x=x_i$ and put $D_0=d^2$, so that $|x(k)|^2\leq D_0\mu(k)$. On any finite interval $A$ of indices and for every label $b$, there is $S\subseteq A$ of size at most two such that

$$
E_{W_b}(A,x)\leq 2\sum_{k\in A}\mu(k)+2\sum_{k\in S}|x(k)|^2.
$$

For $b\ne l$, the numerator vanishes by disjointness of weight supports, so take $S=\varnothing$. For $b=l$, the summand $\sqrt{\mu(k)}|x(k)|$ equals $d\mu(k)$ in residue class $i$ and vanishes elsewhere. The indices of that residue class in cells wholly contained in $A$ contribute at most $M=\sum_{k\in A}\mu(k)$, since each such index contributes the mass of its entire cell. Only the two boundary cells can meet $A$ without being contained in it, and each has at most one index of residue $i$. Take those indices in $A$ as $S$. Their contribution $B$ satisfies $B^2\leq M\sum_{k\in S}|x(k)|^2$ by Cauchy–Schwarz. If $M=0$ the value is zero. If $M>0$, write $u$ for the contribution from full cells. Then $(u+B)^2\leq2u^2+2B^2$ and $0\leq u\leq M$. Dividing by $M$ gives the bound.

For any tree $T$, interval $A$, and depth $h\geq0$, there is $S\subseteq A$ in $\mathcal S_h(k\mapsto k+1)$ with

$$
F_T(A,x)\leq
(2+4^{-h}D_0)\sum_{k\in A}\mu(k)+2\sum_{k\in S}|x(k)|^2.
$$

To prove this by induction on $T$ for all $h$, at a coordinate node take the singleton of the tested coordinate intersected with $A$. At a weight leaf take the set from the preceding inequality. Both kinds of sets have size at most two, so they qualify at every depth. A cut restricts to another interval and can only reduce the mass term on the right. At a join and depth zero, take $S=\varnothing$ and use the general value bound by $\sum_{k\in A}|x(k)|^2\leq D_0\sum_{k\in A}\mu(k)$. At a join and depth $h+1$, apply the child bounds at depth $h$ on the disjoint child intervals intersected with $A$. Take $S$ to be the union of the child sets. Every $k\in S$ satisfies $k\geq m(0)\geq n$ for the join's $n$ children, so $n\leq k+1$ and their sets give the required cover. Summing the child bounds uses each coordinate at most once. Multiplication by $1/4$ reduces the mass coefficient to at most $2+4^{-(h+1)}D_0$ and the coefficient of the exceptional sum to at most $2$.

Apply this estimate at depth $h=d$. For any resulting set $S$, restrict it to residue class $i$ and map that subset by $k\mapsto\lfloor k/d\rfloor$. The map is injective on the residue class and $k+1\leq (\lfloor k/d\rfloor+1)d$. By the subset and image properties, the resulting set belongs to $\mathcal S_d(j\mapsto(j+1)d)$. Since $|x(jd+i)|^2=d w_l(j)$, the exceptional sum is at most $d/(4d)=1/4$. Also $4^{-d}d^2\leq1$ since $d\leq2^d$ by induction from $0\leq1$ and $2^d\geq1$. The total mass of $\mu$ is one, so every value on an initial interval is at most $3+2(1/4)=7/2\leq4$. It follows that $\|x_i\|\leq2$.

The individual norm bound and the triangle inequality give $\|\sum_{i<d}a_i x_i\|\leq2\sum_{i<d}|a_i|$. The isometric inclusion into the completion preserves this upper bound and the lower $\ell_1$ estimate. Taking $d=n$ gives the required copies in every positive dimension. The Fourier obstruction now excludes every $1<p<2$ in the same space whose basis satisfies the two-sided block estimates.

## Lean statements

- `OMA.S_mo_414053.IsNormalizedBasis`, `OMA.S_mo_414053.block` and `OMA.S_mo_414053.IsAsymptoticL2` specify the normalized Schauder basis, the interval blocks and the two-sided block bounds. `OMA.S_mo_414053.fourierT` and `OMA.S_mo_414053.HasFourierType` specify the transform and the bound on integrable $L_p$ functions. `OMA.S_mo_414053.main` states the existence of the counterexample. [Lean statement](statement.lean)
- `mo414053_core` establishes the norm axioms for the finite sequences. `mo414053_basis_spec` verifies the normalized basis in the completion, and `mo414053_sq_block_estimate` and `mo414053_asymptotic` give the squared estimates and the resulting block inequalities.
- `mo414053_small_mass` supplies the probability weights, and `mo414053_weights` spreads each weight over its cells. `mo414053_row_leaf` bounds a weight leaf by the interval mass and at most two boundary contributions, and `mo414053_row_bound` extends this estimate through the trees. `mo414053_rows_bound` and `mo414053_rows_lower` bound the individual vectors and give the lower $\ell_1$ estimate. The closed arithmetic decision in the zero-numerator branch of `mo414053_rows_bound` verifies $2\ne0$ in $\mathbb N$, so that $0^2=0$. `mo414053_space_has_copies` collects these estimates in the completion for every dimension.
- `mo414053_wave_integral` gives the lower bound for each unit-interval transform coefficient. `mo414053_fourier_growth` gives $n/2\leq CDn^{1/p}$ under the Fourier type and vector hypotheses. `mo414053_no_fourier_of_uniform_l1` rules out the Fourier type bound for $p>1$ under the uniform vector hypotheses. `OMA.solution` assembles these facts to prove the type of `OMA.S_mo_414053.main`. [Lean proof](proof.lean)
