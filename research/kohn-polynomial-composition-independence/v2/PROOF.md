# Linear independence of three polynomial compositions: sharp sextic cases and a uniform degree-eight bound

Tomás Correia · Independent researcher · [www.tomdco.com](https://www.tomdco.com)

8 December 2026 · Version 2.0

**Abstract.** For every fixed cap on input degree, a nonempty Zariski open of degree-$r$ outer polynomials separates all triples of distinct nonconstant multivariate polynomial inputs when $r\ge8$. This lowers the sufficient degree from 13. The open may depend on the cap. Degree six is sharp for inputs of total degree at most three and, without an input-degree cap, for triples whose image lies in an affine plane. We also give explicit rational Morse outer polynomials of every degree $r\ge24$ that separate all triples of arbitrary input degrees, and determine the exceptional weight lines for hyperbolicity of their projective separated surfaces for $r\ge25$. The proofs use coefficient systems, a tangent-space dimension inequality, and cancellation among powers. These are partial results on the composition-independence conjecture.

## 1. Introduction

Kohn, Marchetti, Massarenti and Mella posed Conjecture 1.2 in August 2026. For each fixed tuple size $k$, it asks for a nonempty Zariski open of outer polynomials in each sufficiently large degree on which composition separates every tuple of distinct nonconstant polynomial inputs. A single open must work for all input degrees. The question extends the polynomial power theorem of Newman and Slater and arose from the identifiability of networks with polynomial activations. Kohn et al. proved the sharp two-input threshold of three. Chang and Hendi obtained a sufficient degree of 13 for triples for every fixed input-degree cap, with an open that can depend on the cap. Their proof deforms rational curves and studies a linearized kernel bundle. We lower the bound to eight for polynomial inputs by using the degrees of weighted power sums in the tangent equations. [Kohn et al., Conjecture 1.2 and Proposition 2.1](https://arxiv.org/html/2608.27113v1) · [Chang and Hendi, Theorem 1.1 and §§2–5](https://arxiv.org/html/2610.20825v1) · [Newman and Slater, Section 3](https://doi.org/10.1016/0022-314X(79)90027-1)

The first edition established the sharp threshold at cap two and gave the affine lower examples. We retain both theorems with their proofs. Throughout, the open sets are defined over $\mathbb Q$. An assertion about an open of good outers means that for every extension $L/K$ of characteristic-zero fields and every $\sigma$ in the $K$-points of the open, the indicated triples over $L$ have compositions linearly independent over $L$. The number of variables is arbitrary, and all inputs in a triple are nonconstant and pairwise distinct. An outer of degree $r$ has nonzero coefficient at $z^r$. [Correia, first edition, 8 December 2026](https://doi.org/10.5281/zenodo.24971872)

**Theorem 1 (quadratic inputs).** For each $r\ge6$ a nonempty Zariski open of degree-$r$ outers separates all triples of polynomial inputs of total degree at most two. The open meets the hyperplane $\sigma(0)=0$.

**Theorem 2 (sharpness and common right factors).** For each $r\in\{4,5\}$, over an algebraically closed characteristic-zero field, a nonempty Zariski open of degree-$r$ outers admits a dependence on three distinct nonconstant affine inputs, with three nonzero weights. The sharp eventual threshold for affine inputs and for inputs of total degree at most two is six. The affine upper and lower conclusions apply to inputs $p_i=a_i h+b_i$ for any common nonconstant polynomial $h$, with $a_i\ne0$ and distinct pairs $(a_i,b_i)$. Thus $R(3)\ge6$ if the unrestricted threshold exists over an algebraically closed characteristic-zero field.

**Theorem 3 (planar triples).** For every $r\ge6$, a nonempty Zariski open $U_r$ of degree-$r$ outers, meeting $\sigma(0)=0$, separates all triples for which $1,p_1,p_2,p_3$ are linearly dependent. There is no input-degree cap. The sharp eventual threshold on this domain is six over algebraically closed characteristic-zero fields.

**Theorem 4 (degrees of a univariate relation).** On the same $U_r$, any dependence has three nonzero weights and independent $1,p_1,p_2,p_3$. Its univariate degrees, after permutation, have one of the following forms.

- For $(d,d,f)$ with $f<d$, let $\rho$ be the leading coefficient of $p_2$ divided by that of $p_1$. Then $\deg(p_2-\rho p_1)=d-r(d-f)>0$.
- For $(d,d,d)$, the distinct degrees of a degree-ordered basis of the span of the inputs are $d,d-a,d-2a$ with $0<2a<d$.

In particular, $U_r$ separates all mixed-degree triples with maximum input degree at most $r$, including multivariate triples.

**Theorem 5 (cubic inputs).** For every $r\ge6$, a nonempty Zariski open of degree-$r$ outers, meeting $\sigma(0)=0$, separates all triples of inputs of total degree at most three. Over algebraically closed characteristic-zero fields, six is the sharp eventual threshold on this domain.

**Theorem 6 (arbitrary fixed input caps).** For every $r\ge8$ and every $M\ge1$, a nonempty Zariski open $U_{3,r,M}$ of degree-$r$ outers, meeting $\sigma(0)=0$, separates all triples of inputs of total degree at most $M$. Consequently a very general complex outer of each degree $r\ge8$ separates all triples of arbitrary input degrees. The very general conclusion also holds within the hyperplane $\sigma(0)=0$.

In particular the bound in Theorem 6 applies to origin-passing inputs as in Kohn et al., Conjecture 3.2, at $k=3$. The theorem allows the open to depend on $M$. Conjecture 1.2 remains open for $k=3$. The lower bound from Theorem 2 applies to general affine inputs. Origin-passing affine inputs have a smaller sharp threshold, as explained in Section 5.

**Theorem 7 (explicit Morse witnesses and hyperbolicity).** For every integer $r\ge24$, set
$$
\sigma_0(z)=(z-1)^r-r^{-r}(z-r)^r\in\mathbb Q[z].
$$
Then $\sigma_0$ has degree $r$, vanishes at zero and is Morse, meaning that its critical points are simple and its critical values are pairwise distinct. Its monic centered normalization has nonzero coefficients at $z^{r-2}$ and $z^{r-3}$. Its geometric monodromy is $S_r$ and it is indecomposable. Over every characteristic-zero field it separates all triples of arbitrary input degree. For every $r\ge25$, the projective surface
$$
\overline S_{c,\sigma_0}=\left\{\sum_{i=1}^3 c_i W^r\sigma_0(X_i/W)=0\right\}\subset\mathbb P^3_{\mathbb C}
$$
is Kobayashi hyperbolic for $c=[c_1:c_2:c_3]$ outside the seven lines defined by
$$
c_1c_2c_3(c_1+c_2)(c_2+c_3)(c_3+c_1)(c_1+c_2+c_3)=0.
$$

The explicit-witness assertion concerns a Morse polynomial of every exact degree $r\ge24$. Kohn et al. already give individually separating powers of polynomials, including origin-passing examples, in Example 2.7. For the complex assertion, Shiffman and Zaidenberg study hyperbolic Fermat sections in general position using the classical theorem on entire curves in Fermat hypersurfaces. Here the six linear forms occur in three pairs sharing the same homogenizing coordinate. We classify their possible cancellations for these specific forms and all the stated weights. [Kohn et al., Examples 2.7 and 3.6](https://arxiv.org/html/2608.27113v1) · [Shiffman and Zaidenberg, Theorem 1 and its proof](https://arxiv.org/abs/math/0101126)

In Sections 2–5, reflection about quadratic centers gives a common even polynomial and triangular coefficient conditions. Section 6 gives a ramification bound and Section 7 uses it to handle parallel directions in a plane. Three nonparallel directions give a Vandermonde bound at infinity there. Section 8 reads successive sets of three coefficients to bound the image of the cubic relation incidence. Section 9 lifts outer coefficient directions to tangent directions and counts equations after canceling the weight and source variations. Section 10 uses the polynomial Wronskian bound and its entire-function counterpart to reduce the explicit family to a finite classification.

## 2. Reductions

The univariate case suffices. Over an infinite field one can choose $v\in L^n$ so that every nonzero highest homogeneous part of an input or a pairwise difference is nonzero at $v$. Restriction to $t\mapsto tv$ preserves the degrees of the inputs and their pairwise distinctness. A relation would restrict to a univariate relation. We work over an algebraically closed characteristic-zero field and construct the open over $\mathbb Q$.

Dividing by the leading coefficient and translating the outer variable make $\sigma$ monic with zero $z^{r-1}$ coefficient. Translate all inputs by the corresponding constant to preserve the relation. Write $\sigma(z)=\sum_{k=0}^r A_k z^k$, with $A_r=1$ and $A_{r-1}=0$. Restrict throughout the upper-bound proof to $A_{r-2}A_{r-3}\ne 0$. In Proposition 2.1 of Kohn et al., the two nonvanishing expressions are $2rA_{r-2}$ and $3r^2A_{r-3}$ in these coordinates. Their result excludes two-term relations on this open. Thus any dependence has the form $\sum_{i=1}^3 c_i\sigma(p_i)=0$ with all $c_i\ne 0$. [Kohn et al., Proposition 2.1](https://arxiv.org/html/2608.27113v1#S2.SS2)

## 3. Three quadratic inputs with distinct centers

Write $p_i(t)=a_i(t-h_i)^2+d_i$, where $a_i\ne0$, and put $G_i(t)=a_i^{-r}\sigma(a_i t^2+d_i)$ and $w_i=c_i a_i^r$. Each $G_i$ is monic, even and has degree $2r$. The coefficients of $t^{2r}$ and $t^{2r-1}$ in the relation give

$$
\sum_i w_i=\sum_i w_i h_i=0. \tag{1}
$$

If two centers coincide, (1) forces the third center to coincide with them, since the third weight is nonzero. Assume now that the centers are pairwise distinct. An affine reparametrization in $t$ gives $(h_1,h_2,h_3)=(0,1,s)$ with $s\ne0,1$. Put

$$
(\ell_1,\ell_2,\ell_3)=(h_2-h_3,h_3-h_1,h_1-h_2)=(1-s,s,-1),
\qquad x_i=\ell_i^2.
$$

By (1) we may scale the relation to make $w_i=\ell_i$. For $D=d/dt$, let

$$
T_i=\sum_{m\ge 0}\frac{\ell_i^{2m}D^{2m}}{(2m+1)!}.
$$

The sum acts finitely on polynomials. The operator preserves evenness, fixes constants and is invertible, since it is the identity plus a degree-lowering operator. It satisfies $\ell_i D T_i=\sinh(\ell_i D)$, with the latter defined by its Taylor series.

Translate the relation by $h_3$ and subtract its reflection $t\mapsto -t$ to eliminate $G_3$. The two remaining terms give

$$
-\ell_1\sinh(\ell_2 D)G_1+\ell_2\sinh(\ell_1 D)G_2=0.
$$

Indeed, the translations of $G_1,G_2$ in the relation before reflection are by $h_3-h_1=\ell_2$ and $h_3-h_2=-\ell_1$, respectively, so their difference with their reflections gives the displayed identity after multiplication by a common scalar. It follows that $T_2G_1-T_1G_2$ is constant. Apply $T_1^{-1}T_2^{-1}$, which fixes constants. Repeating the reflection about the first center similarly shows that $T_2^{-1}G_2-T_3^{-1}G_3$ is constant. Thus, for a monic even polynomial $Q$ of degree $2r$ and constants $\kappa_i$,

$$
G_i=T_i Q+\kappa_i. \tag{2}
$$

Write $Q(t)=\sum_{j=0}^r q_j t^{2(r-j)}$ with $q_0=1$, and $G_i(t)=g_i(t^2)$. Define

$$
C_m=\frac{(2m)(2m-1)}6,\qquad
E_m=\frac{(2m)(2m-1)(2m-2)(2m-3)}{120}.
$$

The coefficient of $z^{r-1}$ in $g_i$ is $q_1+C_r x_i=r\beta_i$, where $\beta_i=d_i/a_i$. For $2\le j<r$ write $B_{ij}=[z^{r-j}]g_i(z-\beta_i)$. Since $g_i(z)=a_i^{-r}\sigma(a_i z+d_i)$, we have

$$
B_{ij}=\lambda_j v_i^{-j},\qquad a=a_1,\qquad v_i=a_i/a,\qquad
\lambda_j=A_{r-j}/a^j. \tag{3}
$$

In particular $v_1=1$. Expanding (2) and the translation by $-\beta_i$ yields

$$
\begin{aligned}
B_{i2}&=q_2-\frac{r-1}{2r}q_1^2+L_r q_1 x_i+M_r x_i^2,\\
L_r&=C_{r-1}-\frac{r-1}{r}C_r=-\frac23(r-1),\\
M_r&=E_r-\frac{r-1}{2r}C_r^2=-\frac{2r(r-1)(2r-1)(r+1)}{45}.
\end{aligned} \tag{4}
$$

For $3\le j<r$, write $B_{ij}=q_j+F_{ij}$, where $F_{ij}$ is polynomial in $q_1,\ldots,q_{j-1}$ and $x_i$. Its dependence on $q_{j-1}$ is linear, with coefficient $C_{r-j+1}x_i-(r-j+1)\beta_i$. This follows because the term $q_{j-1}z^{r-j+1}$ reaches degree $r-j$ either by one application of the $D^2$ term of $T_i$ before passing to the square variable, or by one power of the translation by $-\beta_i$ afterwards. Thus in $B_{ij}-B_{kj}$ the coefficient of $q_{j-1}$ is

$$
-\frac23(r-j+1)(j-1)(x_i-x_k). \tag{5}
$$

Use the first five coefficients of the centered monic outer below its missing subleading coefficient, namely $A_{r-2},\ldots,A_{r-6}$. Their ambient space has dimension five. We show that the coefficient tuples from the present case lie in a constructible set whose closure has dimension at most four. The dimension bounds below count free coordinates in finite-type algebraic conditions. Equivalently, on each stratum they bound transcendence degrees at its generic points. A coordinate determined by a nonsingular linear system contributes zero, and a coordinate ranging over finitely many roots of unity contributes zero.

Put $J=5$ if $r=6$, and $J=6$ if $r\ge7$. For $3\le j\le J$, once $q_1,\ldots,q_{j-1}$ and $s,v_2,v_3$ are given, two rows of (3) determine $q_j,\lambda_j$ whenever the three entries of $(v_i^{-j})_{i=1}^3$ are not all equal. When all entries are equal, at most one more parameter is needed because any single row determines $\lambda_j$ given $q_j$. If the $v_i$ are not all one, equality means that both $v_2,v_3$ are $j$th roots of unity. This can occur for at most one $j$ in $\{3,4,5\}$, or at most two in $\{3,4,5,6\}$. This follows by taking the least common multiple of the orders when a collision occurs and counting its multiples in the indicated set.

For $r=6$ the fifth coefficient is $A_0$. With all the preceding data fixed, it is determined by evaluating the relation at $t=0$ if $\sum_i c_i\ne 0$. Here the input constants are known from $d_i=a_i\beta_i$ and the weights are $c_i=\ell_i/a_i^6$. When $\sum_i c_i=0$, allow $A_0$ as one more parameter. We now count the possible outer coefficients.

### 3.1. Pairwise distinct squares $x_i$

The starting parameters are $s,a,v_2,v_3$. At $j=2$ the three rows of (3) and (4) determine $q_1,q_2,\lambda_2$. In fact, the vectors $\mathbf{1},x,x^2$ are independent by Vandermonde, with powers taken entrywise. Since $M_r\ne0$ and $\lambda_2\ne0$, the vector $(v_i^{-2})_i$ lies outside the span of $\mathbf{1},x$. The system is then invertible in $q_2-\frac{r-1}{2r}q_1^2$, $q_1$ and $\lambda_2$. In particular the $v_i$ cannot all be one.

If no equality of all entries occurs for $3\le j\le J$, the count is at most four for $r\ge7$. For $r=6$ it is also at most four when $\sum c_i\ne0$. On $\sum c_i=0$ there is the equation

$$
(1-s)+s v_2^{-6}-v_3^{-6}=0,
$$

a nonzero Laurent polynomial on the four-dimensional parameter space. This leaves at most three parameters before adding $A_0$. If all entries are equal at some $j$, the ratios $v_2,v_3$ lie in a finite set and there are at most two starting parameters. For $r\ge7$ at most two $q_j$ are added. For $r=6$ at most one $q_j$ and one $A_0$ are added. Each count is at most four.

### 3.2. Two equal squares $x_i$

All three squares cannot coincide because the $\ell_i$ are nonzero and sum to zero. Relabel so that $x_1=x_2$ and normalize the centers as above. Then $s=1/2$ and $x_3\ne x_1$. The first two rows of (3) agree at $j=2,3$, since their $x_i$ agree. As $\lambda_2\lambda_3\ne0$, this gives $v_2^2=v_2^3=1$, hence $v_2=1$. The starting parameters are $a,v_3$. The distinct rows at $j=2$ have rank two in $q_2-\frac{r-1}{2r}q_1^2$, $q_1$ and $\lambda_2$, by $L_r(x_1-x_3)\ne0$. They leave at most one extra parameter.

If $v_3\ne1$ and no equality of all entries occurs at $3\le j\le J$, the count is at most three plus the possible $A_0$ for $r=6$. If an equality occurs, $v_3$ is one of finitely many roots of unity. The initial parameter $a$ and the one extra parameter at $j=2$ then give two. For $r\ge7$ add at most two $q_j$. For $r=6$ add at most one $q_j$ and one $A_0$.

If $v_3=1$, equation (3) gives $B_{1j}=B_{3j}$ for every $j$. The difference at $j=2$ determines $q_1$ by (4). The differences at $3\le j\le J$ successively determine $q_2,\ldots,q_{J-1}$ by (5). This leaves only $a,q_J$ and, for $r=6$, $A_0$.

In all cases the projection of the incidence for three distinct centers to the five displayed outer coefficients has closure of dimension at most four. Taking its complement gives a nonempty open condition on the centered monic outer. All the equations and strata used to bound the image are over $\mathbb Q$.

## 4. Affine inputs, a common center and mixed degrees

**Lemma 3.** For every $r\ge6$, there is a nonempty $\mathbb Q$-defined Zariski open of degree-$r$ outer polynomials that separates all triples of pairwise distinct nonconstant affine inputs.

*Proof.* With the outer monic and centered, also require $A_{r-6}A_{r-5}A_{r-4}\ne0$. Normalize the inputs by an affine reparametrization to $p_i=a_i(t+h_i)$ with $a_1=1,h_1=0$ and all $a_i\ne0$. The two leading equations are $\sum_i c_i a_i^r=\sum_i c_i a_i^r h_i=0$. Consequently the $h_i$ are either all zero or pairwise distinct. If all are zero, the coefficients $A_{r-6},A_{r-5},A_{r-4}$ give three consecutive moment equations for the weights $w_i=c_i a_i^{r-6}$. Group by slopes. Vandermonde inversion makes every grouped weight zero. With two or more groups there is a singleton of nonzero weight. With one group all inputs coincide. Both contradict the assumptions.

For pairwise distinct shifts put $S_j=\sum_i w_i a_i^j$. We have $S_6=0$ and $S_4\ne0$. Otherwise the coefficient of $t^{r-2}$ gives $\sum_i c_i a_i^r h_i^2=0$ and Vandermonde inversion on the shifts forces all the weights to vanish. For a prescribed set of $z$ zeros among $S_0,S_1,S_2,S_3$, the slope and projective-weight space has dimension at most $3-z$, as follows.

- With three distinct slopes the slope space has dimension two. The projective fiber cut by $S_6=0$ has dimension one. Each additional moment row either cuts it to at most a point or is proportional to row 6. Proportionality fixes both $a_2,a_3$ to finitely many roots of unity. Two additional rows give a three-row determinant that must vanish. With first slope 1 its six terms have distinct exponent pairs in $a_2,a_3$, so it is a nonzero polynomial. This leaves slope dimension at most one with a zero-dimensional fiber outside the finite proportionality locus.
- Three consecutive zeros are impossible by Vandermonde inversion. Let $e_1,e_2,e_3$ be the elementary symmetric functions of the three slopes, so that $S_{j+3}=e_1S_{j+2}-e_2S_{j+1}+e_3S_j$. Zeros at $0,1,3$ give $e_1=0$, $S_4=-e_2S_2$ and $S_6=e_2^2 S_2$, a contradiction. Zeros at $0,2,3$ give $e_2=0$ and $S_6=e_1^2 S_4$, so $e_1=0$ as well. The slopes are cube roots of unity since one is 1. Rows 0 and 2 have rank two, giving at most one projective weight for each ordered choice of slopes.
- With two distinct slopes, both grouped weights are nonzero by $S_6=0$ and the singleton weight. If $\rho$ is the ratio of the two slopes, $S_j=0$ exactly when $\rho^{6-j}=1$. Its order cannot be two since $S_4\ne0$. Hence among the four indices at most two vanish. Any zero restricts the ratio to finitely many choices and leaves at most a one-dimensional projective-weight fiber. Without zeros the dimension is at most two. A single slope would make $S_4=0$.

The equation $\sum_i c_i a_i^r h_i=0$ adds at most one shift parameter, for a total of at most $4-z$. In increasing order of degree, the rows for $t^{r-6}$ through $t^{r-2}$ are upper triangular in $A_{r-6},\ldots,A_{r-2}$ with diagonal $S_0,\ldots,S_4$. The $5-z$ nonzero diagonal entries select an invertible submatrix. The centered monic outer space has dimension $r-1$, so for fixed slopes, shifts and weights the coefficient fiber has dimension at most $(r-1)-(5-z)$. The image of each stratum therefore has closure of dimension at most $r-2$. Taking the complement of the finite union of these closures gives the claimed open. $\square$

A triple of quadratics with a common center has inputs $p_i=a_i h+d_i$ for the single nonconstant polynomial $h(t)=(t-h_1)^2$. Substitution of $h$ is injective, so Lemma 3 also separates such a triple. The same argument applies to any common nonconstant right factor in place of $h$.

If the degrees are mixed, a unique quadratic input gives a unique highest term. The remaining pattern consists of two quadratics $p_1,p_2$ and one affine input $p_3$. Let $\rho$ be the ratio of the leading coefficients of $p_2,p_1$. Cancellation in degree $2r$ gives $c_1+\rho^r c_2=0$. If $p_2-\rho p_1\ne0$, its first contribution to $p_2^r-(\rho p_1)^r$ has degree at least $2(r-1)$, strictly above both $2(r-2)$ and $r$. There is no term of that degree to cancel it. Hence $p_2=\rho p_1$ and $\rho\ne1$. If $\rho^2\ne1$, the degree of $\sigma(p_2)-\rho^r\sigma(p_1)$ is $2(r-2)>r$. If $\rho=-1$, it is $2(r-3)$, equal to $r$ only at $r=6$. In that case the relation expresses $\sigma(p_3)$ as a cubic polynomial in $p_1$, so composition with the inverse of $p_3$ decomposes $\sigma$ as a cubic after a quadratic.

We can exclude this decomposition on the open of outer polynomials whose critical points are simple and whose critical values are pairwise distinct. This is a Zariski open: the discriminant of the resultant in $v$ of $\sigma'(z)$ and $v-\sigma(z)$ detects repeated values counted with critical-point multiplicity. The polynomial $z^r-z$ shows that this open is nonempty, since its critical points satisfy $r z^{r-1}=1$ and their values are $-(r-1)z/r$. If $\sigma=F\circ H$ with both degrees greater than one, choose a critical point $u$ of $F$. All roots of $H(t)=u$ are critical for $\sigma$ and have the same value. If there is only one root it is multiple and gives a nonsimple critical point of $\sigma$. Thus the open excludes the decomposition.

Intersect the opens from Sections 2–4 and undo the monic centering normalization. The intersection is nonempty by irreducibility. The centered chart and the normalization are defined over $\mathbb Q$. Alternatively, in the space of all degree-$r$ polynomials take $U_r$ to be the complement of the closure of the geometric bad locus. This locus is the image of the finite-type univariate relation incidence defined over $\mathbb Q$. Its closure commutes with extension of the ground field, since on an affine target it is defined by the kernel on coordinate rings, and extension of fields is flat. One may use finitely many affine charts on the incidence. Therefore the open excludes every bad point after any characteristic-zero field extension. The geometric bad locus is invariant under translation of the outer variable, since one can simultaneously translate the input constants. The open $U_r$ is invariant as well. Translating any geometric point in $U_r$ by one of its roots gives a point of $U_r$ with zero constant coefficient. This proves Theorem 1.

## 5. Sharpness

Use the inputs $(t,2t+1,3t+3)$ in both degrees. For the centered monic quartic the weights are $(1,-1/8,1/81)$ and the coefficients in increasing order are

$$
(A_0,\ldots,A_4)=\left(-\frac{78813}{48875},-\frac{5184}{935},-\frac{54}{11},0,1\right).
$$

For the centered monic quintic the weights are $(1,-1/16,1/243)$ and the coefficients are

$$
(A_0,\ldots,A_5)=\left(-\frac{108451872}{78729805},-\frac{78813}{9775},-\frac{2592}{187},-\frac{90}{11},0,1\right).
$$

The coefficients of each relation vanish at the corresponding point. Let $F$ be their column vector in increasing order and write $p_i=a_i t+b_i$ for $i=2,3$. For the quintic the Jacobian of $F$ in $(a_2,b_2,a_3,b_3,c_2,c_3)$ has determinant $167040470731968/316606793370175$. For the quartic fix $b_3=3$ and delete that column, which gives determinant $46002162816/502679375$. The columns are the coefficient vectors of $c_2t\sigma'(p_2)$, $c_2\sigma'(p_2)$, $c_3t\sigma'(p_3)$, $c_3\sigma'(p_3)$, $\sigma(p_2)$ and $\sigma(p_3)$ in that order, with the specified deletion. The verification appendix gives two exact checks of each relation and determinant.

In each case vary the centered monic outer coefficients by independent formal variables. Solve for the five or six varying input and weight coordinates over the formal power series ring, retaining the displayed point at the origin. At each homogeneous degree, the same invertible Jacobian solves the linear equation for the next corrections. The nonzero slopes, pairwise distinct inputs and nonzero weights persist, since the relevant differences and coordinates have the displayed constant terms. The outer coefficient ring injects into the series ring, so the relation incidence projects dominantly. After any extension to an algebraically closed characteristic-zero field, the injection persists by flatness. The incidence morphism is of finite type between affine schemes after inverting the product of the required nonzero coordinates and slope differences. Chevalley's theorem gives a constructible image, and a dense constructible subset of the irreducible outer coefficient space contains a nonempty open. Each field-valued point of that open has a field-valued point in its fiber by the Nullstellensatz. Undoing normalization gives both bad opens. Substitution of a common nonconstant $h$ is injective, so these dependent affine triples also give dependence with any such right factor. Together with Lemma 3 and Theorem 1, this proves Theorem 2. [Stacks Project, Theorem 29.23.3](https://stacks.math.columbia.edu/tag/054K)

In general affine inputs the remaining lower degrees also fail over an algebraically closed characteristic-zero field. For $r\le1$ the compositions belong to a space of dimension at most two. For $r=2$, translating the outer variable to center the quadratic gives two distinct reflected affine inputs with equal compositions. For $r=3$ center the outer and use $t,\zeta t,\zeta^2t$, translated back in the input if needed, where $\zeta$ is a primitive cube root of unity. The cubic power and the constant term are the same in all three compositions, and the linear variation spans at most one further direction. Thus the three compositions span a space of dimension at most two. For origin-passing affine inputs and an origin-passing outer, the threshold is three. Upon generic line restriction the inputs are $a_i t$ with distinct nonzero $a_i$. For every $r\ge3$, the open where the coefficients of $z,z^2,z^3$ are nonzero separates these inputs by the Vandermonde determinant on $a_i$, multiplied by $a_1a_2a_3$. For $r\le2$, all three compositions lie in the space spanned by $t,t^2$. The quartic and quintic certificates above concern general affine inputs.

## 6. A ramification bound

**Ramification lemma.** Let $F,G$ be characteristic-zero polynomials, with $F$ of degree $r\ge 4$ having simple critical points and pairwise distinct critical values. If $1<\deg G<r$, then $F(q)=G(p)$ has no solution in nonconstant polynomials $p,q$. For $m=\deg G$ the normalized curve $F(X)=G(Y)$ is geometrically irreducible and has genus at least $(r-3)(m-1)/2$ if it has exactly one point over $Y=\infty$.

**Proof.** The coefficients of a proposed relation lie in a finitely generated characteristic-zero field, which embeds into $\mathbb C$. Geometric irreducibility and the number of points at infinity can likewise be checked after embedding a finitely generated coefficient field and extending to $\mathbb C$. Work over $\mathbb C$.

The monodromy of $F:\mathbb P^1\to\mathbb P^1$ is $S_r$. On the finite plane punctured at the $r-1$ critical values, the cover is connected, and a loop around each puncture acts by a transposition. Those loops generate the fundamental group. A transitive group generated by transpositions is symmetric: the edges corresponding to the transpositions form a connected graph and its edge transpositions generate $S_r$. This is the classical Morse monodromy criterion. [Kreso and Tichy, §3 after Corollary 3.9](https://link.springer.com/article/10.1007/s10998-017-0195-y)

Let $B$ be the union of the finite critical values of $F$ and $G$. On $\mathbb C\setminus B$, the image of the fundamental group remains $S_r$, since a loop around an additional puncture has trivial monodromy for $F$. The restriction of $G$ above this punctured plane is a connected $m$-sheeted cover. Its subgroup of the fundamental group has index $m$, so its image in $S_r$ has index at most $m$. Every intransitive subgroup of $S_r$ preserves a proper nonempty subset of size $j$ and has index at least $\binom rj\ge r$. Hence the pullback of $F$ by $G$ is connected over the punctured base. It is the restriction of $F(X)=G(Y)$, with degree $r$ over the $Y$-line. No component is vertical, since $F(X)-G(Y)$ is monic in $X$ after division by its leading coefficient. The normalized projective curve $C$ is therefore connected and irreducible.

Let $v$ be a critical value of $F$. Over a root $y$ of $G(Y)-v$ of multiplicity $b$, a small loop in the $Y$-line acts by the $b$th power of the transposition at $v$. It contributes one to the ramification of $C\to\mathbb P^1_Y$ if $b$ is odd, and zero otherwise. The loss from the count $m$ is the sum of $b-\mathbf 1_{b\text{ odd}}\le 2(b-1)$ over that fiber. The sum of $b-1$ over the fibers above the $r-1$ distinct $v$ is at most $m-1$, by the degree of $G'$. Finite ramification is thus at least $(r-1)m-2(m-1)$.

A nonconstant solution $X=q(t),Y=p(t)$ gives a nonconstant morphism $\mathbb P^1_t\to C$, by passage to the normalization. It is surjective, and $p$ has exactly one pole, so $C$ has just one point over $Y=\infty$. The ramification there is $r-1$. Riemann–Hurwitz now gives
$$
2g(C)-2\ \ge\ -2r+(r-1)+(r-1)m-2(m-1)
   = (r-3)(m-1)-2.
$$
This gives positive genus for $r\ge4$ and $m>1$. A nonconstant map from $\mathbb P^1$ to a curve of positive genus contradicts Riemann–Hurwitz. $\square$ [The Stacks Project, §53.12](https://stacks.math.columbia.edu/tag/0C1B)

## 7. The planar threshold and degrees of a relation

Take the degree-$r$ open from Theorem 1 and intersect it with the open of Morse polynomials and the open of polynomials whose monic centered forms have nonzero $z^{r-2}$ and $z^{r-3}$ coefficients. The Morse condition is open by the discriminant of the critical-value resultant. It is nonempty since $z^r-z$ has $r-1$ simple critical points and its values at them are distinct. The centered coefficient conditions are rationally defined and nonempty. These last two conditions are invariant under translating the outer variable. Their intersection therefore meets the zero-constant-term hyperplane, by translating by a root over an algebraic closure, and is dense there. The cap-two open already meets the hyperplane and thus the three opens have nonempty intersection both in outer space and on the hyperplane. This constructs $U_r$ over $\mathbb Q$.

Restriction to a generic line over $L$ preserves input degrees, nonconstancy and distinctness. It also preserves any affine dependence. We can therefore work with univariate inputs over an algebraically closed characteristic-zero field $k$. To analyze a relation, center and rescale $\sigma$ while translating the inputs. This leaves their degrees and affine dependence unchanged. Any application of the cap-two result below uses the original outer and reverses the input translation. A centered monic outer with the two specified coefficients nonzero satisfies the hypotheses of Kohn et al.'s Proposition 2.1, so a relation must have all three weights nonzero. [Kohn et al., Proposition 2.1](https://arxiv.org/html/2608.27113v1#S2.SS2)

Suppose two inputs are affinely related, say $p_2=\alpha p_1+\beta$, with $\alpha\ne0$. Rearrange the relation to $\sigma(p_3)=T(p_1)$, where $T(z)=u\sigma(z)+v\sigma(\alpha z+\beta)$ and $uv\ne0$. If all three inputs are affine functions of $p_1$, the cap-two theorem, applied first to the affine functions of a formal variable, excludes the relation by injectivity of substitution.

If $\deg T=r$, let $d=\deg p_1=\deg p_3$ and choose $\lambda$ so that $p_3$ and $\lambda p_1$ have the same leading coefficient. The leading coefficient of $T$ equals $\lambda^r$. If $p_3-\lambda p_1$ has degree $s>0$, then $p_3^r-(\lambda p_1)^r$ has degree $(r-1)d+s$, while all other terms of the equation have degree at most $(r-1)d$. Thus $p_3-\lambda p_1$ is constant, and the preceding affine argument applies.

If $\deg T<r$, then $u=-v\alpha^r$. In centered monic coordinates, $\deg T=r-1$ if $\beta\ne0$, by comparing the $z^{r-1}$ coefficient. For $\beta=0$ and $\alpha^2\ne1$, the coefficient of $z^{r-2}$ is $v\alpha^{r-2}(1-\alpha^2)[z^{r-2}]\sigma$, so $\deg T=r-2$. In the remaining case $\beta=0,\alpha=-1$ by distinctness, and comparison of the nonzero $z^{r-3}$ coefficients gives $\deg T=r-3$. All these degrees lie between two and $r-1$, so the ramification lemma excludes the relation.

It remains to consider a tuple in an affine plane with no affinely related pair. On its affine span write the three coordinates as $p_i(t)=\ell_i(x(t),y(t))+b_i$, where $\ell_i$ are nonzero pairwise nonproportional linear forms on the two-dimensional direction space. The plane equation
$$
H(X,Y)=\sum_i c_i\sigma(\ell_i(X,Y)+b_i)=0
$$
has leading homogeneous binary form $H_r=\sum_i c_i\ell_i^r$, after dividing by the outer leading coefficient. At a point $[v]$ of the line at infinity, choose $w$ independent of $v$ and write $\ell_i(v+uw)=a_i+b_i' u$. If all $a_i\ne0$, the normalized slopes $b_i'/a_i$ are distinct. The coefficients of $u^0,u^1,u^2$ in $H_r(v+uw)$ cannot all vanish: after dividing out the corresponding binomial coefficients they give the three Vandermonde moment equations on the nonzero weights $c_i a_i^r$. If one $a_i$ is zero, the other two normalized slopes are distinct and the first two moments cannot both vanish, since $r\ge 6$. At most one $a_i$ can be zero. Thus $H_r$ is nonzero and its roots have multiplicity at most two.

Let $D$ be the irreducible projective image curve in the plane, and let $P$ be its only point at infinity. To see the uniqueness, extend $t\mapsto[x(t):y(t):1]$ to $\mathbb P^1$ by homogenizing all three coordinates at the larger degree of $x,y$. The map has no base point, and only $t=\infty$ maps to the line at infinity. Its image is closed and equals $D$. The irreducible homogeneous equation of $D$ divides the homogenization of $H$, so its restriction to the line at infinity is a nonzero binary form dividing $H_r$. It vanishes only at $P$, with multiplicity equal to $\deg D$. Consequently $\deg D\le2$.

Let $\widetilde D$ be the normalization of $D$. The map from $\mathbb P^1$ factors through $\widetilde D$ and is surjective there. The normalization is a line or a nonsingular conic over $k$, hence isomorphic to $\mathbb P^1$. There is only one point above infinity, since there was just one point on the source mapping to infinity. The pullback of the line at infinity to $\widetilde D$ is supported at that point and has degree $\deg D\le2$. Thus the affine coordinate functions on the plane, and hence the three original inputs, are polynomials of degree at most two in a parameter on $\widetilde D$ with a simple pole at that point. They are distinct and nonconstant, since the originals are. The relation descends to these functions by injectivity of pullback along the dominant map. Theorem 1 excludes it. This proves the upper bound. The generic quartic and quintic dependences from Theorem 2 already use affine inputs, so they lie in the stated family and prove sharpness. [Correia, Theorems 1–2](https://doi.org/10.5281/zenodo.24971872)

### Proof of Theorem 4

Use the centered monic coordinates above. Theorem 3 and the two-input result give the assertion about the affine span and the weights. A unique input of largest degree contributes a unique term of highest degree, so the two degree patterns in the statement are exhaustive.

In the first pattern the weights of the top two inputs are in the ratio forcing cancellation of their leading terms. Put $s=\deg(p_2-\rho p_1)$. This polynomial is nonconstant by Theorem 3, since an affine relation between a pair makes the four polynomials $1,p_1,p_2,p_3$ linearly dependent. In the top pair, dividing by the nonzero weight of $p_2$, the contribution from their $r$th powers is $p_2^r-(\rho p_1)^r$ of degree $(r-1)d+s$. All lower outer terms of the top pair have degree at most $(r-2)d$. The smaller input contributes a polynomial of degree $rf$. The identity forces $(r-1)d+s=rf$.

In the equal-degree pattern, choose a basis $(x,y,z)$ of the span of the centered inputs with distinct leading degrees $(d,s,e)$. Gaussian elimination in descending order of degree gives such a basis. Its lowest degree is positive by independence with $1$. These degrees are unchanged under centering the inputs, since both spans identify with the same subspace modulo constants. Write $p_i=a_i x+b_i y+c_i z$ with each $a_i\ne0$ and the coefficient matrix invertible. Let $u_i$ be the nonzero relation weights, put $w_i=u_i a_i^r$, $B_i=b_i/a_i$, $C_i=c_i/a_i$. Comparison at degrees $rd$ and $(r-1)d+s$ gives
$$
\sum_i w_i=\sum_i w_i B_i=0.
$$
The $B_i$ are not all equal by invertibility. If exactly two were equal, the two displayed equations would force the singleton weight to vanish. Hence they are pairwise distinct. Vandermonde implies $\sum_i w_i B_i^2\ne0$. The coefficient matrix with rows $(1,B_i,C_i)$ is invertible, so $\sum_i w_i C_i\ne0$ as well.

After the first two cancellations, the terms of largest possible degrees from $\sum_i u_i p_i^r$ are $r(\sum_i w_i C_i)x^{r-1}z$ and $\binom r2(\sum_i w_i B_i^2)x^{r-2}y^2$. Every other term has degree less than the larger of their degrees. In particular a monomial of order at least three in $y,z$ has degree at most $(r-3)d+3s<(r-2)d+2s$, and the terms of order two involving $z$ have smaller degree than $x^{r-2}y^2$. All lower outer powers contribute degrees at most $(r-2)d$. Both displayed terms have nonzero coefficients and their degrees must coincide. Thus $(r-1)d+e=(r-2)d+2s$, giving the claimed progression. $\square$

## 8. Cubic inputs

### The three highest coefficients in a power

Use the planar open from Section 7 and center the outer polynomial. For an equal-degree relation, let $d,d-a,d-2a$ be the basis degrees from Theorem 4, with $0<2a<d$. Take monic basis polynomials $x,y,z$ and write $p_i=a_i q_i$ with $q_i=x+B_i y+C_i z+D_i$, $D_i$ constant. Put $w_i=c_i a_i^r$ and $v_i=a_i/a_1$. Comparing at degrees $rd,rd-a,rd-2a$ gives
$$
\sum_i w_i=\sum_i w_i B_i=0,\qquad
\sum_i w_i C_i=-\frac{r-1}{2}\sum_i w_i B_i^2.
\tag{8}
$$
Indeed, the lower powers and terms involving any $D_i$ are below $rd-2a$. At the second and third degrees, contributions from the already canceled terms vanish identically. The $B_i$ are pairwise distinct, as in Section 7. After shifting $x$ by a multiple of $y$ and replacing $t$ by $\mu t$ with $\mu^a=B_2-B_1$, one can renormalize the basis to be monic with $B=(0,1,s)$, $s\ne0,1$. Under the variable change the differences of the $B_i$ are multiplied by $\mu^{-a}$. Normalize the weights to $w=(1-s,s,-1)$, so $\sum w_i B_i^2=s(1-s)$.

For $1\le j<r$ let $M_j$ have columns the coefficients of $q_i^j$ at degrees $jd,jd-a,jd-2a$, in that order. In these three positions, the contributing monomials come from $x^j$, $jB_i x^{j-1}y$, and $jC_i x^{j-1}z+\binom j2 B_i^2 x^{j-2}y^2$. The last summand is absent when $j=1$. Subtracting multiples of the first two rows and factoring $j$ out of each of the last two gives rows $1$, $B_i$, and $C_i+(j-1)B_i^2/2$. The last row has cofactor vector $-w$, so (8) gives
$$
\det M_j=\frac{j^2(r-j)}2 s(1-s).\tag{9}
$$

For $S_j=\sum_i c_i p_i^j$ and $1\le j<r$, put $u_i=w_i v_i^{j-r}$. Up to a common nonzero factor, the coefficient of $x^j$ in $S_j$ is $\sum u_i$, and the coefficient of $x^{j-1}y$ is $j\sum u_i B_i$. Cancellation at both levels holds precisely when $u=w$, since the kernel of the rows $1,B_i$ is spanned by $w$ and $u_1=w_1$. The next coefficient in that case is nonzero by (9). Thus $S_j$ has degree $jd-\delta_j$, with
$$
\delta_j=\begin{cases}
 2a & v_2^{r-j}=v_3^{r-j}=1,\\
 a & \sum_i w_i v_i^{j-r}=0\text{ and }(v_2^{r-j},v_3^{r-j})\ne(1,1),\\
 0 & \text{otherwise.}
\end{cases}\tag{10}
$$

For mixed degrees $(d,d,f)$ put $h=p_2-\rho p_1$ with $\rho=a_2/a_1$. Theorem 4 gives $\deg h=d-r(d-f)>0$, and $c_1+\rho^r c_2=0$. Expanding $p_2^j=(\rho p_1+h)^j$, the terms involving $h$ have degree at most $jd-r(d-f)<jf$. Consequently
$$
\deg S_j=\begin{cases}jd&\rho^{r-j}\ne1,\\ jf&\rho^{r-j}=1.\end{cases}\tag{11}
$$

### Proof of Theorem 5

In the planar open, Theorem 4 excludes mixed degrees at cap three. Independence of $1,p_1,p_2,p_3$ leaves $d=3$, $a=1$. Write $p_i=a_i(t^3+B_i t^2+C_i t+D_i)=a_i q_i$. The change $t\mapsto (B_2-B_1)t-B_1/3$ gives $B=(0,1,s)$ with $s\ne0,1$, after reabsorbing the new leading coefficient into $a_i$. Equation (8) determines $C_3$ from $s,C_1,C_2$. Let $V$ be the open of triples $(s,C_1,C_2)$ with $s(1-s)\ne0$.

The coefficients of $\sum_i w_i q_i^r$ at degrees $3r-3,3r-4,3r-5$ are zero because all lower outer powers have degree at most $3r-6$. Put $Q_i=t^3+B_i t^2+C_i t$. At those degrees the coefficients of $q_i^r$ agree with those of $Q_i^r+rD_iQ_i^{r-1}$, since terms quadratic in $D_i$ have degree at most $3r-6$. The coefficient system in the unknowns $r w_i D_i$ has matrix $M_{r-1}$ computed using $Q_i$. Its determinant is $(r-1)^2s(1-s)/2$ by (9). Thus each $D_i$ is a regular function on $V$ defined over $\mathbb Q$.

Write $A_j=[z^j]\sigma(z)$, and for $2\le m\le r-1$ put
$$
X_i^{(m)}=\lambda_m w_i v_i^{-m},\qquad \lambda_m=A_{r-m}/a_1^m.
$$
The relation is the sum of $\sum_i w_i q_i^r$, the polynomials $\sum_i X_i^{(m)}q_i^{r-m}$, and the constant $A_0\sum_i c_i$. For each $m=2,\ldots,r-1$, read the three coefficients at degrees $3(r-m),3(r-m)-1,3(r-m)-2$. All contributions from earlier indices are already determined, and later contributions and the constant lie below these degrees. Equation (9) makes this system invertible, so each $X_i^{(m)}$ and $\lambda_m=X_1^{(m)}/w_1$ is a regular function on $V$.

If $r\ge7$, the five coefficients $A_{r-2},\ldots,A_{r-6}$ lie in the image of the four-dimensional parameter space $V\times\mathbb G_m$ under $(s,C_1,C_2,a_1)\mapsto(a_1^m\lambda_m)_{m=2}^6$. The image closure is proper. If $r=6$, both $X_1^{(2)}$ and $X_1^{(3)}$ are nonzero on any point arising from a relation in the planar open. On the open $V_0\subset V$ where they are nonzero, the two ratios
$$
T_m=\frac{X_2^{(m)}w_1}{X_1^{(m)}w_2}\quad(m=2,3)
$$
would equal $v_2^{-m}$, forcing $\Phi=T_2^3-T_3^2=0$. At $(s,C_1,C_2)=(2,0,0)$ the coefficient systems give
$$
D=(153/2,227/4,67),\qquad T_2=99114/148321,\quad T_3=6086213/5103782.
$$
Here $X_1^{(2)}=148321/16$ and $X_1^{(3)}=-2551891/24$. In particular $0<T_2<1<T_3$, so $\Phi\ne0$. The input and output of the exact replay are specified in the appendix. The zero locus of $\Phi$ on the irreducible $V_0$ has dimension at most two. The allowed sextics therefore lie in the image of this zero locus times $\mathbb G_m\times\mathbb A^1$ via the four coordinates $a_1^m\lambda_m$ and the free $A_0$. This image has dimension at most four, below the centered monic sextic dimension five.

The centered monic normalization is an algebraic product with the nonzero leading coefficient and the translation parameter. Thus a proper closure in the centered slice gives a proper closure in the full degree-$r$ space. The finite-type and translation arguments of Section 4 then give the rational open meeting $\sigma(0)=0$. Theorem 2 gives sharpness for the unrestricted affine inputs included at cap three.

## 9. Arbitrary fixed input-degree caps

### The tangent dimension inequality

Fix $r\ge8$ and $M\ge1$. Suppose the finite-type relation incidence for cap $M$ dominates outer space. After restricting to the monic slice, take a reduced irreducible component dominating the full space of monic outers. This slice is still dominant because dividing the outer polynomial by its leading coefficient preserves every relation. Work over $\mathbb C$. At a general smooth point of the component the differential of the projection is onto by generic smoothness. We may choose the point in the planar open, with the input degrees and the basis degrees of Theorem 4 constant on a neighborhood. Indeed the conditions on the input degrees are coefficient vanishing conditions, and the basis degrees come from ranks of the coefficient matrix modulo constants using descending degree. We also choose it so that each power equality and moment vanishing used below holds there only if it holds identically on the component. Each such equality is a regular condition on a chart with nonzero leading coefficients and weights. Only finitely many exponents occur. A fixed outer-variable translation, applied to this point and its component, makes the outer centered and leaves the tangent projection onto the **full monic** coefficient space. Neither the degrees of normalized input differences nor the weight and leading ratio equations change under this translation.

Write $d_i=\deg p_i$. Lifting the monic coefficient direction $z^j$, for $0\le j<r$, gives
$$
S_j+\sum_i\dot c_i^{(j)}\sigma(p_i)+\sum_i c_i\sigma'(p_i)\dot p_i^{(j)}=0,
\qquad \deg\dot p_i^{(j)}\le d_i.\tag{12}
$$
Let $\kappa$ be the dimension of the image of the tangent space under projection to the weight space $\mathbb C^3/\mathbb C c$. It is at most two, at most one if the weights satisfy a fixed linear equation, and zero if their projective class is fixed.

Choose an increasing list $J$ of indices $j$ with nonzero $S_j$ of strictly increasing degree $b_j$. For $H\ge1$, let $h_j$ have degree less than $\min(H,b_{j'}-b_j)$ where $j'$ is the next index in $J$, and degree less than $H$ at the last index. Introduce $u$ of degree at most $H$. Impose the linear equations
$$
\sum_{j\in J}h_j\overline{\dot c}^{(j)}=0,\qquad
\sum_{j\in J}h_j\dot p_i^{(j)}=u p_i'\quad(i=1,2,3).
\tag{13}
$$
Multiplying (12) by the $h_j$ and summing yields $\sum_{j\in J}h_j S_j=0$, since the two other sums are multiples of the original relation and its derivative in $t$. If any $h_j\ne0$, its largest index with nonzero $h_j$ contributes a degree higher than every preceding product. Hence all $h_j$ vanish, and $u$ vanishes because an input is nonconstant.

The number of unknowns is $2H+1+\sum\min(H,b_{j'}-b_j)$, the sum being over consecutive indices. There are at most $\kappa H+3H+\sum d_i$ equations. If two polynomial equations can be replaced by equations of degrees lower by a total of $E$, subtract $E$ from this count. Thus a contradiction follows whenever
$$
\sum\min(H,b_{j'}-b_j)\ \ge\ (1+\kappa)H+\sum_i d_i-E.\tag{14}
$$
Unless specified, $E=0$. The positive-index degrees from (10) and (11) increase strictly. For (10) this follows from $2a<d$, and for (11) from $j(d-f)<d$ when $j<r$. Include $0$ only when $S_0\ne0$.

### Rigidity of three vanishing moments

We use the following elementary fact. Suppose $x,y$ and nonzero weights $w_1,w_2,w_3$ are rational functions on a complex irreducible variety, and $\sum_i w_i=0$. If for three positive integers $t_1<t_2<t_3$
$$
w_1+w_2 x^{t_i}+w_3 y^{t_i}=0,
\qquad (x^{t_i},y^{t_i})\ne(1,1)\quad(i=1,2,3),\tag{15}
$$
then $x,y$ are constant. Here $x,y$ are nonzero. Neither denominator $x^{t_i}-1$ vanishes identically, since the corresponding equality would force $y^{t_i}=1$. The three quotients $(y^{t_i}-1)/(x^{t_i}-1)$ are equal to $-w_2/w_3$. If the image in $(x,y)$ has positive dimension, restrict to an irreducible curve in its closure meeting the open where these quotients are defined, with at least one of $x,y$ nonconstant. Work on its smooth projective model and take $(w_1,w_2,w_3)$ to be $(-w_2-w_3,w_2,w_3)$ with $w_3=1$ and $w_2$ the negative of that quotient. These weights are nonzero on a dense open, and (15) holds as an identity.

If $y=cx$, with $x$ nonconstant, use a zero of $x$. Subtract 1 from each quotient. The resulting functions have orders $t_i\operatorname{ord}(x)$ there unless $c^{t_i}=1$, when the function is zero. Equality forces all three to vanish, giving $w_1=0$. If $\operatorname{ord}_P(x)=\operatorname{ord}_P(y)$ at every point, $y/x$ is constant and this case applies. Otherwise choose a point where the orders $p,q$ differ. If both are nonzero, the valuations of the three summands in (15) are affine functions of $t_i$ with three distinct slopes $0,p,q$. The minimum of three lines with distinct slopes can be tied at at most two distinct abscissae, whereas each zero sum requires a tied minimum. After exchanging $x,y$ if necessary, the remaining case has $p\ne0,q=0$. Write $c=y(P)\in\mathbb C^*$. If $y$ is constant, a pole of $x$ gives distinct orders of the three quotients. Otherwise write $n=\operatorname{ord}_P(y-c)>0$.

If $p<0$, the orders of the quotients are $-t_i p$ or $n-t_i p$ according as $c^{t_i}\ne1$ or $c^{t_i}=1$. At most two of these orders can agree. If $p>0$, equality of the residues of the quotients gives $c^{t_i}=c^{t_1}$ for all $i$. If this common value is 1, the leading coefficients of the quotients are proportional to $t_i$ and cannot agree. Otherwise compare, for $i=2,3$,
$$
y^{t_i}-y^{t_1}=(y^{t_1}-1)\frac{x^{t_i}-x^{t_1}}{x^{t_1}-1}.
$$
The right sides have the same nonzero leading coefficient. The leading coefficients on the left are proportional to $t_i-t_1$, with the same nonzero multiplier. This final contradiction proves the fact.

### Equal input degrees

Use $b_j=jd-\delta_j$ from (10). For consecutive indices and $H=d$, a gap contributes $d-\max(0,\delta_{j+1}-\delta_j)$ to (14). Set $\delta_0=0$ if $S_0\ne0$. We call the sum of the subtracted terms the upward variation. Use the joint order $L$ of $v_2,v_3$ when it exists and is at most $r-1$.

If $L=1$, the weights sum to zero and $\kappa\le1$. All $r-2$ positive-index gaps have size $d$, which suffices for (14).

If $L=2$, the ratios $v_i$ are constant on the component. The leading-degree cancellation gives the fixed equation $\sum v_i^r c_i=0$, so $\kappa\le1$. Furthermore $p_i/v_i-p_1$ has degree at most $d-a$ identically on the component for $i=2,3$. Subtract the first input equation in (13) from each of the other two after division by $v_i$. These two equations now have degree at most $H-1+d-a$: the tangent variations preserve the coefficient vanishing, and the difference of the input derivatives has degree at most $d-a-1$. Thus take $E=2a$. At odd $r-j$ the moment is nonzero: the three sign patterns other than $(1,1,1)$ for $v$ give $2,-2s,2(1-s)$. At even $r-j$ the deficit is $2a$. Take $J=\{1,\ldots,r-1\}$ and $H=d+2a$. Every gap is at most $H$, and their sum is $(r-2)d+\delta_1\ge6d$ since $\delta_{r-1}=0$. The right side of (14) is at most $5d+2a<6d$.

Now suppose $3\le L\le r-1$. The ratios are fixed, so $\kappa\le1$. There is at most one nonzero class $t$ modulo $L$ with $w_1+w_2v_2^t+w_3v_3^t=0$. To see this, set $\alpha=w_2/w_1$, $\beta=w_3/w_1$. The equality implies $|1+\alpha v_2^t|=|\beta|=|1+\alpha|$. Thus $\alpha v_2^t$ lies on the circle of radius $|\alpha|$ and has real part $\operatorname{Re}\alpha$. One possibility is $\alpha v_2^t=\alpha$, which forces $v_2^t=v_3^t=1$. The other fixes $v_2^t$ and then $v_3^t$, so gives at most one class. Using $-t$ in place of $t$ gives the same uniqueness for the moments in (10).

If there is no exceptional nonzero class, the only nonzero deficits equal $2a$ at $L\mid (r-j)$. If $L\mid r$, use the positive indices. At most $r/L-1$ of the $r-2$ transitions have a positive jump, so the gap sum is at least $(r-1-r/L)d$. For $r\ge9$ this is at least $5d$. For $r=8$ and $L\mid r$, $L=4$ and the bound is $5d$. If $L\nmid r$, then $S_0\ne0$. There are at most $\lfloor(r-1)/3\rfloor$ upward jumps in $r-1$ transitions, leaving a gap sum at least $\lceil2(r-1)/3\rceil d\ge5d$. Both bounds give (14).

If an exceptional nonzero class occurs, the leading and exceptional moment equations are independent homogeneous equations with fixed coefficients in $w$. Thus the projective weights are fixed and $\kappa=0$. Use the positive indices, with $m=r-2$ transitions. For $L=3$, a period of the deficits consists of $0,a,2a$ in some order. Its upward variation around the cycle is $2a$, and the total variation across $m$ transitions is at most $2a\lceil m/3\rceil$. The gap sum is at least $(m-\lceil m/3\rceil)d\ge4d$ for $m\ge6$. For $L\ge4$ and $m\ge7$, at most $\lceil m/4\rceil$ destinations in each of the two relevant classes can contribute. Thus the loss is at most $3a\lceil m/4\rceil$. The bound $m-\tfrac32\lceil m/4\rceil\ge4$ holds directly for $m=7,8,9,10$ and follows from $\lceil m/4\rceil\le(m+3)/4$ for $m\ge11$. If $m=6$, the destinations have $r-j=1,\ldots,6$, with at most one multiple of $L\ge4$ and at most two occurrences of the exceptional class. The loss is at most $4a<2d$. This proves (14) in all cases with $3\le L\le r-1$.

Finally suppose no integer $1\le t\le r-1$ satisfies $v_2^t=v_3^t=1$. Every positive-index deficit is $0$ or $a$. If at most two moments vanish, the variation is at most $2a<d$. With $S_0\ne0$, there are at least seven gaps and $\kappa\le2$, so the gap sum exceeds $6d$. With $S_0=0$, there are at least six gaps and $\kappa\le1$, so it exceeds $5d$. If three moments vanish, apply (15) with $x=v_2^{-1}$ and $y=v_3^{-1}$. These ratios are fixed, and the leading equation and any one of the vanishing moment equations fix the projective weights, giving $\kappa=0$. On the positive indices, at most $\lceil m/2\rceil$ of $m=r-2\ge6$ transitions can rise from $0$ to $a$. The gap sum exceeds $(m-\tfrac12\lceil m/2\rceil)d\ge4d$. This completes the equal-degree proof.

### Mixed input degrees and the open

Use (11); the deficit $\delta_j$ is either zero or $j(d-f)<jd/r$. If no $\rho^t=1$ for $1\le t\le r-1$, every positive-index degree is $jd$. As above include $0$ when possible. At least seven gaps with $\kappa\le2$, or six gaps with $\kappa\le1$, suffice at $H=d$ since $\sum_i d_i=2d+f<3d$.

If $\rho=1$, then $c_1+c_2=0$, $S_0=c_3\ne0$ and $\kappa\le1$. Use $H=f$ and $0,\ldots,r-1$ with gaps all $f$. The inequality follows from $(r-4)f>2d$, since $f>(r-1)d/r$ and $r\ge8$.

Otherwise let $2\le L\le r-1$ be the order of $\rho$. The ratio is fixed, so $c_1+\rho^r c_2=0$ gives $\kappa\le1$. If $S_0=0$ the two fixed weight equations are independent, giving $\kappa=0$. For $H=d$, the total upward variation is at most the sum of deficits over the multiples of $L$ in the exponent $r-j$, which is less than $(r-1)d/4$. Indeed, it is at most $d/r$ times $\sum_{k=1}^{\lfloor(r-1)/2\rfloor}(r-2k)$, by comparing the $k$th multiples of $L$ and 2. That sum times $1/r$ is $(r-2)/4$ for even $r$ and $(r-1)^2/(4r)$ for odd $r$. If $S_0\ne0$, the remaining gap sum exceeds $3(r-1)d/4\ge5d$ for $r\ge8$. If $S_0=0$, it exceeds $(3r-7)d/4\ge4d$. Both meet (14). The tangent calculation therefore contradicts dominance in every case.

The finite-type closure and translation argument of Section 4 now gives the open over $\mathbb Q$ for Theorem 6. Over $\mathbb C$, for fixed $r\ge8$, the intersection over $M$ is the complement of a countable union of proper closed sets. It is dense and nonempty, for example by Baire's theorem in the complex topology. Each polynomial in it separates every triple of unbounded input degree. The same argument applies in the hyperplane of outers vanishing at zero. This argument leaves open whether the intersection contains a nonempty Zariski open.

## 10. Explicit Morse polynomials and their separated surfaces

### The critical values

Put $b_1=1$, $b_2=r$, $\lambda=-r^{-r}$. Then $\sigma_0(0)=0$ and its leading coefficient is $1+\lambda\ne0$. Let $u=\lambda/(1+\lambda)$ and $b=b_2-b_1$. Translate the variable by $(b_1+\lambda b_2)/(1+\lambda)$ and divide by $1+\lambda$. This gives
$$
(1-u)(z+ub)^r+u(z-(1-u)b)^r.
$$
The coefficient of $z^{r-1}$ vanishes. The next two coefficients are $\binom r2 u(1-u)b^2$ and $\binom r3 u(1-u)(2u-1)b^3$, both nonzero. Proposition 2.1 of Kohn et al. therefore supplies separation for pairs.

A critical point has $\omega^{r-1}=-\lambda$, where $\omega=(z-1)/(z-r)$. The point $z=r$ is noncritical, and $\omega=1$ is excluded. The fractional linear change shows there are $r-1$ simple critical points. Substitution gives their values as $-\lambda(r-1)^r/(\omega-1)^{r-1}$. If two distinct points $\omega,\eta\omega$ have the same value, there are $(r-1)$st roots of unity $\eta,\zeta\ne1$ such that $(\eta-\zeta)\omega=1-\zeta$. If $\eta=\zeta$ this is impossible. Otherwise $|\eta-\zeta|\le2$ and $|1-\zeta|\ge 2\sin(\pi/(r-1))\ge4/(r-1)$. But $|\omega|=r^{-r/(r-1)}<1/r$. This gives distinct critical values. The argument of Section 6 gives symmetric monodromy, and the critical-value argument of Section 4 gives indecomposability. These properties hold over any algebraically closed characteristic-zero field by base change from the rational coefficients.

### Cancellation among powers

We give the polynomial power estimate used here, following the Wronskian argument of Newman and Slater, Section 3. [Newman and Slater](https://doi.org/10.1016/0022-314X(79)90027-1) Suppose a minimal linear relation involves $s\ge3$ powers $g_i^r$ of pairwise nonproportional nonzero polynomials. Remove the common gcd of the bases. Their maximum degree $D$ is positive. Let $W$ be the nonzero Wronskian of any $s-1$ powers. The possible choices give proportional Wronskians by minimality. At each finite point choose to omit a base nonzero there, which exists by the gcd condition. In the column of a base of multiplicity $m$ the derivatives of orders $0,\ldots,s-2$ vanish to order at least $rm-(s-2)$, or zero if this is negative. Summing over the zeros gives $\deg W\ge (r-(s-2))\sum_i\deg g_i$. Choosing to omit a base of degree $D$ also gives $\deg W\le r\sum_i\deg g_i-rD-\binom{s-1}{2}$. Combining,
$$
rD+\binom{s-1}{2}\le (s-2)\sum_i\deg g_i\le s(s-2)D.
$$
Thus $r<s(s-2)$. There is no minimal relation of length two among powers of nonproportional polynomials either. For $r\ge24$, a relation among at most six such powers therefore vanishes separately within each proportionality class of the bases.

For entire functions the same classwise conclusion at $r\ge25$ follows from the Fermat theorem of Toda, Fujimoto and Green in the form stated by Shiffman and Zaidenberg, proof of Theorem 1. [Green, Theorem 1](https://doi.org/10.2307/2373660) · [Shiffman and Zaidenberg, proof of Theorem 1](https://arxiv.org/abs/math/0101126)

In that statement, a holomorphic map to $\sum_{j=1}^m Z_j^r=0$ with $r\ge(m-1)^2$ has the nonzero homogeneous coordinates partitioned by proportionality, and the sums of powers vanish on each class. To apply it to a relation among at most six entire functions, absorb the nonzero coefficients into $r$th roots, omit identically zero coordinates, and cancel common zeros to give a holomorphic map to projective space. The statement extends across the canceled zeros by the identity theorem. A constant projective map likewise satisfies the classwise conclusion directly.

### Classification of the cancellations

Consider a relation $\sum_{i=1}^3 c_i\sigma_0(q_i)=0$ with all $c_i\ne0$. We first take all $q_i$ to be nonconstant in either the polynomial ring or the field of meromorphic functions on $\mathbb C$. In the meromorphic application the relation comes from the six homogeneous entire functions $X_i-b_j W$, with $q_i=X_i/W$ and $W\not\equiv0$. The entire classwise conclusion passes to the meromorphic bases by division by $W$. Every proportionality class of the six bases $q_i-b_j$ has size at least two. The two bases for a given $i$ cannot be proportional by nonconstancy, so each class has size at most three. There are two possibilities.

For two classes of size three, label the classes by the two bases of $q_1$. If an input puts its $b_1$ base in the same class as $q_1-b_1$, the two proportionalities force equality with $q_1$: their proportionality constants agree by comparing the coefficients of $q_1$, and subtraction of the base identities gives constant 1. If its bases are switched, the analogous subtraction gives constant $-1$, so that input equals $b_1+b_2-q_1$. If both orientations occur, two inputs have one orientation and the other input the opposite, after relabeling. With the same-orientation weights summed to $C$ and the remaining weight $c_k$, the class equations are
$$
C+(-1)^r\lambda c_k=0,\qquad \lambda C+(-1)^r c_k=0.
$$
They force $\lambda^2=1$. Since $\lambda^2\ne1$, all inputs are equal and $c_1+c_2+c_3=0$.

For three classes of size two, regard each class as an edge joining the two input labels. Every vertex has degree two and no edge is a loop. The graph is a triangle. The numbers of $b_1$ bases on its edges are, up to permutation, $(2,1,0)$ or $(1,1,1)$. In the first case, label so that
$$
q_2-b_1=\xi(q_1-b_1),\qquad q_3-b_1=\eta(q_1-b_2),\qquad
q_3-b_2=\theta(q_2-b_2).
$$
Comparing coefficients of the nonconstant $q_1$ gives $\eta=\xi\theta$. The class equations give $\xi^r=-c_1/c_2$, $\eta^r=-\lambda c_1/c_3$, $\theta^r=-c_2/c_3$. Hence $\lambda=-1$. In the second case the edges can be oriented cyclically so that each $q_{i+1}-b_2=\xi_i(q_i-b_1)$, with indices modulo three. Here $\prod_i\xi_i=1$ by comparison of the nonconstant coefficient around the cycle, whereas $\xi_i^r=-c_i/(\lambda c_{i+1})$ by the class equations. This forces $\lambda^3=-1$. Neither value is possible for $\lambda=-r^{-r}$.

For polynomial inputs over $\mathbb C$, no relation with all three inputs pairwise distinct survives. Over an arbitrary characteristic-zero field, restrict along a line as in Section 2, then embed the finitely generated field of all coefficients and weights of a proposed relation into $\mathbb C$. This proves separation for every degree and variable count.

### Entire curves and the seven exceptional lines

For $r\ge25$ let $f:\mathbb C\to \overline S_{c,\sigma_0}$ be a holomorphic curve. In projective coordinates $[X_1:X_2:X_3:W]$, the surface is given by the sum of the three homogenized compositions. The curve has a reduced entire representation, since the pullback of the tautological line bundle to $\mathbb C$ is holomorphically trivial. If $W\equiv0$, the image is in the smooth plane curve $\sum c_i X_i^r=0$. Its genus is $(r-1)(r-2)/2\ge2$ when the $c_i$ are nonzero, so any entire map to it is constant. Otherwise use $q_i=X_i/W$. When all are nonconstant, the preceding classification forces $\sum c_i=0$, an excluded case.

If one coordinate is constant, say $q_1=\alpha$, combine all its bases into the single term $c_1\sigma_0(\alpha)W^r$. If both remaining coordinates are nonconstant, the class of $W$ cannot meet a base of either. The classwise conclusion implies $\sigma_0(\alpha)=0$. The other four bases split into two cross-input pairs. Matching the same shifts gives $q_2=q_3$ and $c_2+c_3=0$, while matching opposite shifts gives $q_3=b_1+b_2-q_2$ and $\lambda^2=1$ by the two class equations. If two coordinates are constant and the third is nonconstant, combine the constant terms. Both bases of the nonconstant coordinate would then have singleton classes, which is impossible. Three constant coordinates force $f$ constant. This proves that the projective surface is Brody hyperbolic for the stated weights. Compactness makes it Kobayashi hyperbolic by Brody's criterion for compact complex spaces. [Brody, pp. 215–216](https://doi.org/10.1090/S0002-9947-1978-0470252-3)

Equivalently, one can apply the reparametrization lemma using the Fubini–Study metric in the ambient projective space: normalized disks whose derivatives grow without bound would limit to a nonconstant entire curve in the closed surface. Each excluded weight line does yield projective lines in the surface. If a weight vanishes, vary the corresponding coordinate with the other two zero. If a pair sums to zero, take those coordinates equal and the third zero. If all three sum to zero, use the diagonal. These constructions use $\sigma_0(0)=0$.

## Appendix: Verification

The proofs of the universal statements are written. They use no Lean verification. The first edition received independent AI review. For this edition, the proof and replay have been checked by AI. The written proofs and exact arithmetic checks received independent AI review. Human expert review and Lean kernel verification are pending.

For the quartic and quintic, the replay inputs are the two coefficient vectors, weights and input triple in Section 5. Coefficient expansion and separate evaluation at rational points both give zero for the two relations and recover the displayed nonzero Jacobian determinants. For the cubic sextic check in Section 8 the input is $(r,s,C_1,C_2)=(6,2,0,0)$, with $B=(0,1,2)$, $C=(0,0,-5)$ and $w=(-1,2,-1)$. The replay expands powers in $\mathbb Q[t]$, solves the three systems by rational elimination and gives $D$ and the two ratios shown in Section 8. It returns $\Phi=-95503130132018262253328771353/84994762846415953744629987364$. Further exact samples check the quadratic translation, planar contact, gap estimates and the explicit Morse coefficients. The general identities, gap inequalities and geometric arguments are proved in the text.

Run the following from the replay archive root with Python 3.14.4. The manifest checks each input script and expected output. The archived replay uses exact Python standard-library arithmetic. All five scripts replayed in 3.79 seconds on an Intel Core i5-10400 at 2.90 GHz. The degree and witness samples check 541,370 gap estimates and 17 exact coefficient cases.

```sh
bash replay.sh
```

### Carried forward

| Source | Theorem | Location |
| --- | --- | --- |
| 10.5281/zenodo.24971872 | Theorem 1 | Theorem 1, §§2–4, quadratic replay |
| 10.5281/zenodo.24971872 | Theorem 2 | Theorem 2, §§4–5, two affine replays |
| Earlier planar manuscript (8 December 2026) | Theorem 1 | Theorem 3, §§6–7, planar replay |
| Earlier planar manuscript (8 December 2026) | Theorem 2 | Theorem 4, §7, planar replay |

**AI use and credit.** OpenAI Codex (GPT-6, serving variant unspecified) developed the first edition and the planar proof, verified and tightened the added arguments, proved the degree-eight extension, wrote the replay and prepared this edition. Google Gemini (reported as Gemini 4 Neon) independently reviewed the first edition and developed the cubic, degree-nine and explicit-witness arguments underlying the new proofs. We thank the original conjecture authors and the authors of the methods cited here. The author takes responsibility for the content as published.

See the published PDF for citation and availability information.

## References

- Kathlén Kohn, Giovanni Luca Marchetti, Alex Massarenti and Massimiliano Mella. *Linear Independence of Polynomial Compositions and Identifiability of Deep Neural Networks*. arXiv:2608.27113v1, 2026. [Preprint](https://arxiv.org/abs/2608.27113v1)
- Xiaotian Chang and Yacoub Hendi. *Linear Independence of Polynomial Compositions with Bounded Input Degree*. arXiv:2610.20825v1, 2026. [Preprint](https://arxiv.org/abs/2610.20825v1)
- Donald J. Newman and Morton Slater. *Waring's problem for the ring of polynomials*. J. Number Theory 11(4), 477–487, 1979. [DOI](https://doi.org/10.1016/0022-314X(79)90027-1)
- Dijana Kreso and Robert F. Tichy. *Diophantine equations in separated variables*. Period. Math. Hungar. 76, 47–67, 2018. [DOI](https://doi.org/10.1007/s10998-017-0195-y)
- The Stacks Project Authors. *The Stacks Project*. [Theorem 29.23.3](https://stacks.math.columbia.edu/tag/054K) · [Section 53.12](https://stacks.math.columbia.edu/tag/0C1B)
- Mark Lee Green. *Some Picard theorems for holomorphic maps to algebraic varieties*. Amer. J. Math. 97(1), 43–75, 1975. [DOI](https://doi.org/10.2307/2373660)
- Bernard Shiffman and Mikhail Zaidenberg. *Hyperbolic hypersurfaces in projective space of Fermat-Waring type*. Proc. Amer. Math. Soc. 130(7), 2031–2035, 2002. [Preprint](https://arxiv.org/abs/math/0101126)
- Robert Brody. *Compact manifolds and hyperbolicity*. Trans. Amer. Math. Soc. 235, 213–219, 1978. [DOI](https://doi.org/10.1090/S0002-9947-1978-0470252-3)
- Tomás Correia. *Six is the sharp generic outer-degree threshold for triples of polynomial inputs of total degree at most two (computer-assisted)*. 8 December 2026. [DOI](https://doi.org/10.5281/zenodo.24971872)
