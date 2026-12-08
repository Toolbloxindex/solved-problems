# Six is the sharp generic outer-degree threshold for triples of polynomial inputs of total degree at most two (computer-assisted)

Tomás Correia · Independent researcher · 8 December 2026

## 1. Introduction

In August 2026, Kohn, Marchetti, Massarenti and Mella posed Conjecture 1.2, motivated by the identifiability of networks with polynomial activations. It asks for a single nonempty Zariski open of degree-$r$ outer polynomials that simultaneously separates all distinct nonconstant input tuples of size $k$, for every sufficiently large $r$. Their Proposition 2.1 gives the sharp threshold of three for two inputs. Their Theorem 2.5 gives a sufficient outer degree of 42 for triples at input-degree cap two. Chang and Hendi's Theorem 1.1 lowered the sufficient degree to 13 for each fixed input-degree cap, with an open set that may depend on the cap. We determine the sharp threshold for triples at cap two. [Conjecture 1.2, Proposition 2.1 and Theorem 2.5](https://arxiv.org/html/2608.27113v1) · [Theorem 1.1](https://arxiv.org/html/2610.20825v1#S1)

**Theorem 1.** For every integer $r\ge 6$, there is a nonempty $\mathbb Q$-defined Zariski open $U_r$ in the space of degree-$r$ polynomials. For every extension $L/K$ of characteristic-zero fields, every $\sigma\in U_r(K)$, every $n\ge 1$, and every triple of pairwise distinct nonconstant polynomials $p_i\in L[t_1,\ldots,t_n]$ of total degree at most two, the polynomials $\sigma(p_i)$ are linearly independent over $L$. The open $U_r$ can be chosen to meet the hyperplane $\sigma(0)=0$.

**Theorem 2.** In each of outer degrees four and five, over an algebraically closed characteristic-zero field, a nonempty Zariski open of outer polynomials admits a dependence with three distinct nonconstant affine inputs and three nonzero weights. Thus six is the sharp eventual threshold both for affine inputs and for inputs of total degree at most two. The affine upper and lower conclusions also hold for triples $p_i=a_i h+b_i$ for any common nonconstant polynomial $h$, with $a_i\ne0$ and distinct pairs $(a_i,b_i)$. Conjecture 1.2 for three inputs of unbounded degree remains open, with $R(3)\ge6$ over algebraically closed characteristic-zero fields if the threshold exists.

For three quadratics with distinct centers, the evenness of each composition determines its nonconstant part by applying a translation operator to one common even polynomial. Centering again, this time in the square variable, gives a triangular system for the first coefficients of $\sigma$. We bound its image dimension in Section 3. Section 4 handles common centers, affine inputs and mixed degrees. Section 5 proves sharpness with exact quartic and quintic relations.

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

The coefficients of each relation vanish at the corresponding point. Let $F$ be their column vector in increasing order and write $p_i=a_i t+b_i$ for $i=2,3$. For the quintic the Jacobian of $F$ in $(a_2,b_2,a_3,b_3,c_2,c_3)$ has determinant $167040470731968/316606793370175$. For the quartic fix $b_3=3$ and delete that column, which gives determinant $46002162816/502679375$. The columns are the coefficients of $c_i t\sigma'(p_i),c_i\sigma'(p_i),\sigma(p_i)$ in the indicated order with the specified deletion. The verification appendix gives two exact checks of each relation and determinant.

In each case vary the centered monic outer coefficients by independent formal variables. Solve for the five or six varying input and weight coordinates over the formal power series ring, retaining the displayed point at the origin. At each homogeneous degree, the same invertible Jacobian solves the linear equation for the next corrections. The nonzero slopes, pairwise distinct inputs and nonzero weights persist, since the relevant differences and coordinates have the displayed constant terms. The outer coefficient ring injects into the series ring, so the relation incidence projects dominantly. After any extension to an algebraically closed characteristic-zero field, the injection persists by flatness. The incidence morphism is of finite type between affine schemes after inverting the product of the required nonzero coordinates and slope differences. Chevalley's theorem gives a constructible image, and a dense constructible subset of the irreducible outer coefficient space contains a nonempty open. Each field-valued point of that open has a field-valued point in its fiber by the Nullstellensatz. Undoing normalization gives both bad opens. Substitution of a common nonconstant $h$ is injective, so these dependent affine triples also give dependence with any such right factor. Together with Lemma 3 and Theorem 1, this proves Theorem 2. [Stacks Project, Theorem 29.23.3](https://stacks.math.columbia.edu/tag/054K)

## Verification

Written proof with exact rational certificate checks and independent AI review. Human expert review and Lean kernel verification are pending.

The rational certificate consists of the two outer coefficient vectors, input triples and weight vectors given in Section 5, with a square Jacobian for each relation. The first implementation expands the polynomial relation and computes the coefficient Jacobian determinant by rational elimination. The second evaluates the relation and the Jacobian columns at $r+1$ rational points and converts the determinant back using the evaluation Vandermonde determinant. It computes the determinant by permutation expansion. Both yield the zero relation and the two displayed determinants. The quadratic replay checks the translation identity on exact examples, reproduces the binomial coefficient identities and checks the finite root-of-unity collision counts.

The bundled replay uses Python 3.14.4 and exact standard-library rational arithmetic. It was checked on an Intel Core i5-10400 at 2.90 GHz. Run the following from the extracted replay archive. The script checks file hashes against the bundled manifest and reproduces the three recorded outputs. The paper's data and code declaration gives the archive checksum.

```sh
bash replay.sh
```

The affine bound, the common-right-factor consequence and both sharpness certificates were obtained in earlier work by the same project on 8 December 2026. They are proved here in Sections 4 and 5 and use the same replay commands.

## AI-use statement

OpenAI Codex (GPT-6, serving variant unspecified) developed the proofs, searched the literature, implemented the exact checks and prepared the paper and website summary. Gemini 4 Neon independently reviewed the proofs and recomputed key checks. The author takes responsibility for the content as published.

## References

1. Kathlén Kohn, Giovanni Luca Marchetti, Alex Massarenti and Massimiliano Mella. *Linear Independence of Polynomial Compositions and Identifiability of Deep Neural Networks*. arXiv:2608.27113v1, 2026. Conjecture 1.2 and Proposition 2.1. [arXiv](https://arxiv.org/abs/2608.27113v1)
2. Xiaotian Chang and Yacoub Hendi. *Linear Independence of Polynomial Compositions with Bounded Input Degree*. arXiv:2610.20825v1, 2026. Theorem 1.1. [arXiv](https://arxiv.org/abs/2610.20825v1)
3. The Stacks Project Authors. *The Stacks Project*, Morphisms of Schemes, Theorem 29.23.3. [Tag 054K](https://stacks.math.columbia.edu/tag/054K)
