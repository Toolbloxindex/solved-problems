# Proof

Faifman, Vernicos and Walsh ask whether a centered forward Funk ball in an origin-symmetric convex body has at least the Holmes–Thompson volume of a ball of the same radius in a Hanner polytope. Their stronger ratio conjecture asks whether the quotient of those volumes is nondecreasing. They prove the fixed-radius comparison for unconditional bodies. Their asymptotic formula relates the leading term at large radius to the number of flags. Winter proved the resulting endpoint comparison with the Mahler product, Conjecture 10.1 in the same paper. The sharp small-radius volume-product bound in dimension three is due to Iriyeh and Shibata. The normalized pairing moment appearing in the next term was studied by Kuperberg and Klartag in connection with an upper bound. [Faifman–Vernicos–Walsh, Conjecture 1.1, p. 3774, Theorems 1.2–1.3, p. 3775, and Conjectures 10.1–10.2, p. 3808](https://doi.org/10.2140/gt.2025.29.3773), [Winter, Corollary 2](https://arxiv.org/abs/2610.09990v1), [Iriyeh–Shibata, Theorem 1.1](https://doi.org/10.1215/00127094-2019-0072), [Klartag, equation (8) and Proposition 1.5](https://doi.org/10.1016/j.aim.2018.03.009)

A Hanner polytope is obtained from centered intervals by finite Cartesian products and polarity. In dimension three these are the linear images of the cube and octahedron. Let \(K^\circ=\{y:\langle x,y\rangle\le 1\text{ for all }x\in K\}\) and let \(V_K(R)\) denote the Holmes–Thompson volume of the forward Funk ball of radius \(R\) centered at zero. Our contribution is the sharp lower bound for the normalized pairing moment on the class below and the resulting finite-radius inequalities on an explicit interval. We use the product and polarity identities of Faifman, Vernicos and Walsh and give an all-radius application of the known ellipsoid formula.

**Theorem 1.** Suppose a full-dimensional origin-symmetric polytope \(K\subset\mathbb R^3\) has at most eight vertices or at most eight facets. For independent uniform \(X\in K\) and \(Y\in K^\circ\), put \(\mu(K)=\mathbb E\langle X,Y\rangle^2\). Then
\[
\mu(K)\ge\frac1{10},
\]
with equality precisely for linear images of the cube or octahedron.

**Corollary 2.** Under the hypotheses of Theorem 1, let \(V_K(R)\) be the Holmes–Thompson volume of the forward Funk ball of radius \(R\) centered at zero and let \(H\) be a three-dimensional Hanner polytope. If \(K\) is a Hanner polytope up to a linear map, then \(V_K(R)=V_H(R)\) for every \(R>0\). Otherwise set \(\delta=\mu(K)-1/10>0\) and
\[
R_K=-\log\!\left(1-\sqrt{\min\{1/100,\delta/10\}}\right).
\]
For \(0<r<R\le R_K\) one has \(V_K(R)/V_K(r)>V_H(R)/V_H(r)\). In the same range \(0<R\le R_K\), one has \(V_K(R)>V_H(R)\).

**Theorem 3.** Start with centered ellipsoids and the polytopes of Theorem 1. Form a body \(K\) by any finite sequence of Cartesian products, polars and invertible linear maps. Put \(R_*\) equal to the smallest bound from Corollary 2 among the non-Hanner polytopal initial factors, with \(R_*=\infty\) when there are none. Then \(V_K(R)\ge V_H(R)\) for \(0<R\le R_*\) and \(V_K(R)/V_K(r)\ge V_H(R)/V_H(r)\) for \(0<r<R\le R_*\), where \(H\) is a Hanner polytope of the same dimension. Both comparisons are strict if at least one initial factor is a non-Hanner polytope or has ellipsoidal dimension at least two.

For Theorem 1 we normalize three vertex pairs to the coordinate vectors, split the remaining parameters according to the visible facets of the octahedron, and calculate the covariance of the polytope and its polar on each region. After clearing positive denominators the required inequalities reduce to two polynomials with nonnegative Bernstein coefficients. The coefficient of \((1-e^{-R})^2\) in the normalized volume ratio then gives Corollary 2, with a bound on the higher terms giving the stated radius. For Theorem 3, the ratio factors over Cartesian products, and for ellipsoids it is a weighted average of an increasing function.

## Proof of Theorem 1

Write \(C_K=\mathbb E[XX^{\mathsf T}]\). Central symmetry makes this the covariance matrix. Independence gives \(\mu(K)=\operatorname{tr}(C_K C_{K^\circ})\). The pairing is preserved under \(K\mapsto A K\) and \(K^\circ\mapsto A^{-\mathsf T}K^\circ\), and \(\mu(K^\circ)=\mu(K)\). The cube and octahedron have covariance \(I/3\) and \(I/10\), respectively. A centrally symmetric full-dimensional polytope with six vertices is a linear octahedron. Polarity reduces the case of at most eight facets to the case of at most eight vertices.

Choose three representatives from the four antipodal pairs that maximize the absolute determinant, then send them to \(e_1,e_2,e_3\) by a linear map. Replacing a column of this maximal determinant by the fourth vector bounds each coordinate of that vector in absolute value by 1. Signed permutations give
\[
K=\operatorname{conv}(\pm e_1,\pm e_2,\pm e_3,\pm v),
\qquad v=(a,b,c),\qquad 1\ge a\ge b\ge c\ge0,\quad a+b+c>1.
\]
Let \(Q=K^\circ=[-1,1]^3\cap\{y:|\langle v,y\rangle|\le1\}\). The facets of the octahedron have normals in \(\{\pm1\}^3\). The values \(a-b+c\) and \(-a+b+c\) are at most 1 and at least \(-1\). Hence the strictly visible facets from \(v\) have normals \((1,1,1)\) and, when \(a+b-c>1\), \((1,1,-1)\). The octahedron together with the tetrahedra from \(v\) over those facets and their negatives decomposes \(K\) up to measure zero. Indeed, the hull with a single added point splits over its visible facets. A convex combination using both \(v\) and \(-v\) can cancel their common weight against the origin, which belongs to the octahedron. A point common to the two one-apex hulls has a representation in each. Combining those representations to cancel the apex coefficients puts the point in the octahedron, so the two added regions have disjoint interiors.

For a tetrahedron with vertices \(w_0,\dots,w_3\), the uniform second-moment matrix is
\[
\frac{\sum_i w_iw_i^{\mathsf T}+(\sum_i w_i)(\sum_i w_i)^{\mathsf T}}{20}.
\tag{1}
\]
This follows by integrating the products of the four barycentric coordinates. Their diagonal expectations are \(1/10\), and their distinct-coordinate expectations are \(1/20\).

### One visible facet

Suppose \(a+b-c\le1\). Let \(h=a+b+c-1\), \(z_i=h/(2v_i)\), \(p=z_1z_2z_3\), \(A_i=\prod_{j\ne i}z_j\), \(D=A_1+A_2+A_3-2p\), and \(E=2p\). Since \(0<h\le 2c\), all \(v_i\) are positive and here \(0<z_i\le1\), \(D>0\), \(v_i=A_i/D\) and \(h=E/D\). The two tetrahedra added to the octahedron each have volume \(h/6\). The two removed from the cube each have volume \(4p/3\). The one at the positive corner has vertices \(\mathbf 1\) and \(\mathbf 1-2z_i e_i\) for \(i=1,2,3\). Let \(T\) denote 20 times its uniform moment matrix in (1).

Writing \(C_K=N_K/d_K\), \(C_Q=N_Q/d_Q\), the volume-weighted mixture formulas give
\[
\begin{aligned}
N_K&=8D^3 I+E\big(D^2 I+AA^{\mathsf T}+(D\mathbf 1+A)(D\mathbf 1+A)^{\mathsf T}\big),
& d_K&=20D^2(4D+E),\\
N_Q&=20I-pT, &d_Q&=20(3-p).
\end{aligned}
\]
Thus \(M=10\operatorname{tr}(N_KN_Q)-d_Kd_Q\) has the sign of \(\mu(K)-1/10\). It has a factor \(p\). The polynomial \(M/p\) has nonnegative Bernstein coefficients of multidegree \((5,5,5)\) on \([0,1]^3\). At the index \((5,5,5)\) its coefficient is zero, and at each permutation of \((4,5,5)\) the coefficient is 64. Consequently \(M>0\) whenever at least one \(z_i<1\). The remaining point \(z=(1,1,1)\) gives \(v=(1,1,1)\). The sign vectors obtained by an invertible linear map of \(\{\pm e_1,\pm e_2,\pm e_3,\pm(1,1,1)\}\) form the vertices of a cube. For example, take the three columns of the map to be \((1,1,-1),(1,-1,1),(-1,1,1)\).

### Two visible facets

Suppose \(a+b-c>1\). Write \(d=a+b-1\) and put \(u=1-a\), \(w=(1-b)/a\), \(t=c/d\). Then \(0\le u,w,t<1\) and
\[
a=1-u,\qquad b=1-(1-u)w,\qquad d=(1-u)(1-w),\qquad c=dt.
\]
The two positive tetrahedra added to \(K\) have volumes \((d\pm c)/6\), and the negative tetrahedra have the same second moments. With \(s_\pm=(1+a,1+b,\pm1+c)\), equation (1) gives
\[
N_K=8I+\sum_{\epsilon=\pm1}(d+\epsilon c)(I+vv^{\mathsf T}+s_\epsilon s_\epsilon^{\mathsf T}),
\qquad d_K=20(4+2d).
\]

At height \(z\in[-1,1]\), the piece removed from the cube by the positive plane is a triangle of area \(h(z)^2/(2ab)\), where \(h(z)=d+cz\). Its points have the form \((1-h(z)x/a,1-h(z)y/b,z)\) for \(x,y\ge0\), \(x+y\le1\). The bounds \(0<h(z)\le2b\le2a\) follow from \(c<d\), \(a\le1\) and \(c\le b\). Write \(I_k=\int_{-1}^1h(z)^k\,dz\), \(J_k=\int_{-1}^1 zh(z)^k\,dz\), \(L_2=\int_{-1}^1 z^2 h(z)^2\,dz\), \(S=a^2b^2\) and \(B=8abS/3\). The uniform \((x,y)\) expectations on the reference triangle are \(\mathbb E[x]=\mathbb E[y]=1/3\), \(\mathbb E[x^2]=\mathbb E[y^2]=1/6\) and \(\mathbb E[xy]=1/12\). Subtracting the moments of the two removed pieces and multiplying their unnormalized moments by \(abS\) gives \(C_Q=N_Q/d_Q\), with \(d_Q=(8ab-I_2)S\) and
\[
\begin{array}{c|l}
ij &(N_Q)_{ij}\\ \hline
11&B-SI_2+2ab^2 I_3/3-b^2 I_4/6\\
22&B-SI_2+2a^2b I_3/3-a^2 I_4/6\\
33&B-SL_2\\
12&-SI_2+ab(a+b)I_3/3-ab I_4/12\\
13&-SJ_2+ab^2 J_3/3\\
23&-SJ_2+a^2b J_3/3.
\end{array}
\]
All denominators are positive by the volume formulas. On \([0,1]^3\) the polynomial \(10\operatorname{tr}(N_KN_Q)-d_Kd_Q\) has nonnegative Bernstein coefficients of multidegree \((9,7,4)\). Its Bernstein coefficient at index \((0,0,0)\) is 20. The corresponding basis function \((1-u)^9(1-w)^7(1-t)^4\) is strictly positive in this chamber. This completes the proof.

## Proof of Corollary 2

Put \(\lambda=1-e^{-R}\), \(s=\lambda^2\), and \(m(K)=|K||K^\circ|\). The ball is \(\lambda K\), and the Holmes–Thompson density at \(x\) is \(|(K-x)^\circ|/\omega_3\), where \(\omega_3\) is the Euclidean unit ball volume. The polarity formula \(y\mapsto y/(1-\langle x,y\rangle)\) on \(K^\circ\) has Jacobian \((1-\langle x,y\rangle)^{-4}\). Change variables \(x=\lambda z\), expand this kernel for \(|\lambda|<1\), and cancel odd terms by symmetry. Then
\[
V_K(R)=\frac{\lambda^3 m(K)}{\omega_3}\,F_K(s),
\qquad F_K(s)=\sum_{j\ge0}\binom{3+2j}{3}\mathbb E[\langle X,Y\rangle^{2j}]\,s^j.
\]
The pairing has absolute value at most one, so the power series and its termwise derivative converge uniformly on compact subintervals of the stated range. The change of polar center and the same volume expansion appear in [Faifman–Vernicos–Walsh, Lemma 2.1, pp. 3778–3779, and §4, pp. 3781–3782](https://doi.org/10.2140/gt.2025.29.3773).

Because \(|\langle X,Y\rangle|\le1\), the normalized moments are at most 1. Set \(b_j=\binom{3+2j}{3}\). For \(0\le s\le1/100\),
\[
F_K(s)\le1+\frac{10s}{1-(7/2)s}\le1+11s,\qquad
F_H'(s)\le1+\frac{70s}{1-(18/5)s}\le1+73s.
\]
In the first bound the successive coefficient ratios for \(j\ge1\) are at most \(b_2/b_1=7/2\). In the second the ratios of the differentiated coefficients for \(j\ge2\) are at most \(3b_3/(2b_2)=18/5\). Both ratio bounds follow from the binomial formula, and \(F_H'(0)=1\) by Theorem 1. Since \(F_H\ge1\) and \(F_K'\ge 10\mu(K)\), it follows that
\[
F_K'F_H-F_KF_H'\ge10(\mu(K)-1/10)-93s .
\]
This lower bound is positive for \(\delta>0\) and \(s\le\min(1/100,\delta/10)\). Since \(s\) increases with \(R\), this proves the strict ratio claim. The limit of \(V_K/V_H\) as \(R\) tends to zero is \(m(K)/m(H)\ge1\) by the three-dimensional Mahler theorem, giving the strict volume claim. Equality for the cube and its polar at all radii follows from the Hanner formula. [Iriyeh–Shibata, Theorem 1.1](https://doi.org/10.1215/00127094-2019-0072), [Faifman–Vernicos–Walsh, Lemma 3.4](https://doi.org/10.2140/gt.2025.29.3773)

## Proof of Theorem 3

For a \(d\)-dimensional body \(K\) with the origin in its interior, set \(A_K(R)=d!\omega_d V_K(R)\). If \(h_K\) denotes its support function, then
\[
A_K(R)=\lambda^d \int_{K}\int_{\mathbb R^d}
     \exp\big(-h_K(\xi)+\lambda\langle x,\xi\rangle\big)\,d\xi\,dx.
\]
Indeed, for each \(x\in K\) the function \(h_K(\xi)-\lambda\langle x,\xi\rangle\) is the gauge of \((K-\lambda x)^\circ\). Scaling its sublevel sets and integrating by layers gives \(d!\,|(K-\lambda x)^\circ|\) as the inner integral. The identity also appears in [Faifman–Vernicos–Walsh, Lemma 4.1 and the proof of Theorem 4.2, pp. 3781–3782](https://doi.org/10.2140/gt.2025.29.3773).

Since \(h_{K\times L}(\xi,\eta)=h_K(\xi)+h_L(\eta)\), Fubini gives \(A_{K\times L}=A_K A_L\), the identity of Faifman, Vernicos and Walsh. For any Hanner polytope \(H_d\) in dimension \(d\), the formula for \(A_{H_d}\) is \((2\log(2e^R-1))^d\), which also multiplies under addition of dimensions. Thus \(Q_K=V_K/V_{H_d}\) satisfies \(Q_{K\times L}=Q_K Q_L\). The symmetric kernel integral in the proof of Corollary 2, with exponent \(d+1\), shows \(Q_{K^\circ}=Q_K\) by interchanging \(x\) and \(y\). It also gives linear invariance by changing variables on both factors. [Faifman–Vernicos–Walsh, Proposition 3.2 and Lemmas 3.3–3.4](https://doi.org/10.2140/gt.2025.29.3773)

By linear invariance, a centered ellipsoid can be taken to be the Euclidean ball \(E\). Write \(U=\operatorname{arctanh}\lambda=\log(2e^R-1)/2\). The ellipsoid volume integral gives
\[
V_E(R)=d\omega_d\int_0^\lambda
          \frac{t^{d-1}}{(1-t^2)^{(d+1)/2}}\,dt
        =d\omega_d\int_0^U\sinh^{d-1}u\,du .
\]
The Hanner volume is a positive constant times \(U^d\), so \(Q_E\) is a positive constant times \(\int_0^1 v^{d-1}(\sinh(Uv)/(Uv))^{d-1}\,dv\). The series for \(\sinh z/z\) gives strict increase on \(z>0\). For \(d\ge2\) the integral is strictly increasing with \(U\), hence with \(R\). In dimension one a centered ellipsoid is an interval. The fixed-radius inequality for centered ellipsoids follows from Theorem 1.3 since each is linearly equivalent to an unconditional ball. [Faifman, Lemmas 7.1, 7.4 and 8.1](https://doi.org/10.4310/jdg/1717356157), [Faifman–Vernicos–Walsh, Theorem 1.3](https://doi.org/10.2140/gt.2025.29.3773)

The initial polytopes satisfy the two comparisons on the interval of Corollary 2, and the initial ellipsoids satisfy them at every radius. Products preserve both properties because the normalized volume ratios are positive. Polarity and linear maps preserve the ratios. A strict comparison from any initial factor remains strict. This proves Theorem 3.

## Verification

The two polynomial sign claims in the proof of Theorem 1 use exact rational arithmetic. For a polynomial \(P=\sum_j q_j x^j\) of coordinate degrees at most \(d\), its Bernstein coefficient at multi-index \(i\) of multidegree \(d\) is
\[
\sum_{j\le i}q_j\prod_{k=1}^3\frac{\binom{i_k}{j_k}}{\binom{d_k}{j_k}}.
\]
Here the inequalities between multi-indices are coordinatewise. Expanding each monomial in the tensor Bernstein basis gives the expression. Each basis function is a product of \(\binom{d_k}{i_k}x_k^{i_k}(1-x_k)^{d_k-i_k}\). It is nonnegative on the unit cube. In the first chamber \(M\) vanishes when any coordinate \(z_i\) is set to zero, which can be checked by substituting in the displayed matrices. Hence \(p\) divides \(M\). In the second chamber the needed integrals are obtained by binomial expansion of \((d+cz)^k\) using \(\int_{-1}^1 z^j\,dz=2/(j+1)\) for even \(j\) and zero for odd \(j\).

The input to the sign computation is \(M/p\) from the one-facet formulas at multidegree \((5,5,5)\), and \(10\operatorname{tr}(N_KN_Q)-d_Kd_Q\) from the two-facet formulas at multidegree \((9,7,4)\). The first array has 171 positive and 45 zero coefficients, the second has 179 positive and 221 zero coefficients. The strictness checks are a coefficient of 64 at each permutation of \((4,5,5)\) in the first array and a coefficient of 20 at \((0,0,0)\) in the second. The array entries are serialized in order as `i,j,k,coefficient` lines using exact fractions. The two SHA-256 digests are recorded in the accompanying `data/eight-vertex-certificate.txt`. A separate Möbius-transform check verifies the signs and the strictness coefficients. The main verifier also checks the moment excess against an exact hull calculation at 353 rational inputs.

The independent verifier reconstructs each polynomial from rational values by tensor interpolation, then solves a separate system for its Bernstein coefficients. It enumerates facet planes through vertex triples, obtains the polar vertices as normalized facet normals, and integrates primal and polar cones. It reproduces both array digests. The replay uses Python 3.14.4 and its standard library. On an Intel(R) Core(TM) i5-10400 CPU @ 2.90GHz host the grid generation took about 13 seconds, the two sign checks took about 1.2 seconds, and the independent reconstruction took about 16 seconds. The geometric and analytic arguments received independent AI review. Human specialist review is pending. No part is formalized in Lean. Numerical exploration is outside the proof.

From the extracted replay archive, run:

    sha256sum -c SHA256SUMS
    mkdir -p .scratch
    nice -n 10 python3 -B code/cap_grid.py .scratch/cap-grid.csv
    nice -n 10 python3 -B code/certify_eight.py .scratch/cap-grid.csv
    nice -n 10 python3 -B code/check_bernstein.py
    nice -n 10 python3 -B redteam-1/verify.py
