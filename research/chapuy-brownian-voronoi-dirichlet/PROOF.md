# A computer-assisted proof of the Dirichlet(1,1,1) law for three-site Voronoi masses on the Brownian map

Tomás Correia · Independent researcher · 9 December 2026 · Version 1.0

## Abstract

Conditional on the unit-area Brownian map, sample three independent points from its volume measure. Strict nearest-site cells cover the map up to a set of zero volume. We prove that the three cell volumes are jointly uniform on the simplex of nonnegative triples with sum one. The proof evaluates the volume transform by integrating the four marked planar schemes through exact polynomial identities.

## 1. Introduction

Guillaume Chapuy conjectured that the Voronoi cell masses of independent uniform sites on a Brownian surface follow the law of uniform spacings for every genus and number of sites. His Theorem 3 gives the expectation of the product of the three cell masses for each fixed genus. Emmanuel Guitter’s two-fugacity analysis gives the planar two-site uniform law, with a heuristic fixed-size transfer in §4.3. Zhenyao Sun’s critical generating-function theorem supplies the marked-scheme integrals. His volume-transform formula identifies the planar transform for three or more independent sites and evaluates it on the diagonal. [Chapuy, Theorem 3 and Conjecture 4](https://arxiv.org/abs/1603.07714v2), [Guitter, Eq. (19), §4.3 and Appendix C](https://arxiv.org/abs/1703.02781v1), [Sun, critical limit Theorem 1.1](https://arxiv.org/abs/2610.25322v1), [Sun, volume transform Theorem 1.1 and Eqs. (1.7)–(1.8)](https://arxiv.org/abs/2610.34255v1)

**Theorem 1.** Let \((M,d,\mu)\) be the unit-area Brownian map. Conditional on it, let \(X_0,X_1,X_2\) be independent with law \(\mu\). For \(i=0,1,2\), set

\[
Y_i=\mu\{x:d(x,X_i)<d(x,X_j)\text{ for every }j\ne i\}.
\]

The annealed law of \((Y_0,Y_1,Y_2)\) is the uniform probability law on \(\{y\in[0,1]^3:y_0+y_1+y_2=1\}\). Equivalently, it is \(\operatorname{Dirichlet}(1,1,1)\). In particular, \(\mathbb E[Y_0^2]=1/6\) and \(\mathbb E[Y_0Y_1]=1/12\).

We use Sun’s transform representation for three sites. The three face insertions become derivatives of explicit shifted kernels. Two integrations of the sum of the four plane schemes then reduce to boundary values by exact rational polynomial arithmetic. The boundary expression is a second divided difference. Its derivatives determine the cell volume law.

## 2. Kernel formulas and the three face insertions

Let \(\eta_i>0\), \(c_i=\sqrt{\eta_i}/2\), and \(s_i\) be formal shifts. Write

\[
 A_i(x)=\sqrt{c_i}\coth(\sqrt{c_i}(x+s_i)),\qquad
 D_i=(c_i-A_i^2)\partial_{A_i},\qquad u_i(x)=6A_i(x)^2-4c_i.
\]

At zero shifts, Sun’s edge kernel is the Friedrichs Green function of \(-\partial_x^2+u_i+u_j\) on \((0,\infty)\). It has a derivative jump of \(-1\) in the first variable at the second, a regular branch at zero and a decaying branch at infinity. For a face mark it has an insertion of \(p_i=-u_i'\) between the two kernels of the marked edge. A bridge bordered twice by \(i\) gives \(2p_i\), and two marks on one edge give the sum over their two orders. [Sun, Eqs. (1.4)–(1.6)](https://arxiv.org/abs/2610.34255v1)

First take the \(c_i\) pairwise distinct. For the edge \(ij\) set \(c=c_i,d=c_j,A=A_i,B=A_j\), and \(k=\sqrt{2(c+d)}\). Put \(b=(2c+4d)/(3k)\) and \(h=(4c+2d)/(3k)\). The two modes are \(J_+=e^{-kx}P_k(A,B)\) and \(J_-=e^{kx}P_{-k}(A,B)\), where

\[
 P_k(A,B)=AB(A+B)+bA^2+kAB+hB^2
       +\tfrac{2c+d}{3}A+\tfrac{c+2d}{3}B+\tfrac{2(c-d)^2}{9k}.
\]

The two-colour Riccati solution of Guitter is the starting point for these modes. Their polynomial identity is

\[
 ((D_i+D_j)^2-2k(D_i+D_j)-6(A^2+B^2-c-d))P_k=0.
\]

Expansion proves it using \(k^2=2(c+d)\). The Wronskian in the convention \(J_-'J_+-J_-J_+'\) is constant. Evaluation at infinity gives

\[
 W=2kP_k(\sqrt c,\sqrt d)P_{-k}(\sqrt c,\sqrt d)
   =\frac{8(c-d)^2(c+2d)(2c+d)}{81k}.
\]

Both identities have the exact replay stated in the Verification section. [Guitter, Eq. (17) and Appendix A](https://arxiv.org/abs/1703.02781v1)

For \(x\le y\), use the shifted expression

\[
 \mathcal K_{ij}(x,y)=\frac{(J_-(x)-e^{-2L}J_+(x))J_+(y)}{W},
 \qquad L=hs_i+bs_j.
\]

Use symmetry for \(x>y\). We need only the coefficients of \(1,s_i,s_j,s_i s_j\). To identify the coefficients, split \(P_k=P_3+Q+P_1+P_0\) by degree in \(A,B\). The relation \(b+h=k\) gives \(Q/P_3=h/A+b/B\). The left bracket multiplied by \(e^L\) is

\[
 2\big[(P_3+P_1)\sinh(kx+L)-(Q+P_0)\cosh(kx+L)
       \big].
\]

The expression \(\tanh(kx+L)-Q/P_3\) and its first two shift derivatives, at zero shifts, are \(O(x^3),O(x^2),O(x)\). Indeed, \(1/A_i=(x+s_i)+O((x+s_i)^3)\) and \(\tanh z=z+O(z^3)\). Since \(P_3=O(x^{-3})\), \(P_1=O(x^{-1})\), and each shift derivative costs at most one power of \(x\), the coefficients of total shift degree \(m\le2\) in the left bracket are \(O(x^{-m})\). The shifted expression solves the homogeneous equation to either side of \(x=y\) and has derivative jump \(-1\) for all shifts. Its right branch and the needed derivatives decay in \(y\).

At zero shifts the indicial roots at zero are \(-3,4\). Differentiating the Green equation once gives right side \(p_iK_{ij}\) or \(p_jK_{ij}\). The mixed derivative gives \(p_iK^{(0,1)}+p_jK^{(1,0)}\) on the right, where \(K^{(1,0)},K^{(0,1)}\) are the two single-shift coefficients of the kernel. Applying the unshifted Green operator gives the stated insertions, including both orders. These solutions have the required boundary behavior. In fact,

\[
 K_{ij}(x,z)=O(\min(x,z)^4\max(x,z)^{-3}),\qquad p_i(z)=O(z^{-3})
\]

near zero. For fixed other endpoint, splitting the convolution at \(z=x\) gives \(O(x^3)\) for one insertion and \(O(x^2)\) for two. For both variables bounded below by a positive constant, the modes give a kernel bound by a constant times \(e^{-k|x-z|}\). For one variable near zero, the regular mode gives the bound already stated. Splitting a convolution into these two regions and using exponential decay of \(p_i\) shows decay at infinity for fixed other endpoint, first for one insertion and then for two. The difference from the shifted coefficients is a homogeneous solution decaying at infinity and \(o(x^{-3})\) at zero. It vanishes because the decaying homogeneous solution is proportional to \(J_+\), which has a nonzero \(x^{-3}\) coefficient. This also identifies the constant coefficient as the unmarked kernel.

For a bridge \(ii\), put \(G_i=A_i(A_i^2-c_i)\) and

\[
 F_i=\frac{-15 A_i^2+10c_i+2c_i^2/(A_i^2-c_i)+15(x+s_i)G_i}{8c_i^3}.
\]

Direct differentiation gives \(G_i''=2u_iG_i\) and \(F_i'G_i-F_iG_i'=1\). Since \(F_i/G_i\) tends to zero as \(x+s_i\) tends to zero, this is the regular solution translated by the shift. Use \(\mathcal K_{ii}(x,y)=F_i(x)G_i(y)\) for \(x\le y\). The derivative with respect to the common shift has right side \(2p_iK_{ii}\), zero jump and no singular branch at zero, so it equals the bridge insertion.

## 3. Evaluation of the scheme integral

Let \(I(\eta)\) be Sun’s integral for the label set \(\{0,1,2\}\). The cubic schemes have two vertices and three edges. With three edges joining the vertices, the plane cyclic orders are opposite. Permutations of the faces are induced by plane automorphisms, and fixing each face fixes each edge and each vertex. This gives one face-labelled theta with trivial automorphism group. The other possibility has one bridge and two loops. Its exterior face is free to be any of the three labelled faces. Each of the two remaining faces fixes its loop and vertex, so these three schemes also have trivial automorphism group. The paper shows both schemes in Figure 1.

Thus

\[
 I(\eta)=\int_0^\infty\int_0^\infty [s_0s_1s_2]\left(
       \prod_{i<j}\mathcal K_{ij}(x,y)
       +\sum_i\mathcal K_{ij}(x,x)\mathcal K_{ii}(x,y)\mathcal K_{ik}(y,y)
       \right)dx\,dy .
\]

In the sum, \(j,k\) are the two labels other than \(i\). This equality follows by expanding the mixed coefficient and using the insertions of §2. Use a common cutoff \(\epsilon\le x,y\le T\), so all differentiations are of smooth functions on a compact domain. On \(x<y\) the theta contribution has multiplicity two, and each dumbbell gives the two choices of which loop is at the lower variable. Each term separates as \(f(x)g(y)\). In the term from \(J_-(x)-e^{-2L}J_+(x)\) with factor \(-e^{-2L}J_+(x)\), call the edge reflected, and let \(E\) be the set of reflected shared edges. A term with a given \(E\) has an overall shift factor \(R_E=\exp(-2\sum_{e\in E}L_e)\), with the signs of those summands included in \(f\). The sum of the exponential rates in \(f,g\) is \(\lambda_E=-2\sum_{e\in E}k_e\).

### 3.1. Elementary primitives

At each integration use polynomials in the three \(A_i\) and in \(x\), with the possible extra basis terms \(B_i=(A_i^2-c_i)^{-1}\), \(C_i=A_iB_i\) from the regular bridge. An explicit shift \(s_i\) occurs only in the bridge and at degree at most one. After factoring out \(e^{\rho x}\), write \(\partial_x+\rho\) for differentiation. A term of degree \(m\ge2\) in \(A_i\) is removed by subtracting the derivative of \(A_i^{m-1}\) times its coefficient divided by \(1-m\). Repeat in descending degree for each \(i\). Subtraction preserves the absence of poles in any previously processed variable. The simple poles cancel in the inner and outer factors and in the scheme sum at the moving endpoint. The latter cancellation has a local description. At a pole \(z=0\) of one face profile, the shared edges meeting it have mode orders \(-2,3\), its bridge has orders \(-3,4\), and the other edges have orders \(0,1\). For residue-free Laurent series \(f,g\), the residue of \((\int f)g\) equals \(\sum_{n\ne-1}f_n g_{-n-2}/(n+1)\) and is alternating in \(f,g\). Decompose each edge’s two modes into symmetric and skew tensors. In the twice-counted theta, the three-skew contribution has total leading order \(3\), which is too high for the residue. An opposite edge’s single-skew term pairs with the skew bridge of the dumbbell whose two loops are the other two shared edges. A coefficient check on the three symmetric-tensor basis elements on each loop gives the cancellation. The exact endpoint certificate below independently checks the absence of simple poles by carrying out the degree reductions.

For the remaining fixed poles use \(B_i'=2C_i\), \(C_i'=1+2c_iB_i\). A term \(bB_i+dC_i\) has a primitive with coefficients

\[
 \beta=(\rho b-2c_i d)/(\rho^2-4c_i),\qquad
 \gamma=(\rho d-2b)/(\rho^2-4c_i)
\]

on \(B_i,C_i\), after subtracting the constant \(\gamma\) from the remaining integrand. The fixed poles occur with no power of \(x\). They can only occur in an inner dumbbell with rate \(0\) or \(-2k_{ij}\), so the denominator is nonzero. The remaining monomials \(x^m\) have the ordinary polynomial primitive for rate zero. At nonzero rate the primitive with the exponential factored out is \(\sum_{j=0}^m(-1)^{m-j}m! x^j/(j!\rho^{m-j+1})\). The theta inner rates never vanish because the three positive \(k_{ij}\) satisfy the strict triangle inequalities. For example \(k_{01}+k_{02}>k_{12}\) since \(k_{01}^2+k_{02}^2=k_{12}^2+4c_0\).

For each separated term take primitives \(P'=f\), \(Q'=g\) with the same rates as their differentiated functions. For each \(E\), take a primitive \(U_E'=\sum P g\) with rate \(\lambda_E\). The sum includes the plane-scheme multiplicities and all rational mode factors. The exact ordered integral for this group, before marking, is

\[
 R_E\left(U_E(T)-U_E(\epsilon)
       -\sum P(\epsilon)Q(T)+\sum P(\epsilon)Q(\epsilon)\right).
\]

For nonempty \(E\), \(U_E(T)\) and its shift coefficients decay because the moving integrand has polynomial dependence on the bounded \(A_i(T)\), with no fixed poles. For empty \(E\), a mixed shift derivative of \(U_E(T)\) differentiates at least two of these bounded functions, since only one explicit shift factor can occur. These derivatives again decay exponentially, even in the presence of powers of \(T\). Each \(Q(T)\) with negative rate decays, as do the needed shift coefficients. The only other \(Q(T)\) comes from an unreflected outer loop and a decaying bridge. Its integrand tends to zero exponentially. The resulting limit of \(Q(T)\) is independent of the shifts: it is a polynomial in \(T,A_i(T),A_k(T)\), and changing either shift changes that polynomial by an exponentially small quantity. The remaining factor \(R_E P(\epsilon)\) in this case has no dependence on the outer loop’s inner face \(k\), so its contribution to the mixed coefficient is zero.

We therefore extract \([s_0s_1s_2]\) from \(\sum_E R_E(\sum P(\epsilon)Q(\epsilon)-U_E(\epsilon))\). All expressions are meromorphic in \(\epsilon\) at zero. The full marked integral has a finite limit by Sun’s theorem and monotone convergence applied to the positive factors in the original insertion formula. Hence its limit is the sum of the constant Laurent coefficients, regardless of possible poles of individual summands.

### 3.2. Exact coefficient identity

The certificate works over \(\mathbb Q[p,q,r]\), where \((p,q,r)=(k_{01},k_{02},k_{12})\). Its inputs are

\[
 (c_0,c_1,c_2)=\tfrac14(p^2+q^2-r^2,\ p^2+r^2-q^2,\ q^2+r^2-p^2),
\]

the two shared-edge modes and bridge modes in §2, and the four schemes above. It scales both modes on a shared edge by \(k_{ij}\) and divides their product by \(k_{ij}^2W_{ij}\). This makes the mode coefficients polynomials. To mark face \(i\), apply \(D_i\), differentiation of the bridge’s explicit shift, and multiplication by \(-2\sum_{e\in E}\partial_{s_i}L_e\), then set the shifts to zero after all three marks. To extract the boundary constant, put

\[
 xA_i(x)=\sum_{n\ge0}a_n(c_i x^2)^n,\qquad a_0=1,\qquad
 (2n+1)a_n=\mathbf1_{n=1}-\sum_{j=1}^{n-1}a_j a_{n-j}.
\]

This recurrence is \(A_i'=c_i-A_i^2\). If a monomial has pole order \(m\) after extracting its explicit power of \(x\), only Taylor coefficients through order \(m\) are used. The analogous series for \(B_i,C_i\) are obtained by reciprocal and multiplication. The checker verifies each primitive by differentiation and subtracts the target from the sum of the eight boundary expressions after clearing denominators. The resulting polynomial is zero, giving the identity

\[
 I(\eta)=\frac1{27}\sum_{i=0}^2
             \frac{\eta_i^{3/2}}{\prod_{j\ne i}(\eta_i-\eta_j)}
         =\frac1{27}[\eta_0,\eta_1,\eta_2]z^{3/2}.
\]

The denominator factors used in the computation are nonzero for positive pairwise distinct \(c_i\). Apart from the rates and bridge determinants discussed above, they are powers of the positive \(k_{ij},c_i,c_i+c_j,c_i+2c_j,2c_i+c_j\) and the nonzero \(c_i-c_j\). Sun’s analyticity extends the identity across repeated parameters. [Sun, Theorem 1.1](https://arxiv.org/abs/2610.34255v1)

## 4. Identification of the volume law

Sun’s transform formula and diagonal value give

\[
 \mathbb E[(\eta_0Y_0+\eta_1Y_1+\eta_2Y_2)^{-1/2}]=72I(\eta).
\]

Here the same constant follows by putting \(\eta_0=\eta_1=\eta_2=1\), since the three masses sum to one almost surely and \(I(1,1,1)=1/72\). For the uniform probability law on the simplex the same transform is \(\tfrac83[\eta_0,\eta_1,\eta_2]z^{3/2}\). Indeed, the second divided difference of a twice differentiable function is the integral of its second derivative over the unit coordinate triangle under the affine interpolation of its three inputs. This identity follows by integrating the derivative twice, and the uniform density on that triangle is two. Apply it to \(z^{3/2}\), whose second derivative is \(3z^{-1/2}/4\).

The transforms agree for positive parameters. Differentiating at \((1,1,1)\) in any multi-index of total order \(m\) gives the corresponding mixed moment multiplied by \((-1)^m(1/2)_m\), which is nonzero. Differentiation under the expectation is justified by boundedness of the simplex and the uniform positive lower bound for the affine interpolation in a neighborhood of \((1,1,1)\). Polynomials are dense in the continuous functions on the compact simplex, so the mixed moments determine the measure. This proves Theorem 1. [Sun, Lemma 2.2 and Eqs. (1.3), (1.7)–(1.8)](https://arxiv.org/abs/2610.34255v1)

## Appendix: Verification

The scheme representation is due to Sun. The two-colour Riccati starting point is due to Guitter. The contribution here is the evaluation of Sun’s planar three-site marked integral for every positive parameter triple and the resulting joint law. OpenAI Codex derived the reductions, wrote and ran the exact-arithmetic programs, and prepared the exposition. A separate Codex session independently reviewed the analytic proof, replayed the rational polynomial arithmetic and ran supplementary independent checks. A further Codex session prepared the preprint and website summary. The author takes responsibility for the content as published. Human expert review and Lean formalization remain outstanding.

The exact replays use Python 3.14.4 and its standard library. The symbolic run took about ten minutes on one Intel Core i5-10400 core. Run from the directory containing the supplementary code.

```sh
nice -n 10 /usr/bin/python3 -I code/check_kernel.py
nice -n 10 /usr/bin/python3 -I code/check_stage2_residues.py
nice -n 10 /usr/bin/python3 -I code/check_stage2_endpoints.py 4 5 6
nice -n 10 /usr/bin/python3 -I code/check_stage2_endpoints.py
```

The residue replay computes 56 local trilinear residue identities and 27 local cancellations between the theta and the dumbbells, with arbitrary regular profile data. The endpoint replay uses the pole-reduction algorithm described in §3 and separately verifies all its primitives by differentiation. It outputs the zero numerator over \(\mathbb Q[p,q,r]\) after comparison with the divided difference. At \((p,q,r)=(4,5,6)\) it also gives \(I=7/6912\). The full symbolic replay is the certificate used in the proof. Large homogeneous products use exact integer Kronecker substitution. The coefficient base exceeds twice the bound obtained from the largest input coefficients and the maximum number of summands, so balanced digit decoding recovers every coefficient. [Kernel checker](code/check_kernel.py), [residue checker](code/check_stage2_residues.py), [endpoint checker](code/check_stage2_endpoints.py), [replay archive and instructions](REPLAY.md)

## References

- Guillaume Chapuy, *On tessellations of random maps and the \(t_g\)-recurrence*, Probability Theory and Related Fields **174** (2019), 477–500. [doi:10.1007/s00440-018-0865-6](https://doi.org/10.1007/s00440-018-0865-6)
- Emmanuel Guitter, *On a conjecture by Chapuy about Voronoï cells in large maps*, Journal of Statistical Mechanics: Theory and Experiment (2017), 103401. [doi:10.1088/1742-5468/aa8c25](https://doi.org/10.1088/1742-5468/aa8c25)
- Zhenyao Sun, *Critical limits of generating functions for face-constrained labelled planar maps* (18 October 2026), Theorem 1.1. [arXiv:2610.25322v1](https://arxiv.org/abs/2610.25322v1)
- Zhenyao Sun, *A marked scheme representation for Voronoi volumes in the Brownian map* (25 October 2026), Theorem 1.1. [arXiv:2610.34255v1](https://arxiv.org/abs/2610.34255v1)
