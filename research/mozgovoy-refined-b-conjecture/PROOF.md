# Refined Jack positivity for the profile \((n-1,1)\)

Mozgovoy's refined \(b\)-conjecture concerns connected coefficients for the equivariant Hilbert scheme of points of the affine plane. It asks for positivity in the two independent parameters \(b=t_1+t_2\) and \(e=-t_1t_2\). Upon setting \(e=b+1\) one obtains the connected Jack coefficients of Goulden and Jackson. Chapuy and Dołęga proved positivity for the classical sum over one profile of given length, leaving the other two profiles fixed. Here we retain a distinguished part of size one in that sum. For length two this specifies the entire profile. [Goulden–Jackson, Conjecture 6.2](https://uwaterloo.ca/math/sites/default/files/uploads/documents/gjtams1996.pdf), [Mozgovoy, Conjecture 2 and Theorem 3.10](https://arxiv.org/abs/2612.06115v1), [Chapuy–Dołęga, Theorem 5.10](https://arxiv.org/abs/2004.07824v4)

**Theorem 1.** Let \(n\ge1\), let \(\lambda,\mu\vdash n\), and let \(1\le L\le n\). If \(m_1(\rho)\) is the multiplicity of 1 in \(\rho\), then
\[
\frac1n\sum_{\substack{\rho\vdash n\\\ell(\rho)=L}}m_1(\rho)h_{\lambda\mu\rho}(b,e)\in\mathbb N[b,e].
\]
In particular, for \(n\ge3\), \(h_{\lambda\mu,(n-1,1)}/n\) belongs to \(\mathbb N[b,e]\) for arbitrary \(\lambda,\mu\vdash n\). For \(n\ge2\), every binary cup-product coefficient \(c^\nu_{\lambda\mu}\) belongs to \(\mathbb N[b,e]\) when any of its three profiles is \((n-1,1)\).

The proof uses the Chapuy–Dołęga catalytic operators before the root-face degree is summed out. A symmetry of the resulting array interchanges its root-face and root-vertex indices. This symmetry expresses a singleton derivative of the connected Jack series in terms of the positive recursion. The inverse Nazarov–Sklyanin transfer operator identifies the derivative by Kerov's one-box removal weights. Weighted homogeneity then gives the independent two-parameter formula.

## 1. The two root degrees

Write \(\alpha=1+b\). Denote the integral Jack symmetric functions by \(J_\eta\), their squared norms under the \(\alpha\)-Hall inner product by \(j_\eta\), and the operators \(i\partial_{p_i}\) by \(D_i(p)\). Use \(\mathbb N\) for the nonnegative integers. Let
\[
T(x;p,q,r)=\sum_\eta x^{|\eta|}\frac{J_\eta(p)J_\eta(q)J_\eta(r)}{j_\eta},
\qquad K=T\big|_{r_i=u\ (i\ge1)}.
\]
An auxiliary column \(f=\sum_{i\ge0}y_i f_i\) has one entry for each root-face index. Define \(S y_i=y_{i+1}\), \(S^\dagger y_i=y_{i-1}\) if \(i\ge1\) and \(S^\dagger y_0=0\), and define \(\Lambda=\Lambda(p)\) by
\[
\Lambda(y_i f)=ib\,y_i f+\sum_{s=1}^{i} y_{i-s}p_s f
                    +\alpha\sum_{s\ge1}y_{i+s}D_s(p)f.
\]
Write \(A_p=u+\Lambda(p)\), \(C_p=S A_p\), \(\Theta_p(y_i f)=p_i f\) for \(i\ge1\), and \(\Theta_p(y_0 f)=0\). Put \(a_{ij}(p)=x^j[y_i]C_p^j(y_0 K)\), with \(q\) and \(u\) suppressed in the notation. Thus \(a_{ij}(q)\) refers to the same construction with \(p,q\) exchanged. Chapuy and Dołęga's equation (53) for \(k=1\) gives
\[
\sum_{i\ge1}p_i a_{ij}(p)=\alpha D_j(q)K\qquad(j\ge1).\tag{1}
\]
Their \(Y_+\) in this equation can be written as \(S\), since it shifts every index starting at zero. [Chapuy–Dołęga, §3.5 and equation (53)](https://arxiv.org/html/2004.07824v4)

**Lemma 2.** For all \(i,j\ge0\), \(a_{ij}(p)=a_{ji}(q)\).

Write \(A_p[i,k]\) for the operator in row \(i\), column \(k\) of \(A_p\). By construction
\[
a_{i+1,j+1}(p)=x\sum_{k\ge0}A_p[i,k]a_{k,j}(p),
\qquad A_p[i+1,k+1]=A_p[i,k]+b\delta_{ik}.\tag{2}
\]
The same identities hold for the other alphabet. The zeroth row and column consist of \(K\) at the origin and zero elsewhere. At \((1,1)\) both sides are \(xuK\). For \(j\ge2\) the entry \(a_{1j}(p)\) is \(x\sum_{k\ge1}p_k a_{k,j-1}(p)=x\alpha D_{j-1}(q)K=a_{j1}(q)\), by (1) and the first column of (2). Exchanging alphabets covers the first column with the same argument.

For \(i,j\ge2\) induct on the power \(n\) of \(x\). In what follows write \(a_{k l}=a_{k l}(p)\). At lower powers the induction hypothesis gives the transposed recurrence with \(q\) acting on the second index. Apply (2) to \(a_{ij}(p)\), discard the zero entry with \(k=0\) in column \(j-1\), and then use the transposed recurrence on \([x^{n-1}]a_{k,j-1}\). The result is
\[
[x^n]a_{ij}(p)=[x^{n-2}]\sum_{k,l\ge0}A_p[i-1,k+1]A_q[j-2,l]a_{kl}.
\]
For \(a_{ji}(q)\), the same steps in reverse alphabet order give
\[
[x^n]a_{ji}(q)=[x^{n-2}]\sum_{k,l\ge0}A_p[i-2,k]A_q[j-1,l+1]a_{kl}.
\]
At \(n<2\) the two interior entries are zero. For \(n\ge2\) the parts without the diagonal increments in (2) cancel, since the operators on distinct alphabets commute. The two increments are
\[
b[x^{n-2}]\sum_l A_q[j-2,l]a_{i-2,l},\qquad
b[x^{n-2}]\sum_k A_p[i-2,k]a_{k,j-2}.
\]
Both are \(b[x^{n-1}]a_{i-1,j-1}\) by the transposed and original recurrences at smaller size. This proves the symmetry. All sums are locally finite at each size, since \(y_i\) has ordinary size \(i\) and \(C_p\) raises ordinary size by one.

## 2. Marking one part of size one

Let \(\Theta'_p(y_i f)=p_{i+1}f\) for \(i\ge0\), and set \(E_p f=\alpha\sum_{i\ge0}y_i D_{i+1}(p)f\). Consider the column
\[
W=x\sum_{m\ge0} q_{m+1}x^m C_p^m(y_0 K).
\]
From \(A_p=S^\dagger C_p\) its image under \(A_p\) has entry \([y_i]A_p W=\sum_{j\ge1}q_j a_{i+1,j}(p)\). Lemma 2 and (1) in the other alphabet give \(A_p W=E_pK\). On each fixed ordinary degree in \(p,y\), \(A_p\) is \(u\) times the identity plus a finite matrix over \(\mathbb Q(\alpha)\), so it is invertible over \(\mathbb Q(\alpha,u)\). Hence
\[
\Theta'_p W=\Theta'_p(u+\Lambda(p))^{-1}E_pK.\tag{3}
\]

We compute this operator on a Jack function \(J_\eta\). Take Nazarov and Sklyanin's Lax matrix on indices \(0,1,\ldots\), with entry \(ib\) at \((i,i)\), entry \(p_{j-i}\) if \(j>i\), and entry \(\alpha D_{i-j}(p)\) if \(i>j\). On separating index zero and shifting the positive indices down by one, the four blocks are \(0,\Theta'_p,E_p,\Lambda(p)+b\). Write \(\mathcal T(v)\) for the \((0,0)\) block of its resolvent \((v-\mathcal L)^{-1}\). Solving the lower row and substituting in the first gives
\[
\Theta'_p(u+\Lambda(p))^{-1}E_p=\mathcal T(b-u)^{-1}-(b-u).
\]
This is an identity of rational operators on each fixed degree. Nazarov and Sklyanin's transfer formula, in the normalization \((\varepsilon_1,\varepsilon_2)=(\alpha,-1)\), gives eigenvalue
\[
T_\eta(v)=\frac{\prod_{s\in R(\eta)}(v-b-c(s))}
                 {\prod_{a\in A(\eta)}(v-c(a))},
\qquad c(i,j)=\alpha(j-1)-(i-1)
\]
on \(J_\eta\), where \(R(\eta)\), \(A(\eta)\) are the removable and addable boxes, respectively. [Nazarov–Sklyanin, Theorem 2](https://arxiv.org/pdf/1309.6464v2#page=8), [Mickler–Moll, equations (1.6)–(1.7), (2.3)–(2.4)](https://arxiv.org/abs/2211.01586v2)

For \(N=|\eta|\ge1\), let \(d_\eta(s)\) be the down probability for the Jack Young lattice from \(\eta\) to \(\eta-s\). Kerov's formula gives
\[
T_\eta(v)^{-1}=v-\sum_{s\in R(\eta)}\frac{\alpha N d_\eta(s)}{v-b-c(s)}.\tag{4}
\]
Indeed, in Olshanski's Proposition 4.2 take the parameter \(\theta=1/\alpha\) and multiply all interlacing coordinates by \(\alpha\). Addable coordinates become \(c(a)\), and the outer coordinate for a removable box \(s\) is \(b+c(s)\). Scaling a coordinate by \(\alpha\) scales the residues in (4.3) by \(\alpha^2\), turning \(\theta N d_\eta(s)\) into \(\alpha N d_\eta(s)\). The empty diagram gives \(T_\varnothing(v)=1/v\). [Kerov, Theorem (6.7)](https://arxiv.org/pdf/math/9712267v1), [Olshanski, equations (4.1), (4.3) and Proposition 4.2](https://arxiv.org/pdf/0902.3395v3#page=21)

For clarity, the one-box Jack rule in this normalization is
\[
\alpha\partial_{p_1}J_\eta=\alpha N\sum_{s\in R(\eta)}d_\eta(s)J_{\eta-s}.
\]
To see the scalar, write \(P_{\rho,\eta}=[J_\eta]p_1J_\rho\), \(\rho=\eta-s\). The path weights defining the down probability give \(d_\eta(s)=P_{\rho,\eta}[J_\rho]p_1^{N-1}/[J_\eta]p_1^N\). Rescaling each Jack changes numerator and denominator by the same factor. Since \([p_1^N]J_\eta=1\), the Hall product gives \([J_\eta]p_1^N=\alpha^N N!/j_\eta\). The adjoint of multiplication by \(p_1\) is \(\alpha\partial_{p_1}\), so the coefficient of \(J_\rho\) is \(P_{\rho,\eta}j_\eta/j_\rho=\alpha N d_\eta(s)\). Stanley's evaluation formula gives \(J_\eta\big|_{r_i=u}=\prod_{a\in\eta}(u+c(a))\). Thus (4) at \(v=b-u\), multiplied by this product, equals \((\alpha\partial_{r_1}J_\eta)(u,u,\ldots)\) after subtracting the linear term in \(v\). By (3), termwise in the Jack expansion of \(K\),
\[
\Theta'_p W=\left.\alpha\partial_{r_1}T\right|_{r_i=u}.
\tag{5}
\]
The calculation holds for \(\alpha>0\), with formal \(u\), and therefore as an identity of rational functions in \(\alpha,u\). [Chapuy–Dołęga, Theorem 5.3](https://arxiv.org/html/2004.07824v4), [Olshanski, Definition 3.1](https://arxiv.org/pdf/0902.3395v3#page=21)

## 3. Positive recursion and the geometric coefficients

The catalytic recurrence can be defined directly over \(\mathbb Z[b,e]\). Let \(\Lambda_e\) be \(\Lambda\) with the explicit coefficient \(\alpha\) of the upward moves replaced by \(e\). Define \(U_0=y_0\) and, for \(m\ge1\),
\[
U_m=x^m\left[S\left(\Lambda_e+u+\sum_{i\ge1}V_i S^i\right)\right]^m y_0,
\qquad V_i=\left.\Theta_p U_i\right|_{p\leftrightarrow q}.
\tag{6}
\]
In (6) a summand \(V_i S^i\) multiplies the current state by the series \(V_i\) and shifts its auxiliary index up by \(i\). The factor \(x^m\) makes the coefficients of \(U_m\) depend only on previously determined sizes on the right, and \(V_i\) starts at size at least \(i\). There are finitely many terms at each size. Each operator uses nonnegative coefficients, multiplication and differentiation. Thus each \(U_m\), \(V_i\) and
\[
F(x;p,q,u)=x\sum_{m\ge0}q_{m+1}\Theta'_p U_m
\tag{7}
\]
has nonnegative integer coefficients.

At \(e=\alpha=b+1\), the conjugate \(K^{-1}C_pK\) replaces \(\alpha D_i(p)\) by \(\alpha D_i(p)+\alpha D_i(p)\log K\), where the second term is multiplication by a series. Equation (1) and the symmetry of \(K\) show that this second term is \(V_i\), by the defining recursion and its uniqueness. Equivalently, the specialized \(U_m\) is \(x^m C_p^m(y_0K)/K\). This is Chapuy and Dołęga's Proposition 5.8 before applying the final \(\Theta_p\). Dividing (5) by \(K\) now shows that (7) specializes to \(\alpha(\partial_{r_1}\log T)|_{r_i=u}\). [Chapuy–Dołęga, equation (53) and Proposition 5.8](https://arxiv.org/html/2004.07824v4)

Give \(b,e\) weights 1 and 2, give \(x\) weight \(-1\), give each \(p_j,q_j,u\) weight 1, and give \(y_i\) weight zero. Each term of \(\Lambda_e\) raises weight by one. Induction in \(x\) in (6) gives weight zero for \(U_m\) and weight one for \(V_i\). Equation (7) has weight one. Its coefficient at \(x^n p_\lambda q_\mu u^{L-1}\) thus has weight \(n+2-\ell(\lambda)-\ell(\mu)-L\) in \(b,e\). The same weight holds for the sum in Theorem 1. Indeed, the scaling of \(t_1,t_2\) in the fixed-point formula assigns each disconnected triple weight \(n-\ell(\lambda)-\ell(\mu)-\ell(\rho)\). This grading adds under all products in the logarithm, and the exterior factor \(e\) adds 2. Mozgovoy's Theorem 3.9 establishes polynomiality for the connected coefficients. [Mozgovoy, equations (0.2) and (3.4), proof of Theorem 2.6, and Theorem 3.9](https://arxiv.org/abs/2612.06115v1)

Theorem 2.6 of Mozgovoy identifies the specialized full triple series with \(T\), with \(x\) recording size. The coefficient of \(\alpha(\partial_{r_1}\log T)|_{r_i=u}\) is the specialization of the sum in Theorem 1, since differentiating a power-sum monomial marks an occurrence of the part 1. For a fixed nonnegative weight \(w\), the monomials \(b^{w-2j}e^j\) map under \(e=b+1\) to polynomials of distinct degrees \(w-j\). The specialization is therefore injective on that weight space. The negative weight space is zero. This proves that (7) equals the geometric sum coefficientwise before specialization, and proves Theorem 1's first two assertions. [Mozgovoy, equation (3.4) and Theorem 2.6](https://arxiv.org/abs/2612.06115v1)

For the cup-product assertion, first note that the unmarked series \(\sum_{m\ge1}q_m\Theta_p U_m\) has weight two and nonnegative integer coefficients. By (1) it specializes to \(\alpha\sum_m q_mD_m(q)\log K=\alpha x\partial_x\log K\). The same grading and injectivity identify its coefficient at \(x^n p_\lambda q_\mu u\) with \(h_{\lambda\mu,(n)}(b,e)\), since \((n)\) is the only profile of length one. [Chapuy–Dołęga, equation (53) and Theorem 5.10](https://arxiv.org/abs/2004.07824v4)

Take the coefficient of \(p_\lambda q_\mu r_\nu\) in the exponential of the three-point connected series, and multiply it by \(z_\nu e^{\ell(\nu)}\). Any contributing term uses at most two connected factors, because the designated profile has two parts. The term with one factor is positive by the connected assertion, including \(n=2\) where the singleton multiplicity is 2. For two factors the sizes must be \(n-1\) and 1. Each factor has a full-cycle profile in the designated alphabet, so both are positive by the unmarked series calculation. A term with two factors can contribute only if \(\ell(\nu)\ge2\), so its two factors of \(e^{-1}\) cancel against the prefactor. The factor of \(1/2!\) in the exponential is positive and covers the equal sizes at \(n=2\). Mozgovoy's integrality theorem puts all these cup-product coefficients in \(\mathbb N[b,e]\). [Mozgovoy, Lemmas 3.1 and 3.13 and Theorem 3.5](https://arxiv.org/abs/2612.06115v1)

## Verification

The all-size assertion is a written proof using the cited identities. The exact replay compares the new recursion against spectral Jack localization for \(n\le8\), checking 6,554 ordered singleton-marked marginals, including 917 ordered pairs with the fixed profile \((n-1,1)\). It checks 3,508 rooted symmetry states and reconstructs 1,343 cup coefficients. Direct coefficient extraction tests 3,155 one-box coefficients at \(\alpha=1,2,5/2,4,7\), including zero coefficients for shapes unrelated by deleting one box. An example with all profiles of length at least two is \(h_{(2,2,2,2),(4,4),(7,1)}=24b^2+8e\).

Run the check with CPython 3.14.4 from the directory containing this note.

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -B code/check_singleton.py
```

The recurrence and the spectral calculation use separate algorithms. The all-size proof has no Lean formalization or independent human review. OpenAI Codex (GPT-6, session-reported model family) produced the derivation, implementation and exposition on 8 December 2026 UTC. The general positivity questions outside the proved profile and sums remain open.
