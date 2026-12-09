# The refined Koornwinder Cauchy identity with two boundary parameters

Tomás Correia · Independent researcher · www.tomdco.com

9 December 2026 · Version 1.0

## Abstract

The refined Cauchy identity proposed by Betea, Wheeler and Zinn-Justin holds in every rank and for an arbitrary refinement parameter when at most two of its four Koornwinder boundary parameters are nonzero. We prove it by adjoining zero Hall–Littlewood variables to the ordinary reflecting identity, reducing the determinant, and using the rational dependence of lifted Koornwinder functions on rank. Exact rational checks accompany the algebraic proof, which has machine review only.

## 1. Introduction

Betea, Wheeler and Zinn-Justin proposed a single-determinant formula for a Hall–Littlewood Cauchy series with a refinement parameter and four Koornwinder boundary parameters. Their unrefined specialization is a product identity. Wheeler and Zinn-Justin proved the reflecting case at ordinary rank with all four boundaries zero and left the lifted refinement open. [Betea, Wheeler and Zinn-Justin, Conjecture 2 and Eq. (69)](https://arxiv.org/pdf/1405.7035v1#page=32), [Wheeler and Zinn-Justin, §6 and Theorem 6](https://arxiv.org/pdf/1508.02236v2#page=28).

Theorem 1 proves their formula in every rank and for arbitrary refinement on each coordinate subspace with at most two nonzero boundaries. We first add the two boundaries to the ordinary reflecting identity using Hall–Littlewood Pieri coefficients and signed symmetrization. We then let the ordinary Koornwinder rank exceed the number of Hall–Littlewood variables. On the determinant side the surplus zero variables become polynomial rows. Their elimination makes the excess rank enter only as a power of the Hall–Littlewood parameter. Rains's specialization theorem and polynomial independence of the reciprocal power sums then give arbitrary refinement. [Rains, Definition 5 and Theorem 7.1](https://arxiv.org/pdf/math/0112035v4#page=43).

## 2. The identity

For \(m\ge 0\), put \((u;t)_m=\prod_{j=0}^{m-1}(1-ut^j)\). For a partition \(\lambda\) padded to \(n\) parts, let \(m_i(\lambda)\) be the multiplicity of \(i\), and set \(b_\lambda(t)=\prod_{i\ge1}(t;t)_{m_i(\lambda)}\). Write \(P_\lambda\) for the monic Hall–Littlewood polynomial and \(\widetilde K_\lambda\) for Rains's lifted Koornwinder function. For a tuple \(v\), let \(V(v)=\prod_{i<j}(v_j-v_i)\), the determinant of ascending powers with columns indexed by the entries of \(v\). Set \(z_j=y_j+y_j^{-1}\), \(H(X,z)=1-Xz+X^2\), and \(B(X)=(1-aX)(1-bX)\).

**Theorem 1.** For every \(n\ge1\), as a formal power series at \(x=0\) with coefficients rational in \(t,u,a,b,y_1,\ldots,y_n\),
\[
\begin{aligned}
&\sum_{\ell(\lambda)\le n}(u;t)_{n-\ell(\lambda)} b_\lambda(t)P_\lambda(x;t)
  \widetilde K_\lambda(y_1^{\pm1},\ldots,y_n^{\pm1};0,t,ut^{n-1};a,b,0,0)\\
&=\frac{\prod_i B(x_i)/(1-tx_i^2)}{\prod_{i<j}(1-tx_ix_j)}
  \frac{\prod_{i,j}H(tx_i,z_j)}{V(x)V(z)}
  \det_{1\le i,j\le n}\left[\frac1{H(x_i,z_j)}-\frac u{H(tx_i,z_j)}\right].
\end{aligned}                                                    \tag{1}
\]

This is Eq. (66) on the stated boundary subspace. Indeed \(H(X,z_j)=(1-Xy_j)(1-X/y_j)\), \(z_i-z_j=(y_i-y_j)(1-y_i^{-1}y_j^{-1})\), and putting the determinant entry over a common denominator gives the numerator of Eq. (66). The lifted functions are symmetric in their boundary parameters, so any two may be retained. A determinant for the lifted series with three or four independent boundary parameters remains to be determined. [Betea, Wheeler and Zinn-Justin, Eq. (66)](https://arxiv.org/pdf/1405.7035v1#page=32), [Rains, Proposition 7.4](https://arxiv.org/pdf/math/0112035v4#page=44).

## 3. Boundary factors at ordinary rank

Fix a positive integer \(N\), and write \(K_\lambda(Y;c,d)\) for the monic ordinary Koornwinder polynomial at \(q=0\), parameters \((c,d,0,0)\) and spectral variables \(Y_1,\ldots,Y_N\). Define \(v_\lambda=\prod_{s\ge0}(t;t)_{m_s(\lambda)}/(1-t)^N\) with \(N\) padded parts. For a Laurent monomial or polynomial \(f\), put
\[
 \mathcal S(f)=\sum_{w\in W_N} w\!\left(f(Y)\prod_i\frac1{1-Y_i^{-2}}
 \prod_{i<j}\frac{(1-tY_j/Y_i)(1-t/(Y_iY_j))}{(1-Y_j/Y_i)(1-1/(Y_iY_j))}\right),
\]
where \(W_N\) permutes and independently inverts the \(Y_i\). Venkateswaran's signed-permutation formula, with auxiliary parameters zero, gives
\[
 C_\lambda(c,d):=v_\lambda K_\lambda(Y;c,d)=
 \mathcal S\!\left(Y^\lambda\prod_{i\le\ell(\lambda)}(1-c/Y_i)(1-d/Y_i)\right).
 \tag{2}
\]
The normalization in her Eq. (1) reduces to \(v_\lambda\) because the product of the four true boundary parameters is zero. [Venkateswaran, Eqs. (1), (5) and Theorems 2.6, 2.8](https://arxiv.org/pdf/1209.2933v2#page=3).

**Lemma 2.** For \(\lambda\) of length at most \(N\),
\[
 C_\lambda(c,d)=\sum_{\mu:\,\lambda/\mu\text{ vertical}}(-c)^{|\lambda|-|\mu|}
 \left(\prod_{k\ge1}{m_k(\lambda)\brack \lambda'_k-\mu'_k}_t\right) C_\mu(d,0).
 \tag{3}
\]
Here a vertical strip removes at most one box from each row, and \(\lambda'_k\) and \(\mu'_k\) are the column lengths. The Gaussian binomial is \({m\brack r}_t=(t;t)_m/((t;t)_r(t;t)_{m-r})\).

To prove (3), first note two properties of \(\mathcal S\). If the two adjacent exponents are \(h-1,h\), moving the larger one to the left multiplies the resulting symmetrized expression by \(t\) to give the original expression. This holds in the presence of a factor symmetric in those two variables. Indeed all factors of the kernel other than \((Y_i-tY_{i+1})/(Y_i-Y_{i+1})\) are invariant under the adjacent swap. Pairing its two contributions gives the rule by the identity
\[
 Y_{i+1}\frac{Y_i-tY_{i+1}}{Y_i-Y_{i+1}}
 +Y_i\frac{Y_{i+1}-tY_i}{Y_{i+1}-Y_i}=t(Y_i+Y_{i+1}),
\]
while the same pair with the larger exponent first gives \(Y_i+Y_{i+1}\), after removing the common powers. Also, a monomial whose last exponent is \(-1\) has zero symmetrization. Pair the terms under inversion of \(Y_N\), using \(Y_N^{-1}/(1-Y_N^{-2})+Y_N/(1-Y_N^2)=0\). All pair factors involving \(Y_N\) are invariant under this inversion.

Expand the factors containing \(c\) in (2). In each block of original parts equal to \(k\ge1\), a choice of lowered positions forms a word in \(k\) and \(k-1\). Sort within each block by the adjacent rule. The factor involving \(d\) is symmetric on the block and the sorted exponent tuple is a partition \(\mu\) because the original parts in distinct blocks differ by at least one. If \(r\) positions are lowered in a block of size \(m\), summing the weights \(t^{\#\{\text{lowered position before an unlowered one}\}}\) gives \({m\brack r}_t\), by the binary-word recurrence obtained by splitting on the last letter. The number lowered from original part \(k\) is \(\lambda'_k-\mu'_k\).

The \(d\)-factor after sorting still extends to \(\ell(\lambda)\). To shorten it to \(\ell(\mu)\), expand the surplus factors on that zero tail. Every term using at least one surplus factor has an exponent \(-1\) followed only by \(0\)'s and \(-1\)'s. Send a rightmost \(-1\) to the last position by the same adjacent rule with \(h=0\); the inversion rule gives zero. The surviving expression is \(C_\mu(d,0)\). This proves the lemma.

The vertical Pieri rule for \(P_\mu e_r\) has exactly the product of Gaussian binomials in (3) as its coefficient of \(P_\lambda\), where \(e_r\) is the elementary symmetric polynomial of degree \(r\) and \(|\lambda|-|\mu|=r\). Multiplying \(\sum_\mu P_\mu C_\mu(d,0)\) by \(\prod_i(1-cx_i)=\sum_r(-c)^r e_r(x)\) thus gives \(\sum_\lambda P_\lambda C_\lambda(c,d)\). Apply this first to add one boundary to the zero-boundary series and then to add the second. Since \((1-t)^N v_\lambda=(t;t)_{N-\ell(\lambda)}b_\lambda(t)\), the same multipliers apply to the weighted series in (1). The ordinary specialization of (1) at \(n=N,u=t\) now follows from Wheeler and Zinn-Justin's Theorem 6. At \(u=t\) the entry after taking a common denominator has numerator \((1-t)(1-tx_i^2)\), so the row factors cancel to give their Eq. (85). [Macdonald, Ch. VI, (6.24)(iv), at \(q=0\)](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf#page=352), [Wheeler and Zinn-Justin, Eq. (85)](https://arxiv.org/pdf/1508.02236v2#page=28).

## 4. Reduction of the reflecting determinant

Let \(N=n+M\) with \(M\ge0\), and put \(Z_j=Y_j+Y_j^{-1}\) for \(1\le j\le N\). Keep \(x_1,\ldots,x_n\) and specialize the first \(M\) Hall–Littlewood variables to zero in the ordinary identity. Divide by \((t;t)_M\). Hall–Littlewood stability gives the series with zero-part weight \((t^{M+1};t)_{n-\ell(\lambda)}\) and ordinary \(K_\lambda(Y;a,b)\) at rank \(N\).

For the determinant, first keep the initial variables as \(\varepsilon d_1,\ldots,\varepsilon d_M\), with distinct auxiliary \(d_i\). In those rows the coefficient of \(X^k\) in \(H(X,Z)^{-1}-tH(tX,Z)^{-1}\) is \((1-t^{k+1})\) times a monic polynomial of degree \(k\) in \(Z\). The coefficient assertion follows by expanding the reciprocal of \(1-XZ+X^2\). The leading alternating term comes from distinct exponents \(0,\ldots,M-1\). After dividing by their Vandermonde and by \((t;t)_M\), row operations give the initial rows \(1,Z,\ldots,Z^{M-1}\). The Vandermonde factors between these variables and the surviving variables limit to \(\prod_i x_i^M\). All other prefactors involving the first \(M\) variables limit to \(1\).

Expand the last \(n\) rows into choices \(s_i\in\{1,t\}\), with weight \((-t)^{\#\{i:s_i=t\}}\), and put \(r_i=s_i x_i\). The corresponding mixed determinant, divided by \(V(Z)\), is
\[
 \left(\prod_i r_i^M\right)
 \frac{V(r)\prod_{i<j}(1-r_ir_j)}{\prod_{i,j}H(r_i,Z_j)}.                 \tag{4}
\]
To see this, multiply each column by \(Q(Z_j)=\prod_i H(r_i,Z_j)\). The polynomial rows become \(Z^kQ(Z)\) for \(0\le k<M\), followed by \(Q(Z)/H(r_i,Z)\) of degree \(n-1\). Moving the rows of degree \(n-1\) to the top has sign \((-1)^{Mn}\), which cancels the signs from the leading coefficients of the former rows. The remaining factor from the former rows is \(\prod_i r_i^M\). To compute the coefficient determinant of the last family, evaluate it at \(w_j=r_j+r_j^{-1}\). The evaluation matrix is diagonal and its determinant divided by \(V(w)\) is \(\prod_i r_i^{n-1}(-1)^{n(n-1)/2}V(w)\). Since \(w_j-w_i=(r_j-r_i)(1-1/(r_i r_j))\), this is \(V(r)\prod_{i<j}(1-r_ir_j)\). This proves (4) over the rational function field.

For a formal alphabet \(A\) write
\[
 \Omega(X;A)=\exp\!\left(\sum_{k\ge1}(1-t^k)p_k(A)X^k/k\right).
\]
On \(A=(Y_1^{\pm1},\ldots,Y_N^{\pm1})\), this is \(\prod_j H(tX,Z_j)/H(X,Z_j)\). The ratio between the determinant prefactor \(\prod_{i,j}H(tx_i,Z_j)\) and the denominator in (4) therefore contributes \(\Omega(x_i;A)\) exactly when \(s_i=1\). Further, \(\prod_i r_i^M/x_i^M=\prod_i s_i^M\) changes the row weight from \(-t\) to \(-t^{M+1}\). It follows that the divided, specialized determinant side is the following expression with \(u=t^{M+1}\):
\[
 \mathcal D_n(x;u;A)=
 \frac{\prod_i B(x_i)/(1-tx_i^2)}{V(x)\prod_{i<j}(1-tx_ix_j)}
 \sum_{s_1,\ldots,s_n\in\{1,t\}}(-u)^{\#\{i:s_i=t\}}
 V(r)\prod_{i<j}(1-r_i r_j)\prod_{i:s_i=1}\Omega(x_i;A).                 \tag{5}
\]
This is a formal series with symmetric-function coefficients: the sum in the numerator is alternating in the \(x_i\), so each homogeneous component is divisible by \(V(x)\). For \(N=n\) the same row expansion and (4) with \(M=0\) show that (5) is precisely the determinant of (1) on an alphabet of \(n\) reciprocal pairs, for any \(u\).

## 5. Arbitrary refinement

Let \(A\) now be a formal symmetric-function alphabet. The following two formal series have coefficients in \(\mathbb Q(t,u,a,b)[p_1(A),p_2(A),\ldots]\):
\[
 \sum_{\ell(\lambda)\le n}(u;t)_{n-\ell(\lambda)} b_\lambda(t)P_\lambda(x;t)
    \widetilde K_\lambda(A;0,t,ut^{n-1};a,b,0,0),\qquad
 \mathcal D_n(x;u;A).
\]
Here we use Rains's rational rank lift. We detail why specializing \(q\) and the two boundary parameters to zero is legitimate. In each lifted function there are finitely many power-sum monomials with rational coefficients. For a fixed finite set \(p_1,\ldots,p_D\), evaluation on \(N\) reciprocal pairs is injective for \(N\ge D\). In fact \(Y^k+Y^{-k}\) is a monic polynomial of degree \(k\) in \(Y+Y^{-1}\), so the reciprocal power sums are obtained from the first \(D\) ordinary power sums in the independent variables \(Z_j\) by an invertible triangular change, including constants. For any one of the parameters being set to zero, a lowest negative Laurent coefficient, if present, would survive evaluation at \(T=t^N\) and on reciprocal pairs for all sufficiently large \(N\). This uses injectivity and the fact that nonzero rational functions of \(T\) can vanish or have poles at only finitely many distinct \(t^N\). But Rains's Theorem 7.1 evaluates to the ordinary polynomial there, which is regular at \(q=0\) by Venkateswaran's specialization and at zero boundary parameters by her signed-permutation formula. Apply the argument first to \(q\), then to each boundary parameter being set to zero. Thus the rational lift specializes and gives the ordinary polynomials at all sufficiently large ranks for each fixed partition. [Rains, Definition 5 and Theorem 7.1](https://arxiv.org/pdf/math/0112035v4#page=43), [Venkateswaran, §2](https://arxiv.org/pdf/1209.2933v2#page=3).

For any fixed monomial in \(x\), the difference of the displayed series uses only finitely many power sums. For all sufficiently large \(M\), substituting \(u=t^{M+1}\) makes \(ut^{n-1}=t^{n+M}\). After evaluation on \(n+M\) reciprocal pairs, the difference vanishes by the ordinary identity and the rank reduction. Injectivity shows that its coefficients in the power sums vanish at each such \(u\). They are rational functions of \(u\) over \(\mathbb Q(t,a,b)\), and the infinitely many values \(t^{M+1}\) are distinct with \(t\) indeterminate. The difference is therefore zero. Evaluate on \(n\) reciprocal pairs and use (5) to recover (1). \(\square\)

## References

- Dan Betea, Michael Wheeler and Paul Zinn-Justin. *Refined Cauchy/Littlewood identities and six-vertex model partition functions II. Proofs and new conjectures*. J. Algebraic Combin. 42 (2015), 555–603. [DOI](https://doi.org/10.1007/s10801-015-0592-3), [arXiv:1405.7035v1](https://arxiv.org/abs/1405.7035v1).
- Ian G. Macdonald. *Symmetric Functions and Hall Polynomials*. 2nd ed., Clarendon Press, Oxford, 1995. [DOI](https://doi.org/10.1093/oso/9780198534891.001.0001).
- Eric M. Rains. *\(BC_n\)-symmetric polynomials*. Transform. Groups 10 (2005), 63–132. [arXiv:math/0112035v4](https://arxiv.org/abs/math/0112035v4).
- Vidya Venkateswaran. *Symmetric and nonsymmetric Hall–Littlewood polynomials of type \(BC\)*. [arXiv:1209.2933v2](https://arxiv.org/abs/1209.2933v2), 2013.
- Michael Wheeler and Paul Zinn-Justin. *Refined Cauchy/Littlewood identities and six-vertex model partition functions III. Deformed bosons*. Adv. Math. 299 (2016), 543–600. [arXiv:1508.02236v2](https://arxiv.org/abs/1508.02236v2).

## Verification

The algebraic proof applies in every rank with indeterminate refinement. The primary exact rational replay checks 104 values. An independent implementation checks 140 coefficients and 15 mixed determinants. [Replay instructions](REPLAY.md)

OpenAI Codex (GPT-6) developed and drafted the proof and wrote the primary tests. A separate Codex session reviewed the proof and ran independent tests. A further session prepared this release. Human specialist review and Lean formalization remain pending. The author takes responsibility for the content as published.
