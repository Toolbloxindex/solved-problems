# The four-boundary refined Koornwinder Cauchy series and the exact locus of its proposed determinant

Tomás Correia · Independent researcher · www.tomdco.com

9 December 2026 · Version 2.0

## Abstract

We evaluate the Hall–Littlewood Cauchy series proposed by Betea, Wheeler and Zinn-Justin with lifted Koornwinder functions in every rank, with arbitrary refinement and four boundary parameters. An explicit coefficient transfer reduces the evaluation to a two-boundary determinant. On the regular, nondegenerate parameter locus the determinant originally proposed by the authors gives the series exactly when at least two boundaries vanish. A one-variable restriction yields a quadratic discrepancy in every rank at the boundary choice associated with the double-U-turn six-vertex model.

## 1. Introduction

Refined Cauchy identities express generating series of symmetric polynomials as six-vertex partition functions. Betea, Wheeler and Zinn-Justin proposed a single-determinant evaluation of a Hall–Littlewood Cauchy series with lifted Koornwinder functions and four boundary parameters. Their unrefined specialization is a product. Wheeler and Zinn-Justin proved the reflecting case at ordinary rank with all boundaries zero and left the lifted refinement open. The first version of this paper, released on 9 December 2026, proved the determinant identity in every rank at arbitrary refinement with two free boundaries. [Betea, Wheeler and Zinn-Justin, Conjecture 2 and Eq. (69)](https://arxiv.org/pdf/1405.7035v1#page=32) · [Wheeler and Zinn-Justin, Theorem 6 and §6](https://arxiv.org/pdf/1508.02236v2#page=28) · [First version](https://doi.org/10.5281/zenodo.24995199).

Theorem 1 records the two-boundary determinant. Theorem 2 gives the series coefficientwise from that determinant in every rank, at arbitrary refinement and with four independent boundary parameters. Theorem 3 computes the full difference on the one-variable restriction. At regular characteristic-zero specializations with nonzero Hall–Littlewood parameter, refinement parameter and product of zero-part weights, its quadratic and linear coefficients give the exact boundary locus where the original determinant holds. Corollary 4 treats the double-U-turn specialization singled out in the conjecture's discussion. Corollary 5 gives the homogeneous linear obstruction in all Hall–Littlewood variables.

We derive the two-boundary identity by inserting boundaries at ordinary rank and adjoining zero Hall–Littlewood variables. For four boundaries, the ordinary signed sum leads to two vertical-strip expansions followed by straightening the negative exponents in the last positions. Rational dependence on rank lifts both calculations. To compare the original sides, we use the simple poles and polynomial part at infinity of their one-variable restrictions. The Koornwinder signed sum is due to Venkateswaran, and the rank specialization and lift are due to Rains. The boundary transfer and the calculation of the complete discrepancy are the deductions made here. [Venkateswaran, §2](https://arxiv.org/pdf/1209.2933v2#page=3) · [Rains, Definition 5 and Theorem 7.1](https://arxiv.org/pdf/math/0112035v4#page=43).

## 2. Statements

Fix \(n\ge1\), let \(x=(x_1,\ldots,x_n)\), \(y=(y_1,\ldots,y_n)\), \(T=ut^{n-1}\), \(z_j=y_j+y_j^{-1}\), and \(H(X,z)=1-Xz+X^2\). For a tuple \(v\), write \(V(v)=\prod_{i<j}(v_j-v_i)\). For the boundary tuple \(B=(a,b,c,d)\) let \(\beta_B(X)=\prod_{v\in B}(1-vX)\), and set \(B_2=(a,b,0,0)\). Write \((u;t)_h=\prod_{i=0}^{h-1}(1-ut^i)\) and \(W_h=(u;t)_h\). For a partition \(\lambda\), let \(\ell(\lambda)\) denote its length, \(|\lambda|\) the sum of its parts, \(m_v(\lambda)\) its multiplicity of the positive part \(v\), \(b_\lambda(t)=\prod_{v\ge1}(t;t)_{m_v(\lambda)}\) and \(A_\lambda=W_{n-\ell(\lambda)}b_\lambda(t)\). Use monic Hall–Littlewood polynomials \(P_\lambda\) and Rains's lifted Koornwinder functions \(\widetilde K_\lambda\). Define the two sides of the original Eq. (66) by
\[
\begin{aligned}
 L_B &= \sum_{\ell(\lambda)\le n} A_\lambda P_\lambda(x;t)
       \widetilde K_\lambda(y_1^{\pm1},\ldots,y_n^{\pm1};0,t,T;B),\\
 D_B &= \frac{\prod_i \beta_B(x_i)/(1-tx_i^2)}{\prod_{i<j}(1-tx_ix_j)}
        \frac{\prod_{i,j}H(tx_i,z_j)}{V(x)V(z)}
        \det_{1\le i,j\le n}\left[\frac1{H(x_i,z_j)}-\frac u{H(tx_i,z_j)}\right].
\end{aligned}                                                    \tag{1}
\]
The equality of the two presentations of the determinant follows from \(H(X,z_j)=(1-Xy_j)(1-X/y_j)\), the identity \(z_i-z_j=(y_i-y_j)(1-y_i^{-1}y_j^{-1})\), and putting each matrix entry over a common denominator. The two Vandermonde signs cancel. We work with formal series at \(x=0\) with rational parameter coefficients. [Betea, Wheeler and Zinn-Justin, Eq. (66)](https://arxiv.org/pdf/1405.7035v1#page=32).

**Theorem 1.** If at least two entries of \(B\) vanish, then \(L_B=D_B\) for every \(n\ge1\) and arbitrary refinement \(u\).

For a vertical strip \(\alpha/\beta\), with at most one removed box per row, set
\[
 \kappa_{\alpha\beta}=\prod_{v\ge1}{m_v(\alpha)\brack \alpha'_v-\beta'_v}_t,
 \qquad {m\brack k}_t=\frac{(t;t)_m}{(t;t)_k(t;t)_{m-k}},
\]
where primes denote conjugate partitions. Define polynomials \(F_{p,k}(s;Z)\), with parameters \(a,b,t\), by
\[
\begin{aligned}
 F_{p,0}(s;Z)&=s^p,\\
 F_{p,k}(s;Z)&=-ab Zt^{-p-1}F_{p+1,k-1}(s;Z)
       +(a+b)t^{k-1}F_{p,k-1}(s;Z)\\
   &\quad+ab t^{k-2}(1-t^{k-1})F_{p,k-2}(s;Z)\qquad (k\ge1).
\end{aligned}                                                     \tag{2}
\]
Omit the final summand at \(k=1\). Only powers from \(s^p\) through \(s^{p+k}\) occur.

Write \([P_\lambda]F\) for the Hall–Littlewood basis coefficient of a symmetric formal series \(F\).

**Theorem 2.** Put \(l=\ell(\lambda)\) and \(Q_\lambda=(abcd T^2t^{-2l};t)_{m_1(\lambda)}\). For every \(\lambda\) of length at most \(n\),
\[
\begin{aligned}
 [P_\lambda]L_B={1\over Q_\lambda}
 \sum_{\substack{\lambda/\mu,\,\mu/\nu\;\mathrm{vertical}}}
 &(-c)^{|\lambda|-|\mu|}(-d)^{|\mu|-|\nu|}
 \kappa_{\lambda\mu}\kappa_{\mu\nu}\\[-2pt]
 \cdot\sum_{k=0}^{l-\ell(\mu)}&{l-\ell(\mu)\brack k}_t(-dTt^{-l})^k
 \sum_{j=0}^k [s^j]F_{0,k}(s;Tt^{-\ell(\nu)})\\[-2pt]
 &\hspace{10mm}\cdot\prod_{i=\ell(\rho)+1}^l(1-abTt^{-i})\;[P_\rho]D_{B_2},
 \qquad \rho=\nu\cup(1^j).
\end{aligned}                                                     \tag{3}
\]
Here \(\nu\cup(1^j)\) appends \(j\) parts equal to one. Each coefficient of the four-boundary series is given by finite operations on coefficients of the explicit two-boundary determinant of degrees at most \(|\lambda|\). Formula (3) uses the original weight, monic normalization and lifted rank parameter for all four independent boundaries.

Write \(E_i=e_i(a,b,c,d)\) for the elementary symmetric boundary polynomials and \(r=T/t\). The following result uses a one-variable restriction of each original side, with the original lift \(T\) and all spectral variables retained.

**Theorem 3.** On \(x=(X,0,\ldots,0)\), the full formal difference of Eq. (66) is
\[
 L_B(X,0,\ldots,0)-D_B(X,0,\ldots,0)
 = W_n\left(\frac{rE_3-r^2E_4E_1}{1-r^2E_4}X-r E_4 X^2\right).       \tag{4}
\]
At any regular specialization over a characteristic-zero field with \(t\ne 0\) and \(rW_n\ne0\), the full formal equality in the Hall–Littlewood variables holds if and only if at least two boundary parameters vanish. The claim concerns equality of series at that specialization. The classification excludes the zero factors listed in its hypotheses, while (4) holds as an identity of rational formal coefficients.

**Corollary 4.** For the double-U-turn comparison highlighted immediately after Eq. (66), take \(u=-t\) and \(B=(1,-1,\sqrt t,-\sqrt t)\). Then \(E_1=E_3=0\), \(E_4=t\), and (4) becomes
\[
 t^n\prod_{i=1}^{n}(1+t^i)\,X^2.
\]
Thus in every rank the series fails to equal the quoted determinant under this specialization. The authors' comparison of the two determinants in Eqs. (64) and (66) still applies. [Betea, Wheeler and Zinn-Justin, paragraph following Eq. (66)](https://arxiv.org/pdf/1405.7035v1#page=32).

**Corollary 5.** The two constant terms in (1) are \(W_n\), and their homogeneous terms of degree one differ by
\[
 W_n\frac{rE_3-r^2E_4E_1}{1-r^2E_4}\sum_{i=1}^{n} x_i.
\]
In particular the proposed equality fails generically in every rank, already with three nonzero boundaries.

## 3. Proof of the two-boundary determinant

### Boundary factors at ordinary rank

Fix a positive integer \(N\), and write \(K_\lambda(Y;c,d)\) for the monic ordinary Koornwinder polynomial at \(q=0\), parameters \((c,d,0,0)\) and spectral variables \(Y_1,\ldots,Y_N\). Define \(v_\lambda=\prod_{s\ge0}(t;t)_{m_s(\lambda)}/(1-t)^N\) with \(N\) padded parts. For a Laurent monomial or polynomial \(f\), put
\[
 \mathcal S(f)=\sum_{w\in W_N} w\!\left(f(Y)\prod_i\frac1{1-Y_i^{-2}}
 \prod_{i<j}\frac{(1-tY_j/Y_i)(1-t/(Y_iY_j))}{(1-Y_j/Y_i)(1-1/(Y_iY_j))}\right),
\]
where \(W_N\) permutes and independently inverts the \(Y_i\). Venkateswaran's signed-permutation formula, with auxiliary parameters zero, gives
\[
 C_\lambda(c,d):=v_\lambda K_\lambda(Y;c,d)=
 \mathcal S\!\left(Y^\lambda\prod_{i\le\ell(\lambda)}(1-c/Y_i)(1-d/Y_i)\right).
 \tag{5}
\]
The normalization in her Eq. (1) reduces to \(v_\lambda\) because the product of the four true boundary parameters is zero. [Venkateswaran, Eqs. (1), (5) and Theorems 2.6, 2.8](https://arxiv.org/pdf/1209.2933v2#page=3).

**Lemma 6.** For \(\lambda\) of length at most \(N\),
\[
 C_\lambda(c,d)=\sum_{\mu:\,\lambda/\mu\text{ vertical}}(-c)^{|\lambda|-|\mu|}
 \left(\prod_{k\ge1}{m_k(\lambda)\brack \lambda'_k-\mu'_k}_t\right) C_\mu(d,0).
 \tag{6}
\]
Here a vertical strip removes at most one box from each row, and \(\lambda'_k\) and \(\mu'_k\) are the column lengths. The Gaussian binomial is \({m\brack r}_t=(t;t)_m/((t;t)_r(t;t)_{m-r})\).

To prove (6), first note two properties of \(\mathcal S\). If the two adjacent exponents are \(h-1,h\), moving the larger one to the left multiplies the resulting symmetrized expression by \(t\) to give the original expression. This holds in the presence of a factor symmetric in those two variables. Indeed all factors of the kernel other than \((Y_i-tY_{i+1})/(Y_i-Y_{i+1})\) are invariant under the adjacent swap. Pairing its two contributions gives the rule by the identity
\[
 Y_{i+1}\frac{Y_i-tY_{i+1}}{Y_i-Y_{i+1}}
 +Y_i\frac{Y_{i+1}-tY_i}{Y_{i+1}-Y_i}=t(Y_i+Y_{i+1}),
\]
while the same pair with the larger exponent first gives \(Y_i+Y_{i+1}\), after removing the common powers. Also, a monomial whose last exponent is \(-1\) has zero symmetrization. Pair the terms under inversion of \(Y_N\), using \(Y_N^{-1}/(1-Y_N^{-2})+Y_N/(1-Y_N^2)=0\). All pair factors involving \(Y_N\) are invariant under this inversion.

Expand the factors containing \(c\) in (5). In each block of original parts equal to \(k\ge1\), a choice of lowered positions forms a word in \(k\) and \(k-1\). Sort within each block by the adjacent rule. The factor involving \(d\) is symmetric on the block and the sorted exponent tuple is a partition \(\mu\) because the original parts in distinct blocks differ by at least one. If \(r\) positions are lowered in a block of size \(m\), summing the weights \(t^{\#\{\text{lowered position before an unlowered one}\}}\) gives \({m\brack r}_t\), by the binary-word recurrence obtained by splitting on the last letter. The number lowered from original part \(k\) is \(\lambda'_k-\mu'_k\).

The \(d\)-factor after sorting still extends to \(\ell(\lambda)\). To shorten it to \(\ell(\mu)\), expand the surplus factors on that zero tail. Every term using at least one surplus factor has an exponent \(-1\) followed only by \(0\)'s and \(-1\)'s. Send a rightmost \(-1\) to the last position by the same adjacent rule with \(h=0\); the inversion rule gives zero. The surviving expression is \(C_\mu(d,0)\). This proves the lemma.

The vertical Pieri rule for \(P_\mu e_r\) has exactly the product of Gaussian binomials in (6) as its coefficient of \(P_\lambda\), where \(e_r\) is the elementary symmetric polynomial of degree \(r\) and \(|\lambda|-|\mu|=r\). Multiplying \(\sum_\mu P_\mu C_\mu(d,0)\) by \(\prod_i(1-cx_i)=\sum_r(-c)^r e_r(x)\) thus gives \(\sum_\lambda P_\lambda C_\lambda(c,d)\). Apply this first to add one boundary to the zero-boundary series and then to add the second. Since \((1-t)^N v_\lambda=(t;t)_{N-\ell(\lambda)}b_\lambda(t)\), the same multipliers apply to the weighted series in (1). The ordinary specialization of Theorem 1 at \(n=N,u=t\) now follows from Wheeler and Zinn-Justin's Theorem 6. At \(u=t\) the entry after taking a common denominator has numerator \((1-t)(1-tx_i^2)\), so the row factors cancel to give their Eq. (85). [Macdonald, Ch. VI, (6.24)(iv), at \(q=0\)](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf#page=352), [Wheeler and Zinn-Justin, Eq. (85)](https://arxiv.org/pdf/1508.02236v2#page=28).

### Reduction of the reflecting determinant

Let \(N=n+M\) with \(M\ge0\), and put \(Z_j=Y_j+Y_j^{-1}\) for \(1\le j\le N\). Keep \(x_1,\ldots,x_n\) and specialize the first \(M\) Hall–Littlewood variables to zero in the ordinary identity. Divide by \((t;t)_M\). Hall–Littlewood stability gives the series with zero-part weight \((t^{M+1};t)_{n-\ell(\lambda)}\) and ordinary \(K_\lambda(Y;a,b)\) at rank \(N\).

For the determinant, first keep the initial variables as \(\varepsilon d_1,\ldots,\varepsilon d_M\), with distinct auxiliary \(d_i\). In those rows the coefficient of \(X^k\) in \(H(X,Z)^{-1}-tH(tX,Z)^{-1}\) is \((1-t^{k+1})\) times a monic polynomial of degree \(k\) in \(Z\). The coefficient assertion follows by expanding the reciprocal of \(1-XZ+X^2\). The leading alternating term comes from distinct exponents \(0,\ldots,M-1\). After dividing by their Vandermonde and by \((t;t)_M\), row operations give the initial rows \(1,Z,\ldots,Z^{M-1}\). The Vandermonde factors between these variables and the surviving variables limit to \(\prod_i x_i^M\). All other prefactors involving the first \(M\) variables limit to \(1\).

Expand the last \(n\) rows into choices \(s_i\in\{1,t\}\), with weight \((-t)^{\#\{i:s_i=t\}}\), and put \(r_i=s_i x_i\). The corresponding mixed determinant, divided by \(V(Z)\), is
\[
 \left(\prod_i r_i^M\right)
 \frac{V(r)\prod_{i<j}(1-r_ir_j)}{\prod_{i,j}H(r_i,Z_j)}.                 \tag{7}
\]
To see this, multiply each column by \(Q(Z_j)=\prod_i H(r_i,Z_j)\). The polynomial rows become \(Z^kQ(Z)\) for \(0\le k<M\), followed by \(Q(Z)/H(r_i,Z)\) of degree \(n-1\). Moving the rows of degree \(n-1\) to the top has sign \((-1)^{Mn}\), which cancels the signs from the leading coefficients of the former rows. The remaining factor from the former rows is \(\prod_i r_i^M\). To compute the coefficient determinant of the last family, evaluate it at \(w_j=r_j+r_j^{-1}\). The evaluation matrix is diagonal and its determinant divided by \(V(w)\) is \(\prod_i r_i^{n-1}(-1)^{n(n-1)/2}V(w)\). Since \(w_j-w_i=(r_j-r_i)(1-1/(r_i r_j))\), this is \(V(r)\prod_{i<j}(1-r_ir_j)\). This proves (7) over the rational function field.

For a formal alphabet \(A\) write
\[
 \Omega(X;A)=\exp\!\left(\sum_{k\ge1}(1-t^k)p_k(A)X^k/k\right).
\]
On \(A=(Y_1^{\pm1},\ldots,Y_N^{\pm1})\), this is \(\prod_j H(tX,Z_j)/H(X,Z_j)\). The ratio between the determinant prefactor \(\prod_{i,j}H(tx_i,Z_j)\) and the denominator in (7) therefore contributes \(\Omega(x_i;A)\) exactly when \(s_i=1\). Further, \(\prod_i r_i^M/x_i^M=\prod_i s_i^M\) changes the row weight from \(-t\) to \(-t^{M+1}\). It follows that the divided, specialized determinant side with boundaries \(B_2\) is the following expression with \(u=t^{M+1}\):
\[
 \mathcal D_n(x;u;A)=
 \frac{\prod_i \beta_{B_2}(x_i)/(1-tx_i^2)}{V(x)\prod_{i<j}(1-tx_ix_j)}
 \sum_{s_1,\ldots,s_n\in\{1,t\}}(-u)^{\#\{i:s_i=t\}}
 V(r)\prod_{i<j}(1-r_i r_j)\prod_{i:s_i=1}\Omega(x_i;A).                 \tag{8}
\]
This is a formal series with symmetric-function coefficients: the sum in the numerator is alternating in the \(x_i\), so each homogeneous component is divisible by \(V(x)\). For \(N=n\) the same row expansion and (7) with \(M=0\) show that (8) is precisely the determinant of (1) on an alphabet of \(n\) reciprocal pairs, for any \(u\).

### Arbitrary refinement

Let \(A\) now be a formal symmetric-function alphabet. The following two formal series have coefficients in \(\mathbb Q(t,u,a,b)[p_1(A),p_2(A),\ldots]\):
\[
 \sum_{\ell(\lambda)\le n}(u;t)_{n-\ell(\lambda)} b_\lambda(t)P_\lambda(x;t)
    \widetilde K_\lambda(A;0,t,ut^{n-1};a,b,0,0),\qquad
 \mathcal D_n(x;u;A).
\]
Here we use Rains's rational rank lift. We detail why specializing \(q\) and the two boundary parameters to zero is legitimate. In each lifted function there are finitely many power-sum monomials with rational coefficients. For a fixed finite set \(p_1,\ldots,p_D\), evaluation on \(N\) reciprocal pairs is injective for \(N\ge D\). In fact \(Y^k+Y^{-k}\) is a monic polynomial of degree \(k\) in \(Y+Y^{-1}\), so the reciprocal power sums are obtained from the first \(D\) ordinary power sums in the independent variables \(Z_j\) by an invertible triangular change, including constants. For any one of the parameters being set to zero, a lowest negative Laurent coefficient, if present, would survive evaluation at \(T=t^N\) and on reciprocal pairs for all sufficiently large \(N\). This uses injectivity and the fact that nonzero rational functions of \(T\) can vanish or have poles at only finitely many distinct \(t^N\). But Rains's Theorem 7.1 evaluates to the ordinary polynomial there, which is regular at \(q=0\) by Venkateswaran's specialization and at zero boundary parameters by her signed-permutation formula. Apply the argument first to \(q\), then to each boundary parameter being set to zero. Thus the rational lift specializes and gives the ordinary polynomials at all sufficiently large ranks for each fixed partition. [Rains, Definition 5 and Theorem 7.1](https://arxiv.org/pdf/math/0112035v4#page=43), [Venkateswaran, §2](https://arxiv.org/pdf/1209.2933v2#page=3).

For any fixed monomial in \(x\), the difference of the displayed series uses only finitely many power sums. For all sufficiently large \(M\), substituting \(u=t^{M+1}\) makes \(ut^{n-1}=t^{n+M}\). After evaluation on \(n+M\) reciprocal pairs, the difference vanishes by the ordinary identity and the rank reduction. Injectivity shows that its coefficients in the power sums vanish at each such \(u\). They are rational functions of \(u\) over \(\mathbb Q(t,a,b)\), and the infinitely many values \(t^{M+1}\) are distinct with \(t\) indeterminate. The difference is therefore zero. Evaluate on \(n\) reciprocal pairs and use (8) to obtain the identity for \(B_2\). Both sides are invariant under permutations of the boundary parameters, so any two may be retained. [Rains, Proposition 7.4](https://arxiv.org/pdf/math/0112035v4#page=44). \(\square\)

## 4. Proof of the four-boundary transfer

### Ordinary calculation

Work at ordinary spectral rank \(N\ge n\), with variables \(Y_1,\ldots,Y_N\) and \(T=t^N\). For a Laurent polynomial \(f\), let
\[
 \mathcal S_N(f)=\sum_{w\in W(BC_N)}w\left(f(Y)\prod_i\frac{1}{1-Y_i^{-2}}
  \prod_{i<j}\frac{(1-tY_j/Y_i)(1-t/(Y_iY_j))}{(1-Y_j/Y_i)(1-1/(Y_iY_j))}\right).
\]
The group permutes and independently inverts the variables. Define \(G(Y)=\prod_i(1-a/Y_i)(1-b/Y_i)\). Venkateswaran's signed sum with auxiliary parameters \((a,b)\) gives
\[
 C_\lambda(B)=\mathcal S_N\left(G(Y)Y^\lambda
         \prod_{i\le l}(1-c/Y_i)(1-d/Y_i)\right)
 =\frac{(t;t)_{N-l}b_\lambda(t)}{(1-t)^N}
   (ab;t)_{N-l} Q_\lambda\,K_\lambda^{(N)}(Y;0,t;B).                \tag{9}
\]
With \(B_2\) the same auxiliary pair gives \(C_\rho(B_2)=\mathcal S_N(GY^\rho)\) and the analogue of (9) without \(Q_\lambda\). The four parameters are the true boundary parameters on positive parts. On zero parts only the two auxiliary parameters appear. The monic, orthogonal polynomials are independent of this auxiliary pair. [Venkateswaran, Eqs. (1), (5) and Theorems 2.6, 2.8](https://arxiv.org/pdf/1209.2933v2#page=3).

Adjacent transposition pairs in \(\mathcal S_N\) give the following local rules for exponents, with any common factor symmetric in the two variables. A pair \((h-1,h)\) straightens to \(t(h,h-1)\). A pair \((-1,1)\) straightens to \(t(1,-1)+(t-1)(0,0)\). Other exponents are held fixed. To verify both, use \((X-tY)/(X-Y)\) and its swapped term. For the gap of one the paired terms, after factoring common powers, are \(t(X+Y)\) in the increasing order and \(X+Y\) in the decreasing order. For the gap of two they are \(t(X^2+Y^2)+(t-1)XY\) and \(X^2+Y^2+(1-t)XY\), after pulling out \((XY)^{-1}\). The equal-exponent pair gives \((1+t)XY\) under the same factorization. The other kernel factors are invariant under the adjacent swap.

Expand the \(c\)-factors in (9). Sorting the lowered and unlowered exponents in each block of equal positive parts of \(\lambda\) produces \(\mu\), with \(\lambda/\mu\) vertical. The \(d\)-factor is symmetric on each block during this sort and still covers the first \(l\) positions. The sum of \(t\) to the inversion count over the binary choices in a block is the Gaussian binomial. This follows by splitting the binary words by their last letter. The coefficient from this expansion is \((-c)^{|\lambda|-|\mu|}\kappa_{\lambda\mu}\).

Expand the \(d\)-factors on the positive block of \(\mu\) in the same manner, giving \(\nu\) and \((-d)^{|\mu|-|\nu|}\kappa_{\mu\nu}\). There are \(l-\ell(\mu)\) further \(d\)-factors on zero positions. Selecting \(k\) of their nonconstant terms gives \(k\) exponents \(-1\). Sort these after the zero exponents, giving \({l-\ell(\mu)\brack k}_t\) from the choices, and an additional \(t^{k(N-l)}\) from the \(N-l\) zero positions beyond the factors. Including \((-d)^k\) gives the coefficient in the second sum of (3). The resulting exponent tuple is \(\nu\) followed by zeros and \(k\) entries equal to \(-1\).

Fix this prefix \(\nu\) and write \(M=N-\ell(\nu)\). Let \(S_{p,k}\) be \(\mathcal S_N\) of \(G\) times the monomial with this prefix and tail \((1^p,0^{M-p-k},(-1)^k)\). Pair inversion in the last variable when \(k\ge1\). With its factor \((1-a/Y)(1-b/Y)/(1-Y^{-2})\), the paired exponent \(-1\) equals \(-ab\) times the paired exponent \(1\) plus \((a+b)\) times the paired exponent \(0\). In detail the paired expressions for exponents \(-1,1,0\) are \(-ab(Y+Y^{-1})+a+b\), \(Y+Y^{-1}-a-b\) and \(1-ab\), respectively. The other kernel factors are invariant under the last inversion.

The new zero crosses \(k-1\) negative exponents and contributes \((a+b)t^{k-1}S_{p,k-1}\). If the new one crosses all \(k-1\) negative exponents and all \(M-p-k\) zeros, it contributes \(-ab t^{M-p-1}S_{p+1,k-1}\). For a gap-two replacement after \(h\) negative exponents have been crossed, where \(0\le h\le k-2\), the two new zeros must cross \(k-2-h\) remaining negative exponents. The multiplier is \(-ab(t-1)t^{h+2(k-2-h)}\). Its sum is \(ab t^{k-2}(1-t^{k-1})\), giving the last term of (2). Thus \(S_{0,k}=\sum_{j=0}^k[s^j]F_{0,k}(s;t^M)S_{j,0}\), and \(S_{j,0}=C_\rho(B_2)\) with \(\rho=\nu\cup(1^j)\).

All lengths \(\ell(\rho)\) are at most \(l\), since \(j\le k\le l-\ell(\mu)\) and \(\ell(\nu)\le\ell(\mu)\). In (9), take \(u=t^{N-n+1}\). The factor \((t;t)_{N-l}b_\lambda/(1-t)^N\) is the common \((t;t)_{N-n}/(1-t)^N\) times \(A_\lambda\). The ratio of the two remaining auxiliary factors is
\[
 \frac{(ab;t)_{N-\ell(\rho)}}{(ab;t)_{N-l}}=\prod_{i=\ell(\rho)+1}^{l}(1-abTt^{-i}).
\]
Together these substitutions give (3) with the two ordinary polynomials in place of the lifts.

### Continuation in the rank parameter

Each fixed lifted polynomial is a polynomial in finitely many power sums with rational parameter coefficients. Evaluation on the reciprocal alphabet of \(N\) variables identifies \(p_i\) with \(\sum_{j=1}^N(Y_j^i+Y_j^{-i})\). This is an injective specialization on any fixed finite set \(p_1,\ldots,p_D\) for \(N\ge D\), since \(Y^i+Y^{-i}\) is monic of degree \(i\) in \(Y+Y^{-1}\), and the first \(D\) ordinary power sums are algebraically independent in at least \(D\) variables. A pole at \(q=0\) in a rational coefficient of the lift would give a nonzero lowest Laurent coefficient. It would survive specializing \(T=t^N\) and then the reciprocal alphabet at all sufficiently large \(N\). This contradicts Rains's ordinary specialization and Venkateswaran's regular \(q=0\) limit. The same argument applies when zeroing the boundaries of \(B_2\). [Rains, Definition 5 and Theorem 7.1](https://arxiv.org/pdf/math/0112035v4#page=43) · [Venkateswaran, §2](https://arxiv.org/pdf/1209.2933v2#page=3).

For each \(\lambda\) the ordinary coefficient identity has finitely many terms. Substitute the corresponding lifted functions on an abstract alphabet and clear rational parameter denominators. By injectivity, the difference vanishes as a polynomial in its power sums at all sufficiently large \(T=t^N\). With \(t\) indeterminate these values are distinct, so the difference is zero for indeterminate \(T\). Now take the reciprocal alphabet of the source and use the two-boundary identity to substitute \([P_\rho]D_{B_2}\) for \(A_\rho\widetilde K_\rho\). This proves (3). \(\square\)

### A finite operator formula with three boundaries

When \(d=0\), formula (3) also gives an evaluation without Hall–Littlewood coefficient extraction. Let \(\mathscr D_n(z)\) be the type-A Macdonald generating operator at \(q=0\) with sign convention
\[
 \mathscr D_n(z)f(x)=\sum_{I\subseteq\{1,\ldots,n\}}(-z)^{|I|}t^{\binom{|I|}{2}}
    \prod_{i\in I,j\notin I}\frac{tx_i-x_j}{x_i-x_j}\; f(x\text{ with }x_i=0\text{ for }i\in I).
\]
Its eigenvalue on \(P_\lambda\) is \((z;t)_{n-\ell(\lambda)}\). This is the specialization of \(\prod_i(1-z t^{n-i}q^{\lambda_i})\). For \(z=abTt^{-n}\), the three-boundary evaluation is
\[
 L_{(a,b,c,0)}=\mathscr D_n(z)^{-1}
        \left[\prod_i(1-cx_i)\,\mathscr D_n(z)D_{B_2}\right].         \tag{10}
\]
Indeed only \(\nu=\mu\), \(k=j=0\) survives in (3). The auxiliary product there is the ratio of the \(\mathscr D_n(z)\) eigenvalues for \(\mu\) and \(\lambda\), and the vertical Pieri rule identifies the remaining sum with multiplication by \(\prod_i(1-cx_i)\). For a finite formula for the inverse at generic parameters, let \(E\) be minus the coefficient of \(z\) in \(\mathscr D_n(z)\). On length \(n-m\) its eigenvalue is \([m]_t=(1-t^m)/(1-t)\). Consequently
\[
 \mathscr D_n(z)^{-1}=
   \sum_{m=0}^n\frac{1}{(z;t)_m}
     \prod_{j\ne m}\frac{E-[j]_t}{[m]_t-[j]_t},
\]
where \(0\le j\le n\). This operator acts on each homogeneous degree and hence on the formal series. [Macdonald, Ch. VI, §§3–4 and (6.24)(iv)](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf#page=326).

## 5. Proof of the discrepancy and the classification

For a formal alphabet \(A\) use \(\Omega(X;A)\) from Section 3 and write
\[
 J(X)=\frac{\beta_B(X)}{1-tX^2}\bigl(\Omega(X;A)-T\bigr).
\]
On an alphabet of reciprocal pairs, \(\Omega(X;A)=\prod_j H(tX,z_j)/H(X,z_j)\).

For the proposed determinant at spectral alphabet size \(n\), set the first \(n-1\) variables to zero by dividing its alternating numerator by the Vandermonde and taking a limit. The kernel is \(H(X,z)^{-1}-uH(tX,z)^{-1}\). Its coefficient of \(X^k\) is \((1-ut^k)\) times a monic polynomial of degree \(k\) in \(z\). The least distinct exponents on the shrinking rows are \(0,\ldots,n-2\). Dividing by their Vandermonde and performing triangular row operations produces \(W_{n-1}\) times rows \(1,z,\ldots,z^{n-2}\). The Vandermonde between the shrinking rows and \(X\) contributes \(X^{n-1}\). For a last row \(H(sX,z_j)^{-1}\), multiply every column by \(H(sX,z_j)\). Move the constant row to the top. The signs from this move and the leading coefficients \(-sX\) of the other rows cancel. The resulting determinant divided by the \(z\)-Vandermonde is \((sX)^{n-1}\). Including the column multipliers and the prefactors gives \(D_B(X,0,\ldots,0)=W_{n-1}J(X)\), since the second choice of last row has weight \(-ut^{n-1}=-T\). [Betea, Wheeler and Zinn-Justin, Eq. (66)](https://arxiv.org/pdf/1405.7035v1#page=32).

For the series use Hall–Littlewood stability. The surviving terms are the empty partition with weight \(W_n\), and single rows \((k)\), \(k\ge1\), with monomial \(X^k\) and weight \((1-t)W_{n-1}\). To compute their lifted coefficients begin at ordinary rank \(N\), with \(T=t^N\) and \(z_j=Y_j+Y_j^{-1}\). Using auxiliary parameters zero in the signed sum, fix its first signed spectral value \(h\in\{Y_1,Y_1^{-1},\ldots,Y_N,Y_N^{-1}\}\). The factors interacting with the other variables are invariant under their permutations and inversions. The all-zero tail sum is its normalization, by the rank-\((N-1)\) signed formula for the polynomial 1. Therefore
\[
 \sum_h h^k C_h =\begin{cases}(1-r^2E_4)K^{(N)}_{(1)} & k=1,\\
                               K^{(N)}_{(k)} & k\ge2,
                 \end{cases}
 \qquad
 C_h=\frac{\beta_B(1/h)}{1-h^{-2}}
     \prod_{Y_j\ \mathrm{outside\ the\ pair\ of}\ h}
         \frac{H(t/h,z_j)}{H(1/h,z_j)}.                              \tag{11}
\]
The factor for \(k=1\) is the \(m_1=1\) factor in the ordinary normalization. [Venkateswaran, Eqs. (1), (5)](https://arxiv.org/pdf/1209.2933v2#page=3).

The possible poles of \(J\) at \(tX^2=1\) cancel because \(H(tX,z)=tH(X,z)\) there and hence \(\Omega=t^N=T\). At \(X=1/h\), the simple-pole summand of \(J\) is \((1-t) C_h/(1-hX)\). This follows by multiplying by \(1-hX\) and evaluating there. The difference between \(J\) and the sum of these simple-pole terms is its polynomial part at infinity, of degree at most two. If \(p=p_1(A)\), the expansion there is
\[
 \Omega(X;A)=T^2\bigl(1+(1-t^{-1})p/X+O(X^{-2})\bigr),\qquad
 \frac{\beta_B(X)}{1-tX^2}=-\frac{E_4}{t}X^2+\frac{E_3}{t}X+O(1).
\]
The coefficients of \(X^2\) and \(X\) of the polynomial part are \(rE_4(1-T)\) and \(-rE_3(1-T)+r^2E_4(1-t)p\). Consequently (11) gives \((1-t)K^{(N)}_{(k)}=[X^k]J\) for \(k\ge3\), and gives \((1-t)K^{(N)}_{(2)}=[X^2]J-rE_4(1-T)\). For \(k=1\), use \([X]J=(1-t)p-(1-T)E_1\) to obtain
\[
 (1-t)K^{(N)}_{(1)}-[X]J=(1-T)\frac{rE_3-r^2E_4E_1}{1-r^2E_4}.
\]
The constant term of \(J\) is \(1-T\). Each of these equalities is coefficientwise polynomial in finitely many power sums and rational in \(T\). The continuation argument in Section 4 applies for each \(k\). Multiply by \(W_{n-1}\) and use \(W_{n-1}(1-T)=W_n\) to obtain (4).

If the full series agree under the stated hypotheses then their restrictions agree. The quadratic coefficient is regular whenever \(t\ne0\) and forces \(E_4=0\). The displayed linear denominator is then 1, so the linear coefficient forces \(E_3=0\). Over a field, \(E_4=0\) gives at least one zero boundary. With one boundary zero, \(E_3\) is the product of the other three. This gives at least two zero boundaries. Conversely the two-boundary theorem applies whenever at least two vanish. \(\square\)

At the parameters of Corollary 4, \(E_1=E_3=0\), \(E_4=t\), and \(r=-t^{n-1}\). Substitution into (4) gives the stated discrepancy. For Corollary 5, the constant term is unchanged by restriction to the one-variable line. Each original side is symmetric in \(x\), so its homogeneous linear part is a scalar times \(\sum_i x_i\). Formula (4) determines that scalar for the difference and the calculation of the constant term in the proof of Theorem 3 gives \(W_n\) on both sides. \(\square\)

## References

- Dan Betea, Michael Wheeler and Paul Zinn-Justin. *Refined Cauchy/Littlewood identities and six-vertex model partition functions II. Proofs and new conjectures*. J. Algebraic Combin. 42 (2015), 555–603. [DOI](https://doi.org/10.1007/s10801-015-0592-3), [arXiv:1405.7035v1](https://arxiv.org/abs/1405.7035v1).
- Ian G. Macdonald. *Symmetric Functions and Hall Polynomials*. 2nd ed., Clarendon Press, Oxford, 1995. [DOI](https://doi.org/10.1093/oso/9780198534891.001.0001).
- Eric M. Rains. *\(BC_n\)-symmetric polynomials*. Transform. Groups 10 (2005), 63–132. [arXiv:math/0112035v4](https://arxiv.org/abs/math/0112035v4).
- Vidya Venkateswaran. *Symmetric and nonsymmetric Hall–Littlewood polynomials of type \(BC\)*. [arXiv:1209.2933v2](https://arxiv.org/abs/1209.2933v2), 2013.
- Michael Wheeler and Paul Zinn-Justin. *Refined Cauchy/Littlewood identities and six-vertex model partition functions III. Deformed bosons*. Adv. Math. 299 (2016), 543–600. [arXiv:1508.02236v2](https://arxiv.org/abs/1508.02236v2).

- Tomás Correia. *The lifted Koornwinder Cauchy identity with arbitrary refinement and two boundary parameters*. Version 1.0, 9 December 2026. [DOI](https://doi.org/10.5281/zenodo.24995199).

## Appendix: Verification

The proofs address every rank and indeterminate refinement. The new replay made 1,040 exact comparisons of transfer coefficients, 96 comparisons of complete ordinary one-variable sums, 192 confluent determinant comparisons, 612 cross-checks of the transfer against the discrepancy at arbitrary rational refinement, and 16 full ordinary comparisons for the three-boundary operator. For the latter, rank-two partition classes are summed geometrically. The replay used Python 3.14.4 on an Intel Core i5-10400 in 79.36 seconds, with peak RSS 17,948 KiB. These checks sample the written proofs. Run `nice -n 10 /usr/bin/python3 -I -B code/check_boundary_transfer.py` and `sha256sum -c data/BOUNDARY-TRANSFER-SHA256SUMS` from the replay source directory. The carried-forward replays are `code/check66.py` and `code/check_two_boundary.py`.

OpenAI Codex (GPT-6) developed and wrote the arguments, implemented the exact checks and searched the primary literature. The earlier proof of Corollary 5 compared the one-box lift from Rains's Corollary 6.17 and Definition 5 with the normalized determinant in the source's Theorem 9. Independent AI review covered both carried-forward results. Gemini 4 Neon independently reviewed the new arguments and ran 119 exact checks using Rains’s Definition 5. The reviewer retained that implementation in its scratch workspace. Algebraic proofs with independent AI review and exact rational checks at selected inputs. Human specialist review and Lean formalization remain pending. Text and PDF are licensed CC BY 4.0, and replay code is licensed Apache-2.0. The author takes responsibility for the content as published.

### Carried forward

| Source | Theorem | Location |
| --- | --- | --- |
| 10.5281/zenodo.24995199 | Theorem 1 | Theorem 1, Section 3 proof, and `code/check_two_boundary.py` |
| Earlier degree-one calculation, 9 December 2026 | Theorem 1 | Corollary 5, Section 5 proof, and `code/check66.py` |
