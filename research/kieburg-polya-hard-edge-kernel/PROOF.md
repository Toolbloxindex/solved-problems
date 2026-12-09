# The hard-edge kernel limit for bulk-shifted weight-one Jacobi populations under Pólya congruence

Tomás Correia · Independent researcher · www.tomdco.com

## Abstract

We prove that the biorthogonal eigenvalue kernel of a Hermitian matrix transformed by congruence with an independent square complex multiplicative Pólya matrix converges locally uniformly wherever the second coordinate is nonzero. The Hermitian eigenvalues have the weight-one Jacobi law on the interval from minus one to one, shifted by any fixed interior point and then multiplied by the matrix size. The Pólya weights satisfy the Mellin-transform hypotheses of Kieburg’s hard-edge conjecture and converge in square-integral norm. The limit is Kieburg’s proposed formula in the convention that the imaginary part of the limiting Green function is nonnegative. A square-integral bound for the Jacobi kernel at complex arguments justifies passing the bulk sine-kernel limit through the finite product transform. The analytic proof has independent AI mathematical review.

## Introduction

A square complex matrix acting by congruence can produce eigenvalues near zero even when the input Hermitian matrix is observed on a much larger scale. Kieburg’s Theorem 3.2 gives the local kernel for a multiplicative Pólya factor and a shifted Gaussian unitary ensemble. His 2019 preprint, published in 2022, proposes in Conjecture 5.1 a formula for general Hermitian polynomial ensembles with a finite, nonzero limiting Green value at zero. Kieburg identifies the shifted Jacobi ensemble as a candidate immediately before the conjecture. The result below verifies the proposed formula for a family with bounded, non-Gaussian input spectra. [Kieburg, Theorem 3.2 and Conjecture 5.1](https://arxiv.org/abs/1909.04593v4)

**Theorem 1.** Fix $c\in(-1,1)$. Let $A_n$ be a unitarily invariant Hermitian matrix whose joint eigenvalue density on $[-1,1]^n$ is proportional to $\prod_{i<j}(u_i-u_j)^2$, and set $H_n=n(A_n-cI_n)$. Let $G_n$ be an independent square complex multiplicative Pólya matrix whose weight $\omega_n$ satisfies Kieburg’s Assumptions 2.2, including the Mellin convergence in Eq. (14) and the bounds (15)–(16). Suppose $\omega_n$ converges in $L^2(0,\infty)$ to a function $\omega$. Put $b=(1-c^2)^{-1/2}$. The finite correlation kernel $\widetilde K_n$ of $G_nH_nG_n^*$ given by Kieburg’s Eq. (61) with the orthogonal-polynomial input kernel converges locally uniformly on $\mathbb R\times(\mathbb R\setminus\{0\})$ to

$$
K(x,y)=\frac1{2\pi}\int_{-b}^{b} J_\omega^{(\infty)}(-ixt)K_\omega^{(\infty)}(yt)\,dt,
\tag{1}
$$

where $J_\omega^{(\infty)}$ and $K_\omega^{(\infty)}$ are the functions in Eqs. (19) and (26) of Kieburg’s paper, the latter evaluated by continuation to the real axis away from zero. The limiting Green value is $ib$ in the convention of Conjecture 5.1. Thus (1) is Eq. (130) for the stated inputs.

For example, the theorem applies when $G_n$ is standard square complex Ginibre, and when it is a product of any fixed positive number of independent standard square complex Ginibre matrices. The Jacobi shift $c$ is fixed independently of the size and can be any point in the interior of the limiting spectrum.

The finite kernel transform is due to Kieburg, and the Jacobi sine limit is due to Kuijlaars and Vanlessen. Lubinsky’s bulk reproducing-kernel estimates give related control at complex arguments. We give a direct Legendre bound and use it to control the nonlocal part of Kieburg’s product transform. The Fourier representation of the sine kernel then evaluates the limit. [Kieburg, Eq. (61)](https://arxiv.org/abs/1909.04593v4) · [Kuijlaars and Vanlessen, Theorem 1.1](https://arxiv.org/abs/math-ph/0204006) [Lubinsky, §2](https://doi.org/10.1007/s11854-008-0053-1)

## 2. Jacobi kernel bounds

Write $I_n=[-n(1+c),n(1-c)]$ and $P_k$ for the Legendre polynomial with $P_k(1)=1$. The orthonormal polynomials for Lebesgue measure on $I_n$ are

$$
p_{n,k}(u)=\sqrt{\frac{2k+1}{2n}}P_k(c+u/n),\qquad
L_n(u,v)=\mathbf1_{I_n}(v)\sum_{k=0}^{n-1}p_{n,k}(u)p_{n,k}(v).
\tag{2}
$$

Theorem 1.1(b) of Kuijlaars and Vanlessen, with the Jacobi parameters both zero and the modifying weight equal to one, gives local uniform convergence for real $u,v$ to

$$
S_b(u,v)=\frac{\sin(b(u-v))}{\pi(u-v)}
       =\frac1{2\pi}\int_{-b}^b e^{it(u-v)}\,dt.
\tag{3}
$$

The diagonal has value $b/\pi$. The scale in their theorem is $n$ times the equilibrium density at $c$, which is $b/\pi$, giving (3) in the coordinates of (2). [Kuijlaars and Vanlessen, Theorem 1.1(a)–(b)](https://arxiv.org/abs/math-ph/0204006)

For any $M<\infty$ there is $C_M<\infty$, allowed to depend on $c$, such that

$$
\sup_{|u|\le M,\ u\in\mathbb C}\sum_{k<n}|p_{n,k}(u)|^2\le C_M.
\tag{4}
$$

To prove this, use the integral of $(z+i\sqrt{1-z^2}\cos\theta)^k$ over $0\le\theta\le\pi$ divided by $\pi$ for $P_k(z)$, choosing the square root positive at $z=c$. The identity follows by summing the generating series inside the integral for small series parameter $q$, integrating the resulting geometric fraction to obtain $(1-2qz+q^2)^{-1/2}$, then comparing coefficients. For $z=c+u/n$, the base in the integrand differs from $c+i\sqrt{1-c^2}\cos\theta$ by at most $D_M/n$ on the whole interval for sufficiently large $n$. The modulus of the latter is $\sqrt{1-(1-c^2)\sin^2\theta}$. Hence the perturbed modulus is at most $1+D_M/n-\tfrac12(1-c^2)\sin^2\theta$. Its $k$th power is bounded by $e^{D_M}\exp[-\kappa k\sin^2\theta]$ with a constant $\kappa>0$ depending on $c,M$, since $k<n$. Using $\sin\theta\ge 2\min(\theta,\pi-\theta)/\pi$ gives $|P_k(c+u/n)|\le C'_M/\sqrt{k+1}$. The normalization in (2) now gives (4), after enlarging the constant for the finitely many remaining sizes.

By orthonormality the left side in (4), before the supremum, is $\|L_n(u,\cdot)\|_{L^2(\mathbb R)}^2$. The convergence in (3) also holds locally uniformly for complex $u$ and real $v$. Indeed, (4) and Cauchy–Schwarz give boundedness on compact sets in these two arguments. For any convergent sequence $v_n\to v$ in a real compact set, the functions $L_n(\cdot,v_n)$ are entire and locally bounded, so any subsequence has a locally uniformly convergent subsequence. Its limit on the real axis is $S_b(\cdot,v)$ by (3). The identity theorem fixes its values on the complex plane. This gives the asserted uniformity by compactness. Finally, $\|S_b(u,\cdot)\|_2$ is bounded on compact complex $u$ by the Fourier representation (3) and Plancherel’s theorem.

## 3. Passing to the product kernel

Use the Mellin transform $m_n(s)=\int_0^\infty t^{s-1}\omega_n(t)\,dt$. Write $m_\infty$ for its pointwise limit from Assumptions 2.2 and $\chi_n(z)=\sum_{j=0}^{n-1}z^j/m_n(j+1)$. We use the circle $|z|=1/2$ and write $\chi(z)=\sum_{j\ge0}z^j/m_\infty(j+1)$ there. The bound (15) gives a summable geometric majorant on this circle, so the coefficientwise convergence gives uniform convergence there. The choice of radius leaves the finite coefficient extraction unchanged.

In Eq. (61), change variables from the positive integration variable $a$ to $v=y/a$. This gives

$$
\widetilde K_n(x,y)=\frac1{2\pi i}\oint_{|z|=1/2}
 \frac{\chi_n(z)}z\int_{\mathbb R} L_n(x/z,v) F_{n,y}(v)\,dv\,dz,
\quad
F_{n,y}(v)=\mathbf1_{yv>0}\frac{\omega_n(y/v)}{|v|}.
\tag{5}
$$

The circle is counterclockwise. Let $F_y$ denote the same expression with $\omega$ in place of $\omega_n$. The change of variables gives $\|F_{n,y}-F_y\|_2=|y|^{-1/2}\|\omega_n-\omega\|_2$. Therefore, on compact sets of $x,y$ with $y\ne0$, one can replace $F_{n,y}$ by $F_y$ in the limit, using (4). For $0<\delta\le |y|\le B$,

$$
\|F_y\mathbf1_{|v|>R}\|_2^2
=\frac1{|y|}\int_0^{|y|/R}|\omega(a)|^2\,da
\le\delta^{-1}\int_0^{B/R}|\omega(a)|^2\,da\ \longrightarrow\ 0.
\tag{6}
$$

By Cauchy–Schwarz and (4), the integral over this tail is uniformly small. The corresponding limiting tail is controlled by the bound on $\|S_b(u,\cdot)\|_2$. On $[-R,R]$, local uniform convergence of $L_n$ to $S_b$ and Cauchy–Schwarz give convergence of the integrals, uniformly on the same compact sets. Thus (5) tends to the expression with $S_b,F_y,\chi$ in place of $L_n,F_{n,y},\chi_n$.

For the Fourier convention $\widehat f(t)=\int_{\mathbb R} e^{-itv}f(v)\,dv$, the inner integral tends to $(2\pi)^{-1}\int_{-b}^b e^{itx/z}\widehat F_y(t)\,dt$ by (3) and Plancherel. To calculate $\widehat F_y$, first multiply $F_y(v)$ by $e^{-\epsilon |v|}$. Changing variables back to $a$ gives its Fourier transform as

$$
\int_0^\infty \omega(a)e^{-i(yt-i\epsilon|y|)/a}\frac{da}a .
$$

For any fixed $\zeta$ in the lower half-plane, the function $a\mapsto e^{-i\zeta/a}/a$ is square-integrable. Thus the same expression with $\omega_n$ tends to the integral with $\omega$ by Cauchy–Schwarz. This identifies the integral with $K_\omega^{(\infty)}(\zeta)$ in (25)–(26) of Kieburg. As $\epsilon\downarrow0$, the Fourier transforms converge in $L^2(\mathbb R)$ by Plancherel, and at each $t\ne0$ the expression tends to the continued value $K_\omega^{(\infty)}(yt)$ by Lemma 2.5. The latter is therefore a representative of $\widehat F_y$. The value at $t=0$ has no effect on the integral. The remaining integrals over the circle and $[-b,b]$ can be exchanged because $\widehat F_y$ is square-integrable and $e^{itx/z}\chi(z)$ is bounded there. The circle integral of $\chi(z)e^{itx/z}/z$ divided by $2\pi i$ is $\sum_{j\ge0}(itx)^j/(j!m_\infty(j+1))=J_\omega^{(\infty)}(-ixt)$, as in Eq. (19). This proves (1). [Kieburg, Assumptions 2.2, Lemma 2.5 and Eqs. (17)–(19), (25)–(26), (61)](https://arxiv.org/abs/1909.04593v4)

## 4. The Green value and Gaussian examples

Part (a) of Kuijlaars and Vanlessen’s Theorem 1.1 gives convergence of the mean empirical measure of $A_n$ to the arcsine probability measure $du/(\pi\sqrt{1-u^2})$. Local uniform convergence in the interior identifies the limit there, and its mass is already one. The empirical measures themselves converge almost surely. For a Lipschitz function $f$ on $[-1,1]$, the projection determinantal variance identity bounds the variance of $\sum f(u_i)$ by

$$
\frac{\operatorname{Lip}(f)^2}{2}\iint_{[-1,1]^2}
 |(u-v)Q_n(u,v)|^2\,du\,dv,
$$

where $Q_n$ is the Legendre projection kernel on $[-1,1]$. The Christoffel–Darboux identity evaluates the integral as twice the square of the recurrence coefficient linking degrees $n-1,n$. This coefficient is at most one because it is a matrix entry of multiplication by $u$ on $L^2[-1,1]$. The variances of the empirical averages are therefore summable. Chebyshev’s inequality, Borel–Cantelli and a countable dense family of Lipschitz functions prove weak convergence almost surely.

The limiting law of $H_n/n$ is the arcsine measure translated by $-c$. Its resolvent with denominator $z-u$ is $((z+c)^2-1)^{-1/2}$, with the branch asymptotic to $1/z$ at infinity. This follows by putting $u+c=\cos\theta$ in the arcsine integral and evaluating the resulting integral, first for $z+c>1$. The boundary with nonnegative imaginary part at zero is $ib$. Therefore the sine term in Eq. (130) has frequency interval $[-b,b]$ and its first term vanishes. For the latter, Eq. (52) and Remark 2.9 show that the factor $|\operatorname{Re}G|$ times the rescaled squared-singular-value kernel tends to zero as $|\operatorname{Re}G|\downarrow0$ for fixed nonzero second argument. Indeed, after rescaling the integral in (52), the continuous $J_\omega^{(\infty)}$ factor is bounded and the integral of $|J_{\widetilde\omega}^{(\infty)}|$ over a shrinking interval tends to zero. This also applies if the first argument is negative, using the entire continuation in the first variable supplied by the series in Eq. (19). [Kuijlaars and Vanlessen, Eqs. (1.6)–(1.7)](https://arxiv.org/abs/math-ph/0204006) · [Kieburg, Eqs. (7), (52), (77), (130) and Remark 2.9](https://arxiv.org/abs/1909.04593v4)

For one Ginibre matrix the weight is $e^{-t}$ for $t>0$. For a product of $r$ independent square Ginibre matrices with $r$ fixed, Corollary 2.6(2) of Förster, Kieburg and Kösters gives the $r$-fold Mellin convolution of this weight. Its transform is $\Gamma(s)^r$. This is independent of size and holomorphic on the slit domain in Assumptions 2.2. The reciprocal is bounded on $[1,\infty)$ by continuity, positivity and Stirling growth, and the transform is bounded on each ray in (16) by continuity and sectorial Stirling decay. The weights are smooth on the positive half-line. The Mellin convolution of a square-integrable function $f$ with a weight $g$ has $L^2$ norm at most $\|f\|_2\int_0^\infty |g(t)|t^{-1/2}\,dt$, by Minkowski’s inequality and dilation. Iterating with $g(t)=e^{-t}$ proves the required square integrability. This verifies the Gaussian examples for every fixed $r$. [Kieburg, Eq. (80)](https://arxiv.org/abs/1909.04593v4) · [Förster, Kieburg and Kösters, Corollary 2.6(2)](https://arxiv.org/abs/1710.08794v4)

## Acknowledgements

We credit Mario Kieburg for the finite product transform and the conjecture, Arno Kuijlaars and Maarten Vanlessen for the Jacobi input limit, and Yanik-Pascal Förster, Mario Kieburg and Holger Kösters for the convolution law. The numerical diagnostics use NumPy.

## Verification

Theorem 1 is an analytic proof with the external inputs cited at their use. The formulas use the nonnegative imaginary part stipulated in Conjecture 5.1. With the denominator $z-u$ printed in Eq. (7), approaching from the upper half-plane gives the conjugate boundary value. The coefficient used here is $\pi$ times the limiting density, as in Eq. (77). The result uses the kernel formula of Eq. (130) with this choice and the functions from Eqs. (19) and (26).

For the first numerical replay from the unpacked replay archive, run `OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 nice -n 10 python3 -IB code/shifted_jacobi_check.py`. Python 3.14.4 and NumPy 2.3.5 were used. The output contains 32 comparisons at sizes 16, 32, 64 and 128, at shifts zero and $3/5$. The paired finite quadratures agree to the printed precision. The limiting quadratures differ by less than $2.0\times10^{-10}$. At size 128 the largest discrepancy from the limiting calculation among the eight tested pairs is below $6\times10^{-4}$. The output file `data/shifted-jacobi-check.csv` has SHA-256 `51621a17b630437ce1beb93f4e1a425fa39450a610c02d75b08dfb332245d6a5`. These are floating-point diagnostics.

The independent program uses discrete contour averaging and composite quadrature for the finite kernel, and a real-space sine integral for the limit. It checks seven cases with one or two Ginibre factors, including a shift of 0.93. At size 192 the largest finite-to-limit difference is 0.002173. Increasing the finite quadrature order changes these values by at most $1.0\times 10^{-15}$. Varying the reference cutoff and quadrature order changes the limiting estimates by at most $7.91\times 10^{-6}$. An additional diagnostic compares the complex-argument Legendre projection norm with its sine-kernel limit. Rerun with `OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 nice -n 10 python3 -IB redteam-2/check.py`. The output SHA-256 is `7412cd450f247ebdcf584eaa7a73a31c7314e5674e555f42467c2df88c349fc6`. The proof is independent of both numerical programs.

Analytic proof with independent AI mathematical review and floating-point diagnostics. Human specialist review and Lean kernel verification remain pending. The theorem covers each fixed interior shift of a weight-one Jacobi population and each stated Pólya weight sequence. Other input populations, endpoint shifts and convergence at zero in the second coordinate are outside the theorem.

OpenAI Codex (GPT-6, session variant undisclosed, 9 December 2026) developed and drafted the proof and wrote the numerical replay. A separate OpenAI Codex session independently reviewed the argument and wrote an independent numerical check. OpenAI Codex prepared this edition. The author takes responsibility for the content as published.

## References

- Yanik-Pascal Förster, Mario Kieburg and Holger Kösters. *Polynomial ensembles and Pólya frequency functions*. Journal of Theoretical Probability **34** (2021), 1917–1950. [Journal](https://doi.org/10.1007/s10959-020-01030-z) · [arXiv:1710.08794v4](https://arxiv.org/abs/1710.08794v4)
- Mario Kieburg. *Hard edge statistics of products of Pólya ensembles and shifted GUE’s*. Journal of Approximation Theory **276** (2022), 105704. [Journal](https://doi.org/10.1016/j.jat.2022.105704) · [arXiv:1909.04593v4](https://arxiv.org/abs/1909.04593v4)
- Arno B. J. Kuijlaars and Maarten Vanlessen. *Universality for eigenvalue correlations from the modified Jacobi unitary ensemble*. International Mathematics Research Notices **2002** (2002), 1575–1600. [Journal](https://doi.org/10.1155/S1073792802203116) · [arXiv:math-ph/0204006v1](https://arxiv.org/abs/math-ph/0204006v1)
- Doron S. Lubinsky. *Universality limits in the bulk for arbitrary measures on compact sets*. Journal d’Analyse Mathématique **106** (2008), 373–394. [§2](https://doi.org/10.1007/s11854-008-0053-1)
