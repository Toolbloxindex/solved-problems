# Earlier formulas and independent checks

## The earlier determinant gives the exact series

The occurrence sets of a chronological word form a standard set-valued tableau. Translate the columns of the printed $r$-row strip by $r+1$ to obtain the skew shape $\lambda/\mu$ with $`\lambda_i=r+2-i`$ and $`\mu_i=r-i`$. Each strict comparison is an adjacent row or column comparison, and all entries across two such cells are strictly separated. This is therefore the standard filling counted by the squarefree part of the skew Grothendieck polynomial with parameter $\beta=1$. Chan and Pflueger's Schur expansion gives another exact formula for the same squarefree coefficients. [Buch, 2000 preprint](https://arxiv.org/abs/math/0004137) · [Matsumura, 13 January 2017, §4 and Theorem 4.7](https://arxiv.org/pdf/1701.03561) · [Chan and Pflueger, 26 September 2019, Theorem 1.1](https://arxiv.org/abs/1909.12833)

Put $`x_1=\cdots=x_M=t/M`$ and all remaining variables zero. At any fixed degree $m$, the squarefree monomials give the desired count times $`\binom{M}{m}(t/M)^m`$. Terms with repeated labels involve at most $m-1$ distinct values and vanish in the limit, since there are only finitely many filling patterns with those labels in fixed degree and shape. The specialized skew polynomial thus tends coefficientwise to $`F_{2r}(t)=t^{2r}H_{2r}(t)`$.

With constant flags $1$ and $M$, the single-row Laurent kernel in Matsumura's theorem specializes at infinity to $`e^{(1+q)t}/(1+q^{-1})`$. The binomial convolution contributes $`(1+q^{-1})^{i-j}`$ to entry $(i,j)$, whose coefficient index is $`\lambda_i-\mu_j-i+j=2+2(j-i)`$. In particular the determinant is upper Hessenberg with constant subdiagonal $e^t$. For $`j-i=\ell-1\ge0`$ the entry is
$$
b_\ell(t)=[q^{2\ell}](1+q^{-1})^{-\ell}e^{(1+q)t}.
$$
Coefficient extraction is at infinity separately in every degree of $t$. Introduce $`b_0=e^t`$. Expansion along the first row gives, with $`F_0=1`$,
$$
F_{2r}=\sum_{\ell=1}^r(-1)^{\ell-1}e^{(\ell-1)t}b_\ell F_{2r-2\ell}.
$$
Indeed the minor for the first-row entry in column $\ell$ has a triangular block of size $\ell-1$ on its diagonal whose diagonal entries are $e^t$. The remaining block is the original determinant of size $r-\ell$. Therefore
$$
\left(\sum_{r\ge0}z^{2r}F_{2r}(t)\right)^{-1}
=e^{-t}\sum_{\ell\ge0}(-z^2e^t)^\ell b_\ell(t).
\tag{8}
$$
Express $`b_\ell`$ as the coefficient of $q^{-1}$ in $`e^{(1+q)t}q^{-\ell-1}(1+q)^{-\ell}`$. This Laurent coefficient, taken degree by degree in $t$, is invariant under the shift $q=p-1/2$. Expand the resulting rational factor $`(p+1/2)/(p^2-1/4)^{\ell+1}`$ to obtain
$$
b_\ell=e^{t/2}\sum_{j\ge\ell}\binom j\ell4^{\ell-j}
\left(\frac{t^{2j}}{(2j)!}+\frac{t^{2j+1}}{2(2j+1)!}\right).
$$
Substitution in (8) and the binomial theorem turn the inner sum into $`(1/4-z^2e^t)^j`$. The cosine and sine expansions give the denominator in (1) after $w=t^2z^2$. In particular the same generating function follows from the earlier determinant. The bounded-excess relative equivalent is the additional claim.

## Alternating ordered partitions and ordinary fences

In the geometric path order, the nonempty occurrence sets form exactly an alternating ordered partition in the sense of Luoto's Section 4. The comparison between two consecutive blocks applies to every pair of their elements, starting with a descent from the first block to the second. The length $m$ counts the labels and $d$ counts blocks. Luoto uses these partitions to define bases of quasisymmetric functions and expands $P$-partition series using their types. Comparing that section identifies the same class of objects. The type decomposition does not give the bounded-excess estimate. Sagan's generalized Euler numbers sum over block sizes divisible by a fixed integer, with signs and without these all-pairs inequalities. Their alternating permutations arise after cancellation. For example, on four labels with two blocks of size two this strip requires the ordered pair $(\{3,4\},\{1,2\})$, while all six ordered pairs enter Sagan's signed sum before cancellation. [Luoto, 6 April 2007, Section 4](https://arxiv.org/pdf/0704.0836) · [Sagan, 13 January 2025, Theorem 3.1](https://arxiv.org/html/2501.07692v1)

Lam and Pylyavskyy's 2007 framework gives arbitrary-poset exact coefficients after expanding consecutive equal-letter runs of their linear multiextensions. Krattenthaler's 2025 refinement is for diagrams with two rows. In the family here each row has two cells and the row count grows. Shimazaki's September 2026 Corollary 5.4 gives a skew minimum-tableau fibre formula whose squarefree part also yields exact counts. Kahane and Huang's independent 2026 fence preprints use weakly order-preserving maps into a finite ordered alphabet and study their order polynomials. Their objects allow equal comparable values and assign one value per cell. [Lam and Pylyavskyy, 15 May 2007, §5](https://arxiv.org/abs/0705.2189) · [Krattenthaler, 15 January 2025](https://arxiv.org/abs/2501.09208) · [Shimazaki, 10 September 2026](https://arxiv.org/html/2609.11233v2#S5.Thmcorollary4) · [Kahane, 13 July 2026](https://arxiv.org/abs/2607.11225) · [Huang, 24 July 2026](https://arxiv.org/abs/2607.22767)

At zero tilt, the path integrals and transfer operator belong to the classical theory of alternating permutations. Elkies' operator with kernel $`\mathbf1_{x+y\le1}`$ and Baryshnikov and Romik's diagonal-strip method give the ordinary count and its spectral behavior. Their ordinary fillings use one label per cell. The older shifted-strip recurrence cited by Dal Zovo concerns the placement with increasing row starts. Sun's two-cell rows give one ordinary filling at every height, while the literal printed strip already has five at height two. [Elkies, 2001 preprint](https://arxiv.org/abs/math/0101168) · [Baryshnikov and Romik, 4 September 2007](https://arxiv.org/abs/0709.0498) · [Sun, 24 June 2015, §1](https://arxiv.org/pdf/1506.07256) · [Vera-López et al., 2017](https://doi.org/10.1016/j.laa.2017.05.027) · [Brian T. Chan, 15 March 2018](https://arxiv.org/abs/1803.05594)

## An eigenfunction check of the pole coefficient

Put $v(x)=e^{tx/2}$ and use the symmetric integral operator
$$
(T_t b)(x)=\int_0^{1-x}e^{t(x+y)/2}b(y)\,dy .
$$
Equation (4) gives $`H_d(t)=\langle v,T_t^{d-1}v\rangle`$ for $d\ge1$. The corresponding positive eigenfunction is $\phi(x)=\sin(k(1-x))$, without an additional exponential weight. Indeed direct integration, using $k\cos k=-a\sin k$, gives $`T_t\phi=e^a\sin k\,\phi/k=\lambda(t)\phi`$. The kernel of $`T_t^2`$ is strictly positive for almost every $(x,y)$, since the common integration interval has length $\min(1-x,1-y)>0$. In the variational principle for the compact positive self-adjoint operator $`T_t^2`$, a sign-changing leading eigenvector would strictly increase its quadratic form on passage to its absolute value. A leading eigenvector of $`T_t^2`$ therefore has a fixed sign and has nonzero inner product with $\phi$. Self-adjointness then puts $\phi$ in the leading eigenspace. Any other vector in that eigenspace orthogonal to $\phi$ would change sign. Thus $\lambda$ is simple and strictly dominant in modulus for $`T_t`$.

The prefactor from the leading spectral term is $`\langle v,\phi\rangle^2/(\lambda\|\phi\|_2^2)`$. Evaluating the eigenvalue equation at $x=0$ gives $`\langle v,\phi\rangle=\lambda\sin k`$. Also,
$$
\|\phi\|_2^2=\frac12-\frac{\sin(2k)}{4k}
=\frac{k^2+a^2+a}{2(k^2+a^2)} .
$$
The resulting prefactor is exactly (2). The factor $1/\lambda$ accounts for the $d-1$ edges. Omitting it already changes the $s=0$ leading constant from $4/\pi$ to $8/\pi^2$.
