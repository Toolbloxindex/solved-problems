# Terminating expected-signature cumulants have PBW degree at most two

Tomás Correia · Independent researcher · www.tomdco.com  
8 December 2026 · Version 2.0

## Abstract

Let X be a coefficientwise integrable random grouplike tensor series over a finite-dimensional real vector space. If the full tensor logarithm of its expectation is a polynomial, its Poincaré–Birkhoff–Witt degree is at most two. This proves Conjecture 1 of Chevyrev, Friz and Ravot Licheri. The proof uses groups of tensor sites at different scales to give Lie factors of all tensor degrees the same complex phase. The written proof received independent AI review. Human expert review and Lean kernel verification are pending.

## 1. Introduction

Marcinkiewicz proved that a polynomial cumulant-generating function of a real random variable has degree at most two. Chevyrev, Friz and Ravot Licheri asked for the corresponding statement for full expected signatures. In their setting the polynomial is an element of a free associative algebra, and degree counts Lie factors in the Poincaré–Birkhoff–Witt (PBW) filtration. They established the conclusion under criteria concerning abelian projections, leading weighted powers of one Lie polynomial, and the lowest nonzero weighted components. The first edition proved the conclusion for full cumulants of tensor degree at most five and restricted the Lie factors of the highest tensor component in arbitrary degree. [Marcinkiewicz, Théorème 2](https://link.springer.com/article/10.1007/BF01210677), [Chevyrev, Friz and Ravot Licheri, Conjecture 1 and Theorems 3.5, 4.1 and 5.4](https://arxiv.org/pdf/2612.06570v1#page=2), [Correia, Theorem 1](https://doi.org/10.5281/zenodo.24972507).

**Theorem 1.** Let $V$ be a finite-dimensional real vector space, let $L(V)\subset T(V)$ be the free Lie algebra, and let $X$ be a random grouplike element of $T((V))=\prod_{j\ge0}V^{\otimes j}$ with coefficientwise expectation in every degree. If

$$A=\log_\otimes\mathbb E[X]\in T(V),$$

then $A\in L(V)+L(V)L(V)$, where $L(V)L(V)$ denotes the linear span of products of two Lie polynomials.

**Proposition 2 (Top-component Lie-factor restriction).** Under the hypotheses of Theorem 1, suppose $A$ has tensor degree $D\ge3$. Then the symmetrized PBW decomposition of its highest tensor component $A_D$ contains no factor from $L_1=V$. In particular the $V\otimes L_{D-1}$ part of its PBW degree-two symbol is zero.

Chevyrev, Friz and Ravot Licheri's second-moment representation gives a spectral comparison under every matrix evaluation. We assign a group of sites to each tensor degree of Lie factor and choose the group phases so that all Lie degrees contribute the same phase to the highest PBW symbol. A trace against a positive eigenmatrix then bounds the second moment by the same Hermitian polynomial that controls the first moment. A choice of phase rules out PBW degree greater than two. For Proposition 2, imaginary scalar translations leave the second-moment operator fixed. A cycle matrix evaluation detects a nonzero shift coefficient, which would violate the spectral comparison. [Chevyrev, Friz and Ravot Licheri, Lemma 4.2 and equations (4.1)–(4.8)](https://arxiv.org/pdf/2612.06570v1#page=26).

## 2. A matrix comparison

Use the tensor Hopf algebra with primitive generators $V$. Thus a grouplike element has constant component $1$ and coproduct $X\otimes X$. For a matrix or a linear map on a finite-dimensional complex space, let $s$ denote the largest real part of its eigenvalues. If $N:V\to M_m(\mathbb C)$ is real-linear, write $N$ also for its algebra extension and define an algebra evaluation $D_N$ on the generators by

$$D_N(v)T=N(v)T+TN(v)^*,\qquad T\in M_m(\mathbb C).$$

For every $l\in L(V)$ the formula holds with $N(l)$, since $l$ is primitive. We will use

$$2s(N(A))\le s(D_N(A)),\qquad D_N(A)T=s(D_N(A))T
   \quad\text{for some }T\ge0,\ \operatorname{tr}T=1.\tag{1}$$

To justify evaluating the full series, fix a word basis and use the sum of absolute coefficients $\|\cdot\|_1$ on each tensor degree. Write $M=\mathbb E[X]=\exp_\otimes A$ and $q=\dim V$. The case $q=0$ is immediate. The weighted sum $\sum_a b^a\|M_a\|_1$ is finite for every $b>0$, by submultiplicativity of the weighted sum and the exponential series for the polynomial $A$. If $w$ has length $a$, the shuffle identity for grouplike elements gives $X_w^2=\langle X,w\shuffle w\rangle$. Each multiplicity in this shuffle is at most $4^a$. Taking expectations and summing the resulting bounds on $\|X_w\|_{L^2}$ gives

$$\big\|\|X_a\|_1\big\|_{L^2}\le (2q)^a\|M_{2a}\|_1^{1/2}.$$

Consequently $\sum_a c^a\big\|\|X_a\|_1\big\|_{L^2}<\infty$ for every $c>0$, by choosing $b>2qc$. This gives absolute evaluation almost surely and convergence in $L^2$ for both $N$ and $D_N$. The coproduct, followed by left multiplication by $N$ on the first factor and right multiplication by its adjoint on the second, gives $D_N(X)T=N(X)TN(X)^*$. The series are absolutely convergent at these evaluations, so expectation gives

$$\mathbb E[N(X)]=e^{N(A)},\qquad \mathbb E[N(X)TN(X)^*]=e^{D_N(A)}T.\tag{2}$$

If $Y$ is the product of $r$ independent copies of $N(X)$, then $\mathbb E[Y]=e^{rN(A)}$ and $\mathbb E[YY^*]=e^{rD_N(A)}I$. Jensen's inequality for the Frobenius norm gives

$$e^{2rs(N(A))}\le \|\mathbb E[Y]\|_F^2
 \le\mathbb E\|Y\|_F^2=\operatorname{tr}(e^{rD_N(A)}I)
 \le m\|e^{rD_N(A)}\|_{F\to F}.$$

For fixed $N$, take logarithms, divide by $r$ and let $r$ tend to infinity. The Jordan form gives the first assertion of (1).

For the eigenmatrix assertion let $B(t)=D_{tN}(A)$ for real $t$. This is a polynomial matrix with $B(0)=0$ and conjugation-symmetric spectrum, since $B(t)$ preserves Hermitian matrices. By (2), $e^{B(t)}$ preserves the positive semidefinite cone. Such a map $F$ has a trace-one positive semidefinite eigenmatrix at its spectral radius. Indeed, apply Brouwer's fixed-point theorem to the trace normalization of $F_\epsilon(S)=F(S)+\epsilon\operatorname{tr}(S)I$ on the positive trace-one slice. The resulting eigenmatrix is positive definite. Every Hermitian matrix is bounded in Hermitian order between two scalar multiples of that eigenmatrix, so iterating $F_\epsilon$ bounds its spectral radius by the eigenvalue. Letting $\epsilon\downarrow0$ and using compactness proves the assertion for $F$.

For any integer $b\ne0$, the determinant of $B(t)\otimes I-I\otimes B(t)-4\pi i b I$ is a nonzero polynomial in $t$, as its value at zero is nonzero. Outside a countable set, $B(t)$ therefore has no eigenvalue whose imaginary part is a nonzero multiple of $2\pi$. Otherwise the eigenvalue and its conjugate would have difference $4\pi i b$. For such $t$, the only possible eigenvalue of $B(t)$ exponentiating to $e^{s(B(t))}$ is $s(B(t))$ itself. Factoring $e^z-e^{s(B(t))}$ at its simple zero shows on that generalized eigenspace that the eigenvectors of $e^{B(t)}$ for $e^{s(B(t))}$ are eigenvectors of $B(t)$ for $s(B(t))$. Take such $t$ tending to $1$, then take a convergent subsequence of positive trace-one eigenmatrices. This proves the second assertion of (1).

## 3. Tensor powers with different scales

Write $L_j$ for the Lie polynomials of tensor degree $j$. Suppose $A$ has PBW degree $k>2$ and tensor degree $D$. Choose a basis $\{l_a\}$ of $\bigoplus_{j=1}^D L_j$ with each $l_a$ in $L_{j_a}$. The symmetrized PBW isomorphism writes $A$ uniquely as a sum of symmetrizations of monomials in the $l_a$. Each monomial contributing to $A$ has $\sum j_a\le D$ by tensor homogeneity. Among the monomials with $k$ factors take those with the largest sum $b=\sum j_a^2$, counted with multiplicity. Their sum in the commutative variables $x_a$ is a nonzero homogeneous polynomial $Q$ of degree $k$.

There is a fixed skew-Hermitian evaluation $K:V\to M_h(\mathbb C)$ such that $H_a=K(l_a)/i$ are linearly independent and traceless. To see separation, take a nonzero coefficient at a word of maximal length in any nonzero Lie polynomial. Assign each letter the sum of forward matrix units on the edges of a path marked by that letter in the chosen word. The entry joining the path endpoints gives the chosen coefficient. Replacing these complex generator matrices by skew-Hermitian ones can preserve nonvanishing, since the skew-Hermitian matrices have a real basis that is a complex basis of $M_h(\mathbb C)$ in each size. A complex polynomial in these coordinates which vanishes for all real tuples vanishes identically. Taking finitely many block sums of separating evaluations makes the joint kernel on the finite-dimensional Lie subspace zero. Add a one-dimensional block with generator evaluation $v\mapsto-\operatorname{tr}K(v)$ to make all generator matrices traceless. Commutators already have trace zero.

For a density matrix $\rho$ on $\mathbb C^h$ set $x_a(\rho)=\operatorname{tr}(\rho H_a)$. These vectors contain a neighborhood of the origin, because the traceless Hermitian $H_a$ are independent and one may perturb $I/h$ by any sufficiently small traceless Hermitian matrix. Choose $\rho$ with $Q(x(\rho))\ne0$ and keep it fixed.

Set $C=D^2+1$. For integers $n\ge2$, take $D$ groups of tensor sites, with $m_r=n^{C-r^2}$ sites in group $r$. Use a copy of $\mathbb C^h$ at each site. A superscript $(r,u)$ indicates matrix action at the $u$-th site of group $r$ and identity on all other sites. For a real angle $\phi$, evaluate the generators by

$$N_n(v)=\sum_{r=1}^{D} n^{2r}e^{i\phi/r}\sum_{u=1}^{m_r}K(v)^{(r,u)}.$$

Matrices on different sites commute. It follows for $l_a\in L_j$ that the action at group $r$ in $N_n(l_a)$ has scalar multiplier $n^{2rj}e^{ij\phi/r}$ on the sum of the $K(l_a)^{(r,u)}$. In terms of averages the power of $n$ is

$$ C-r^2+2rj=C+j^2-(r-j)^2.$$

Group $j$ alone attains the largest exponent. Define the Hermitian matrix $G_{a,n}=m_j^{-1}\sum_{u=1}^{m_j}H_a^{(j,u)}$ for $j=j_a$. Uniformly in $n$ the $G_{a,n}$ have bounded norm and pairwise commutators of norm $O(n^{-1})$. Indeed, commutation is exact between groups, and only equal-site terms contribute in the same group, where $m_j\ge n$. Thus in operator norm

$$ n^{-(C+j_a^2)} N_n(l_a)= i e^{i\phi}G_{a,n}+O(n^{-1}).\tag{3}$$

Let $u_n=n^{kC+b}$ and let $J_n$ be the symmetrized evaluation of $Q$ at the $G_{a,n}$. Then $J_n$ is Hermitian and its norm is bounded independently of $n$. In any PBW monomial with $p<k$, the maximal exponent from (3) is bounded by $pC+D^2<kC$. Monomials with $k$ factors and smaller sum of squares lose at least one power of $n$. Therefore

$$ u_n^{-1}N_n(A)=(ie^{i\phi})^k J_n+O(n^{-1}).\tag{4}$$

The matrices $J_n$ are independent of $\phi$. In the product state with density $\rho$ at every site, their expectation tends to $Q(x(\rho))$. In each average product the fraction of site assignments in which two factors use the same site is $O(n^{-1})$. Every other term factors into the one-site expectations. In particular the norm of $J_n$ is bounded away from zero for all sufficiently large $n$.

## 4. Spectral comparison at the leading scale

Let $\lambda_{\max}$ denote the largest eigenvalue of a Hermitian matrix, and put $a_\phi=\Re\big((ie^{i\phi})^k\big)$. From (4) we claim

$$u_n^{-1}s(N_n(A))\ge \lambda_{\max}(a_\phi J_n)-o(1).\tag{5}$$

To control the increasing dimension, consider the matrix algebra of operators invariant under conjugation by permutations of the sites within each group. It is closed under adjoints and contains (4). In tensor products of a one-site matrix basis, the orbit sums in each group are indexed by counts of the $h^2$ basis elements. The algebra therefore has dimension at most $\prod_{r=1}^{D}\binom{m_r+h^2-1}{h^2-1}$, a polynomial bound in $n$. Start with an extremal unit eigenvector of $J_n$ achieving $\lambda_{\max}(a_\phi J_n)$. The span of its images under the invariant algebra is a reducing subspace for the algebra and has dimension at most this bound.

On an $r$-dimensional reducing subspace, a Hermitian $J$ perturbed by $E$ has eigenvalues of $J+E$ whose real parts approach either endpoint of the spectrum of $J$ to within $O(\|E\|\log(r+1))$. Here is the dimension estimate. In unitary Schur form $R$ of $J+E$, the strictly upper part of $R$ is twice $i$ times the strictly upper part of $\operatorname{Im} R$. The norm of triangular projection is $O(\log(r+1))$. In fact it is an integral of diagonal unitary conjugations against the normalized one-sided Dirichlet kernel $\sum_{j=1}^{r-1}e^{ijt}$. Its $L^1$ norm has this bound by integrating the geometric-sum estimate $\min(r,2/|1-e^{it}|)$. As $\|\operatorname{Im}R\|\le\|E\|$, the diagonal of $\operatorname{Re}R$ differs in norm from the unitarily conjugated $J$ by $O(\|E\|\log(r+1))$. The Hermitian variational principle compares both spectral endpoints to the extremes of this diagonal. Each eigenvalue also has imaginary part of absolute value at most $\|E\|$, by the numerical range bound. Apply the estimate to (4) after division by the unit phase $(ie^{i\phi})^k$. On the reducing subspace, $\log(r+1)=O(\log n)$ and $\|E\|=O(n^{-1})$. This proves (5).

For the second moment write $T_n$ for the positive trace-one eigenmatrix in (1). For a Lie factor $l_a$, (3) and primitivity give, after division by $n^{C+j_a^2}$, a left action by $zG_{a,n}$ plus a right action by $\bar zG_{a,n}$ with $z=ie^{i\phi}$. The remainder has induced trace norm $O(n^{-1})$, since each left or right multiplication is bounded in trace norm by the operator norm of its multiplier. The exponent comparison used in (4) also holds in this induced norm for products of such maps. In particular only the leading terms of $Q$ contribute after division by $u_n$, up to error $O(n^{-1})$ in the induced trace norm.

In tracing a product of the leading left and right actions on $T_n$, cyclicity puts $T_n$ first. Reordering the matrix factors into the order of the original product costs $O(n^{-1})$ in operator norm, since the averages have bounded norm and commutators of norm $O(n^{-1})$. The trace error has the same bound because $T_n$ has trace norm one. Summing over the left and right choices therefore replaces each factor by $(z+\bar z)G_{a,n}=-2\sin\phi\,G_{a,n}$. Averaging over the PBW symmetrizations gives

$$u_n^{-1}s(D_{N_n}(A))=(-2\sin\phi)^k\operatorname{tr}(T_nJ_n)+O(n^{-1})
  \le\lambda_{\max}\big((-2\sin\phi)^kJ_n\big)+O(n^{-1}).$$

By (1) and (5), for every fixed $\phi$,

$$2\lambda_{\max}(a_\phi J_n)
   \le\lambda_{\max}\big((-2\sin\phi)^k J_n\big)+o(1).\tag{6}$$

## 5. Choice of angle

Write $v=Q(x(\rho))\ne0$. Let $B$ be an upper bound on the norms of the $J_n$. If $k$ is odd, $a_\phi$ equals $\sin(k\phi)$ up to sign. Choose the sign of a sufficiently small fixed $\phi$ so that $a_\phi v>0$. The limit inferior of the left side of (6) is at least $2a_\phi v$ by the product-state calculation. The right side has limit superior at most $B(2|\sin\phi|)^k$. The first bound is of positive order $|\phi|$ and the second is of order $|\phi|^k$. This is impossible for sufficiently small $|\phi|$.

If $k$ is even, put $\sigma=(-1)^{k/2}$. Taking $\phi=0$ in (6) gives $\lambda_{\max}(\sigma J_n)\le o(1)$, hence $\sigma v<0$ and $\lambda_{\max}(-\sigma J_n)\ge |v|+o(1)$. Now take $\phi=\pi/k$, so $a_\phi=-\sigma$. If $\sigma=1$, the right side is at most $o(1)$, a contradiction. If $\sigma=-1$, then $k\ge6$ and $(2\sin(\pi/k))^k\le1$. In this case (6) bounds $2\lambda_{\max}(J_n)$ by $(2\sin(\pi/k))^k\lambda_{\max}(J_n)+o(1)$, also a contradiction. Thus $k>2$ is impossible. The constant component of $A$ is zero, so the PBW bound gives $A\in L(V)+L(V)L(V)$. $\square$

## 6. Proof of Proposition 2

Put $P=A_D$. For each matrix evaluation $N$ and real $R>0$, apply (1) to $RN$ on the generators. Divide the first inequality by $R^D$. The scaled matrices $R^{-D}(RN)(A)$ and $R^{-D}D_{RN}(A)$ converge to $N(P)$ and $D_N(P)$, respectively, since each algebra evaluation sends tensor degree $j$ to a term with factor $R^j$. The dimensions are fixed. By continuity of the spectral abscissa,

$$2s(N(P))\le s(D_N(P)).\tag{7}$$

This is the ordinary-weight case of the leading spectral estimate. [Chevyrev, Friz and Ravot Licheri, Lemma 4.2, (4.4)](https://arxiv.org/pdf/2612.06570v1#page=26).

For $v\in V^*$ and $z\in\mathbb C$, define the algebra endomorphism $\tau_z$ of the complexified tensor algebra by $w\mapsto w+zv(w)1$ for $w\in V$. Set $N_z(w)=N(w)+zv(w)I$. For real $t$, the two added scalar terms in $D_{N_{it}}(w)$ cancel, so $D_{N_{it}}=D_N$. Since $N_{it}(P)=N(\tau_{it}P)$ using the complex-linear extension of $N$, (7) bounds $s(N(\tau_{it}P))$ above uniformly in $t$, for each fixed $N$.

The coefficient of $z^D$ in $\tau_zP$ vanishes. To see this, project the tensor algebra to the one-generator algebra by $w\mapsto v(w)u$. Grouplikeness gives the scalar exponential of $uY$, where $Y=v(X_1)$. The formal moment series $\sum_{j\ge0}\mathbb E[Y^j]u^j/j!$ is therefore $e^{p(u)}$ with $p$ the image of $A$, a real polynomial. Its even coefficients are nonnegative, so entire convergence and Tonelli give $\mathbb E[\cosh(bY)]<\infty$ for every $b>0$. The bound $e^{b|Y|}\le2\cosh(bY)$ justifies termwise integration and gives the characteristic function $e^{p(it)}$ for real $t$. Marcinkiewicz's theorem gives $\deg p\le2$. The coefficient of $u^D$ in $p$ equals that of $z^D$ in $\tau_zP$, and $D\ge3$. [Marcinkiewicz, Théorème 2](https://link.springer.com/article/10.1007/BF01210677), [Chevyrev, Friz and Ravot Licheri, Theorem 2.23](https://arxiv.org/pdf/2612.06570v1#page=16).

Suppose some positive power of $z$ remains in $\tau_zP$. Let $k$ be the largest such exponent and $F$ its nonzero coefficient, which has tensor degree $b=D-k>0$. Choose a basis word $w_1\cdots w_b$ with nonzero coefficient $\lambda$ in $F$. For each basis letter $e$, define $N_0(e)$ on a cycle of $b$ vertices to have a $1$ in position $(j,j+1)$ when $w_j=e$, with cyclic indexing, and zeros elsewhere. In any word of length $b$ a nonzero matrix entry starts and ends at the same vertex. Thus $N_0(F)$ is diagonal, with first entry $\lambda$ because starting at vertex 1 reads exactly the selected word. Choose a real $\theta$ such that $i^ke^{ib\theta}\lambda>0$. The evaluation $N=e^{i\theta}N_0$ on generators gives $s(i^k N(F))>0$. As $t\to+\infty$,

$$t^{-k}N(\tau_{it}P)\longrightarrow i^kN(F).$$

Continuity of $s$ then forces $s(N(\tau_{it}P))$ to tend to positive infinity, contradicting the upper bound. Hence $\tau_zP=P$ for every $v$ and $z$.

Write $H=\bigoplus_{j\ge2}L_j$. Scalar shifts fix $H$, as scalars commute with all elements of the tensor algebra. Under PBW symmetrization the shifts act on $S(L)=S(V)\otimes S(H)$ by translating the $V$ variables and fixing the $H$ variables. Invariance for every $v\in V^*$ says that each directional derivative in the $V$ variables vanishes. The PBW coordinates of $P$ therefore belong to $S(H)$, as asserted. $\square$

Every mixed PBW summand of $A$ involving $H$ has at most one factor from $V$, the other factor restriction from the first edition. This follows directly from Theorem 1, since such a summand already has a factor from $H$.

## References

- Ilya Chevyrev, Peter K. Friz and Matteo Ravot Licheri. *Towards a Marcinkiewicz Theorem for Expected Signatures*. arXiv:2612.06570v1 (2026). [Preprint](https://arxiv.org/abs/2612.06570v1).
- Tomás Correia. *Expected-signature cumulants of tensor degree at most five have PBW degree at most two* (2026). [Zenodo](https://doi.org/10.5281/zenodo.24972507).
- Józef Marcinkiewicz. *Sur une propriété de la loi de Gauß*. Mathematische Zeitschrift **44** (1939), 612–618. [Journal article](https://link.springer.com/article/10.1007/BF01210677).

## Appendix: Verification

The analytic proof of Theorem 1 received independent AI mathematical review and the proof of Proposition 2 was independently reviewed with the first edition. Claim status is machine-reviewed only. Human expert review and Lean kernel verification are pending. The programs below test finite supporting identities and moment calculations.

### Carried forward

| Source | Theorem | Location |
| --- | --- | --- |
| 10.5281/zenodo.24972507 | Theorem 1 (tensor degree at most five) | First-edition PDF p. 1, proof §§2–4 (pp. 2–3), Appendix A p. 4. Follows from Theorem 1 here. Replay `code/verify.py data/probe.json` and `code/probe.py --depth 6` below. |
| 10.5281/zenodo.24972507 | General PBW factor restrictions, including the absence of degree-one Lie factors in the highest tensor component for $D\ge3$ | First-edition PDF §§3–4 (pp. 2–3), especially §4 p. 3, Appendix A p. 4. Proposition 2 and its proof in §6 here. Replay `code/redteam-degree-five.py` below. |
| Earlier proof draft | Theorem 1 (arbitrary finite tensor degree) | Theorem 1 and §§2–5 here. Replay `code/check-stage3.py` below. |

### First-edition replay

The first-edition PDF and `friz-marcinkiewicz-expected-signatures-replay.tar.gz` are archived under DOI `10.5281/zenodo.24972507` (concept DOI `10.5281/zenodo.24972506`). The replay archive SHA-256 is `512da7343cff0d580d49b5b6ce24460731bb98d20d358fdc6c519f8fc923c461`. From the extracted archive run the following under CPython 3.14.4. The archive places the manifest at `SHA256SUMS`. The corresponding campaign replay files use `data/SHA256SUMS`.

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -I -B code/verify.py data/probe.json
nice -n 10 python3 -I -B code/redteam-degree-five.py
nice -n 10 python3 -I -B code/probe.py --depth 6 > probe-rebuilt.json
```

The first checker verifies rational moment controls. The second checks the scalar-shift kernels by word deletion and verifies four word cycles. The rebuild reproduces all 35 shuffle-Hankel outcomes through moment degree twelve. The three resource fields `build_cpu_s`, `elimination_cpu_s` and `cumulative_peak_rss_kib` can vary by machine. [First-edition PDF](https://zenodo.org/api/records/24972507/files/friz-marcinkiewicz-expected-signatures.pdf/content), [replay archive](https://zenodo.org/api/records/24972507/files/friz-marcinkiewicz-expected-signatures-replay.tar.gz/content).

### Arbitrary-degree replay

From the directory containing the files listed in `data/stage-3-SHA256SUMS`, run the following under CPython 3.14.4.

```sh
sha256sum -c data/stage-3-SHA256SUMS
nice -n 10 python3 -I -B code/check-stage3.py
nice -n 10 python3 -I -B code/redteam-stage3.py
```

The first checker covers 877 weight partitions and tests the Lie-site, adjoint and left/right trace identities modulo 101 and 109. The second checker independently tests noncommuting trace identities at five sizes and stresses the nonnormal spectral endpoint estimate at six sizes. Its SHA-256 is `9c991595c7c45abdde43c46e78f4793ef294092cfc506e6c2e43446bf7ddea1f`. [Finite checker](code/check-stage3.py), [independent checker](code/redteam-stage3.py). The manifest and replay output are included in the companion replay archive.

AI use. OpenAI Codex (GPT-6, session model designation) developed the proofs, literature checks, finite controls and drafts on 8 December 2026. Separate Codex sessions conducted the independent mathematical reviews and wrote the independent checks. A later Codex session consolidated the proofs and replay instructions. The author takes responsibility for the content as published.

The paper credits Chevyrev, Friz and Ravot Licheri for the conjecture, the abelian projection and the second-moment spectral method, and Marcinkiewicz for the scalar theorem. The text and PDF are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and the replay code under [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).

