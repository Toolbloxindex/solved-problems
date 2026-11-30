# Prior tableau formulas and an independent derivation

## Exact overlap for skew diagrams

Recording the occurrence positions of each cell turns the word into a filling by disjoint nonempty sets whose union is $[n]$. The set in an earlier comparable cell must have maximum smaller than the minimum of the other set. For ordinary skew Young diagrams the row and column relations generate the coordinatewise comparisons. In fact, for comparable skew cells $(i,c)$ and $(j,d)$ with $i\le j$ and $c\le d$, the rectangle between them lies in the skew diagram by monotonicity of both partitions. The word count for a skew shape is therefore precisely Buch's standard set-valued tableau count. [Buch, 2002](https://arxiv.org/abs/math/0004137) · [Chan and Pflueger, Definitions 2.3–2.4](https://www.numdam.org/item/10.5802/alco.144.pdf)

Buch's skew stable Grothendieck series with the parameter $\beta$ equal to $+1$ weights every filling positively. Its squarefree coefficient of degree $n$ is the count in question. To recover the exponential series, set $M$ variables to $t/M$ and the others to zero and take the coefficientwise limit as $M$ grows. For degree $n$ there are $\binom{M}{n}$ squarefree monomials with that coefficient, and each contributes $(t/M)^n$ after specialization. The terms with repeated labels have at most $n-1$ distinct labels. For fixed shape and degree there are only finitely many patterns per ordered choice of those labels, giving a contribution of order $1/M$. This proves the exponential specialization. With the usual signed convention $\beta=-1$, the equivalent substitution is $-t/M$ followed by the factor $`(-1)^{|\lambda/\mu|}`$.

Chan and Pflueger's 2019 preprint, published in 2021, gives Schur expansions whose squarefree coefficient evaluates the same count. Lam and Pylyavskyy's 2007 Section 6.1 gives the transfer rule on skew shapes by adding an outer corner or holding at a removable cell of the current skew shape. Extracting one label at a time in their Lemma 6.1 gives the skew-shape specialization of the last-letter recurrence. Their Section 5 also gives an exact coefficient formula on arbitrary finite posets via set-valued partitions. For the latter description, one may first collapse each run of repeated letters to obtain a linear multi-extension in their convention, then independently expand the runs. A multi-extension of length $k$ gives $`\binom{n-1}{k-1}`$ words of length $n$. Both that expansion and their Theorem 5.6 recover the same count. [Lam and Pylyavskyy, Sections 5–6](https://arxiv.org/pdf/0705.2189) · [Chan and Pflueger, Theorem 1.1](https://arxiv.org/abs/1909.12833)

Shimazaki's September 2026 preprint also gives the product of optional entries for a prescribed minimum tableau on a skew shape. Its squarefree coefficient chooses one admissible cell for each non-minimum label. Between consecutive minimum labels the eligible cells are exactly the maximal cells of the revealed ideal. Summing over the gaps recovers the skew specialization of (1), with a straight-shape predecessor in Morales and Zhu. [Shimazaki, Corollary 5.4](https://arxiv.org/html/2609.11233v2#S5.Thmcorollary4) · [Morales and Zhu, Proposition 8.11](https://arxiv.org/abs/2007.05006)

Krattenthaler gives exact refined coefficients for all two-row skew shapes, and Hodges and Orelowitz use a backwards placement rule in their sampling algorithm on straight shapes. For excess one, the sum of down-degrees in (1) recovers the earlier barely set-valued interpretation of Reiner, Tenner and Yong and of Hopkins, Lazar and Linusson. Baryshnikov and Romik enumerate ordinary, unrepeated diagonal strips. [Krattenthaler, January 2025](https://arxiv.org/abs/2501.09208) · [Hodges and Orelowitz, Algorithm 2](https://arxiv.org/abs/2108.12457) · [Reiner, Tenner and Yong, March 2016](https://arxiv.org/abs/1603.09589) · [Hopkins, Lazar and Linusson, June 2021](https://arxiv.org/abs/2106.07418) · [Baryshnikov and Romik, September 2007](https://arxiv.org/abs/0709.0498)

## Specializing the earlier determinant

Take constant upper flags $M$ and lower flags $1$ in Matsumura's Theorem 4.7, with $\beta=1$. In the limit from the previous section the product in the single-row kernel becomes $`\exp((1+u)t)`$. The binomial convolution in the $(i,j)$ entry multiplies the kernel by $`(1+u^{-1})^{i-j}`$. This gives the exponential generating function $\det(E(t))$, where the coefficient in $u$ is expanded at infinity and taken separately at each degree of $t$:
$$
a=\lambda_i-\mu_j-i+j,\qquad
s=i-j-1,\qquad
E_{ij}(t)=[u^a](1+u^{-1})^s e^{(1+u)t}.
\tag{7}
$$
Iwao's Proposition 4.4 gives the same skew determinant. Thus an explicit exponential polynomial for a skew diagram is already obtainable from earlier work. [Matsumura, January 2017, Section 4 and Theorem 4.7](https://arxiv.org/pdf/1701.03561) · [Iwao, July 2020 revision, Proposition 4.4](https://arxiv.org/pdf/2004.09499v3)

For every degree of $t$, (7) is the sum of the finite residues in $u$ of
$$
e^{(1+u)t} u^{-a-s-1}(1+u)^s .
$$
The poles are among $0$ and $-1$. The contribution at $-1$ is a polynomial in $t$. At zero there is a pole only if $a+s\ge0$, and its contribution is $e^t$ times a polynomial of degree $a+s$ and leading coefficient $1/(a+s)!$. This follows by extracting the coefficient of $`u^{a+s}`$ in $`(1+u)^s e^{ut}`$. For exact finite checks one can instead extract the $n$th exponential coefficient directly at infinity in (7). It is the generalized binomial $`\binom{n+s}{n-a}`$, with value zero if $n-a<0$.

For the printed strip translate the second coordinates by $r+1$. This gives the skew shape $`\lambda_i=N+r+1-i, \mu_i=r-i`$ for $1\le i\le r$. In (7), $a+s=N-i+j$. The coefficient of $e^{rt}$ in the determinant is the determinant of the polynomials from the poles at zero. Every nonzero product in that determinant has degree $rN$. The coefficient at that degree is
$$
L=\det\left[\frac{1}{(N-i+j)!}\right]_{i,j=1}^r
  =\frac{H(r,N)}{(rN)!},
$$
using zeros for negative factorial arguments. The equality is the exponential specialization of the ordinary rectangular Jacobi–Trudi identity and is positive. The other terms carry exponent at most $r-1$. Since $`n![t^n](e^{rt}t^j)=n(n-1)\cdots(n-j+1)r^{n-j}`$ for $n\ge j$, the result is the leading equivalent in (6), including $N=0$ and $r=1$. Equivalently the ordinary series has the pole stated there, since the ordinary coefficients of an exponential monomial are a polynomial in $n$ times its exponential rate.

For the four-cell skew shape $(3,2)/(1)$ the determinant gives
$$
1+(3t+1)e^t+(t^2/2-2)e^{2t}.
$$
It gives counts $5,32,131,438$ at lengths $4,5,6,7$, as does direct enumeration. The companion checker extracts the binomials in (7), performs the determinant as products of exponential series, and checks the rectangular coefficient against the hook product.

The determinant and the transfer rule already supply the skew enumeration, and the rectangular-hook asymptotic is a corollary of that determinant. The direct argument describes the growth on every finite cell poset through the size and nesting of its maximum antichains. In particular it applies to arbitrary finite subsets with holes under the full product order and to either choice of strip coordinates.
