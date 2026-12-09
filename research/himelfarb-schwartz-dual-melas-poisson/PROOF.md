# Exact maxima for cyclic zero windows of length at least the field degree in nonzero binary dual Melas codewords

## Introduction

Sac Himelfarb and Schwartz studied how often a fixed pattern appears in a cyclic binary dual Melas codeword. For zero windows of length \(k+s\) in extension degree \(k\), their Theorem 19 bounds the base-two logarithm of the maximum between asymptotic multiples \(1/2\) and \(2\) of \((k-s)/\log_2(k-s)\). Their Conjecture 22 asks whether an upper bound of that order holds for all binary patterns of length \(k\). Their Corollary 24 gives such a bound for patterns with short linear recurrences, with a dependence on the recurrence order. [Sac Himelfarb and Schwartz, Theorem 19, Conjecture 22 and Corollary 24](https://arxiv.org/html/2610.38017v1#S3.SS1)

The polynomial orbit and its fibre count are due to Sac Himelfarb and Schwartz, Theorem 12 and Lemma 18. Niedbala Giraudin gives a parallel trace-pairing and norm-fibre formulation for windows of length \(k\) in Lemma 2 and Proposition 5. [Niedbala Giraudin, Lemma 2 and Proposition 5](https://hexagonmath.org/pdf/2611.00246v1)
For the leading upper bound, one can retain one irreducible from each reciprocal pair and apply Berman and Roth's divisor bound to the resulting polynomial, with an additional factor of at most \(k-s\) for shifts. The original lower-bound construction gives the matching leading lower bound if its odd irreducible degree is chosen within a bounded distance above \(\log_2(k-s)\). [Berman and Roth, Theorem 4](https://arxiv.org/abs/2004.03058v2) [Sac Himelfarb and Schwartz, proof of Theorem 19](https://arxiv.org/html/2610.38017v1#S3.SS1)
Afshar determines the unrestricted divisor maximum. In the Melas maximum the types are reciprocal pairs, and the number of admissible shifts multiplies the factorization count. [Afshar, Theorems 2–3](https://doi.org/10.1007/s11139-020-00299-2)

## Results

Let \(k\ge3\), \(F=\mathbb F_{2^k}\), and \(\alpha\in F^\times\) be primitive. Write \(Z_{k,\alpha}(b)\) for the largest number of starting positions of \(0^b\) among nonzero words of the form
\[
  \bigl(\operatorname{Tr}(P\alpha^i+Q\alpha^{-i})\bigr)_{i\in\mathbb Z/(2^k-1)\mathbb Z},
  \qquad P,Q\in F.
\]
Here \(\operatorname{Tr}\) is the absolute trace. The maximum is zero for \(b\ge 2k\), since \(2k\) consecutive zero positions annihilate the monomial basis in the proof below. Let \(\mathcal R\) be the set of unordered pairs of distinct reciprocal monic irreducibles in \(\mathbb F_2[X]\) with nonzero constant coefficient, and write \(d_R\) for the degree of the members of \(R\in\mathcal R\). For any integer \(m\ge1\) set
\[
 H(m)=\max_{\substack{e_R\in\mathbb Z_{\ge0}\\ D_e=\sum_R d_R e_R <m}}
       (m-D_e)\prod_{R\in\mathcal R}(1+e_R).
\]
The constraints force finite support.

**Theorem 1.** If \(0\le s<k\), then \(Z_{k,\alpha}(k+s)=H(k-s)\). For \(N=m-1\to\infty\), put \(J=\log_2 N\) and \(\theta=\lceil J\rceil-J\). Then
\[
 \log_2 H(m)=
 \frac{N}{J}+(2^\theta-\theta)\frac{N}{J^2}
       +O\!\left(\frac{N}{J^3}\right).
\]
In particular, \(\log_2 Z_{k,\alpha}(k+s)\sim (k-s)/\log_2(k-s)\) uniformly in \(\alpha\) as \(k-s\to\infty\).

**Corollary 2.** Suppose \(w=(w_0,\dots,w_{k-1})\) satisfies \(\sum_{i=0}^s a_i w_{j+i}=0\) for \(0\le j<k-s\), where \(0\le s<k\) and the \(a_i\in\mathbb F_2\) are not all zero. In any nonzero word of the displayed trace form, the multiplicity of \(w\) is at most \(2^s H(k+s)\). When the multiplicity is positive, its base-two logarithm is at most
\[
 s+\frac{k+s}{\log_2(k+s)}
       +O\!\left(\frac{k+s}{\log_2^2(k+s)}\right).
\]
For \(s=o(k/\log_2 k)\) the leading constant in this bound is \(1\), attained in this class by the zero pattern in the sense of Theorem 1.

The theorem optimizes the orbit count over all nonzero codewords and evaluates the logarithm through its periodic second-order term. At length \(k\), the zero pattern shows that the constant in Conjecture 22 is at least \(1\). The upper bound for arbitrary length-\(k\) patterns remains open. The corollary improves the upper bound for patterns with short recurrences.

The trace pairing turns a zero window into a representative of bounded degree in a cyclic orbit. Unique factorization counts each fibre. We optimize by separating the first use of a reciprocal pair from its repeated uses. The repeated uses contribute below second order. The second term comes from the supply of pairs near the degree where their cumulative cost exhausts the budget.

## Exact count

Let \(A=\mathbb F_2[X]/(M_\alpha M_{\alpha^{-1}})\), where \(M_\gamma\) denotes the minimal polynomial of \(\gamma\). The two polynomials are distinct. If \(\alpha^{-1}=\alpha^{2^j}\) for \(0\le j<k\), then the order \(2^k-1\) divides \(2^j+1\le 2^{k-1}+1<2^k-1\). Both have degree \(k\). Evaluation at \(\alpha,\alpha^{-1}\) identifies \(A\) with \(F\times F\).

Write \(\tau(z)\) for the coefficient of \(X^{2k-1}\) in the representative of \(z\) of degree below \(2k\). The bilinear pairing \((f,g)\mapsto\tau(fg)\) is nondegenerate. In the monomial basis the entries with indices summing to less than \(2k-1\) are zero and those on the antidiagonal are one. Thus each linear functional on \(A\) has the form \(z\mapsto\tau(fz)\) for a unique \(f\in A\). By the trace pairing in \(F\), these are exactly the functionals \(z\mapsto\operatorname{Tr}(Pz(\alpha)+Qz(\alpha^{-1}))\). The word from \(f\ne0\) is nonzero because the positions include the entire monomial basis and \(2^k-1\ge 2k\).

For \(1\le b<2k\), the annihilator of the span of \(1,X,\ldots,X^{b-1}\) consists of the representatives of degree below \(2k-b\). Inclusion follows from the degree bound on the product, and equality follows from dimension. Therefore a zero window at position \(i\) means that \(X^if\) has representative of degree below \(2k-b\). For \(b=k+s\), every nonzero representative in this degree range is a unit. The orbit of a unit \(f\) under multiplication by \(X\) visits each unit of the same evaluation product \(f(\alpha)f(\alpha^{-1})\) exactly once. Indeed the orbit of \((a,b')\in F^\times\times F^\times\) is \((a\alpha^i,b'\alpha^{-i})\) for all \(2^k-1\) exponents.

For a polynomial \(h\) of degree below \(m=k-s\), remove its initial power of \(X\) and write \(h=X^j u\) with \(u(0)=1\) and \(d=\deg u\). The Laurent norm \(h(X)h(X^{-1})=u(X)u(X^{-1})\) equals \(B(X+X^{-1})\) for a unique \(B\in\mathbb F_2[Y]\) of degree \(d\). The Laurent polynomials \((X+X^{-1})^i\) are symmetric and have outer coefficient one at exponent \(i\), so they form a basis for the symmetric Laurent polynomials of radius at most \(d\). The element \(\beta=\alpha+\alpha^{-1}\) has degree \(k\). A proper Frobenius power fixing \(\beta\) would send \(\alpha\) to one of the two roots \(\alpha,\alpha^{-1}\) of \(X^2+\beta X+1\), both excluded by the order of \(\alpha\). As \(\deg B<m\le k\), equality of two evaluation products is equivalent to equality of their Laurent norms.

For fixed Laurent norm of radius \(d\), compare the ordinary products \(u(X)X^d u(X^{-1})\). The exponent of a self-reciprocal irreducible in \(u\) is fixed. For each distinct reciprocal pair \(R\), the sum \(e_R\) of its two exponents in \(u\) is fixed, and the two exponents can be split in \(1+e_R\) ways. Each resulting \(u\) has \(m-d\) admissible shifts \(X^j u\). Consequently the size of the class is \((m-d)\prod_R(1+e_R)\). Self-reciprocal factors spend degree without adding choices, so omitting them can only increase the extremal count. Every admissible vector of \(e_R\) is realized by a polynomial using one representative from each pair. The orbit argument then proves the exact formula \(Z_{k,\alpha}(k+s)=H(m)\). This optimizes the fibre count of Sac Himelfarb and Schwartz over all nonzero codewords. For length \(k\), Niedbala Giraudin gives the parallel norm formulation and fibre count. [Sac Himelfarb and Schwartz, Theorem 12 and Lemma 18](https://arxiv.org/html/2610.38017v1#S3.SS1) [Niedbala Giraudin, Lemma 2 and Proposition 5](https://hexagonmath.org/pdf/2611.00246v1)

## Asymptotic expansion

Let \(b_d=\#\{R\in\mathcal R:d_R=d\}\). Counting elements of exact degree \(d\) in \(\mathbb F_{2^d}\) gives \(2^d+O(2^{d/2})\), since every proper subfield has degree at most \(d/2\) and \(\sum_{i\le d/2}2^i\le 2^{d/2+1}\). If an irreducible of degree \(d>1\) is self-reciprocal, inversion on its roots agrees with a Frobenius power of order two, so \(d\) is even and these roots satisfy \(z^{2^{d/2}+1}=1\). There are at most \(2^{d/2}+1\) such roots. Dividing by \(d\), then forming pairs, shows
\[
 b_d=\frac{2^{d-1}}{d}+O(2^{d/2}),\qquad
 C_D:=\sum_{d\le D}d b_d=2^D+O(D2^{D/2}).
\]

Take \(D\) to be the least integer with \(C_D>N=m-1\). In particular \(D=\log_2 N+O(1)\). One admissible vector uses each pair of degree below \(D\) once, and uses \(\lfloor(N-C_{D-1})/D\rfloor\) pairs of degree \(D\) once. This gives
\[
 \log_2 H(m)\ge \frac{N}{D}+\sum_{d<D}(1-d/D)b_d-1. \tag{1}
\]
For the upper bound, subtract \(d e/D\) from \(\log_2(1+e)\) at each pair of degree \(d\) and exponent \(e\). The first increment is at most \(\max(1-d/D,0)\). Every increment after the first has value \(\log_2(1+1/j)-d/D\) for some \(j\ge2\), so it can be positive only when \(d<(3/5)D\). The total positive contribution of these increments at any one pair is at most \(\log_2(N+1)\), and there are \(O(2^{3D/5})\) pairs of these degrees. Adding the degree budget and the factor \(m-D_e\le m\) gives the upper bound in (1) with error \(O(N^{3/5}\log N)\) in place of \(-1\).

Using the estimate for \(b_d\) in (1) gives
\[
 \sum_{d<D}(D-d)b_d
 =\sum_{j=1}^{D-1}\frac{j\,2^{D-j-1}}{D-j}
       +O(D2^{D/2})
 =\frac{2^D}{D}+O\!\left(\frac{2^D}{D^2}\right).
\]
For the last equality split at \(j=D/2\). On the first part replace \(1/(D-j)\) by \(1/D+O(j/D^2)\) and use \(\sum_{j\ge1}j/2^j=2\) and \(\sum_{j\ge1}j^2/2^j<\infty\). The second part is \(O(D2^{D/2})\). It follows that
\[
 \log_2 H(m)=\frac{N}{D}+\frac{2^D}{D^2}+O(N/D^3).
\]
For large \(N\), \(D\) differs from \(D_0=\lceil\log_2 N\rceil\) by at most one. If they differ, \(N=2^{\min(D,D_0)}+O(\sqrt N\log N)\), by the estimate for \(C_D\). For \(d=\min(D,D_0)\), replacing \(d\) by \(d+1\) in \(N/d+2^d/d^2\) changes that expression by \((2^d-N)/d^2+O(N/d^3)=O(N/d^3)\). We may therefore replace \(D\) by \(D_0=J+\theta\). Expanding the denominators gives Theorem 1.

## Short recurrences

First take the zero pattern of length \(k-s\) in a word from a unit \(f\). The annihilator calculation now counts representatives of degree below \(k+s\). Their Laurent norms correspond to polynomials \(B\) of degree below \(k+s\) whose value at \(\beta\) is prescribed. This fixes the remainder modulo the degree-\(k\) minimal polynomial of \(\beta\) and leaves at most \(2^s\) choices for \(B\). For each choice, the factorization formula bounds the count by \(H(k+s)\), whether or not every representative lies in the prescribed orbit.

For a word with exactly one nonzero trace coefficient, the length-\(k\) windows visit each nonzero binary word exactly once. The powers \(1,\alpha,\ldots,\alpha^{k-1}\), or their inverse-power counterparts, form a basis and the trace pairing is nondegenerate. Thus each length-\((k-s)\) pattern occurs at most \(2^s\) times in this case.

Given the recurrence of \(w\), put \(a(X)=\sum a_iX^i\). Applying \(a(E)\) to the original word, where \(E\) advances the cyclic index by one, sends each occurrence of \(w\) to a zero window of length \(k-s\) at the same position. Since \(\deg a<k\), the factors \(a(\alpha)\) and \(a(\alpha^{-1})\) are nonzero, and the filtered word is nonzero. The bounds for zero windows finish the proof. [Sac Himelfarb and Schwartz, Theorem 23 and Corollary 24](https://arxiv.org/html/2610.38017v1#S3.SS1)

## Verification

The analytic proof received independent AI review. Exact finite replays compare the predicted maxima with direct counts over all mixed coefficient orbits at field degrees 6 through 18, one primitive polynomial per degree. A separate implementation checks the same 52 predicted values, tests all window lengths from the field degree through twice that degree on 2,506,926 nonzero trace words, and checks short recurrences and cutoff boundaries. Human specialist review and Lean kernel verification remain outstanding.

[Replay instructions](REPLAY.md). OpenAI Codex developed the reductions, proof, code and exposition. A separate OpenAI Codex session independently reviewed the argument and ran separate computations. The author takes responsibility for the content as published.
