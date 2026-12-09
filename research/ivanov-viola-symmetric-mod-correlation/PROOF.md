# All maximizers of complex mod-five correlation on n bits at degree at most n−1 when n is a positive multiple of thirty

Tomás Correia · Independent researcher · www.tomdco.com
9 December 2026 · Version 1.0

## Abstract

The complex mod-five correlation of a polynomial on Boolean inputs over the two-element field is the absolute value of the average of its sign times the fifth root of unity at angle seventy-two degrees raised to the number of ones in the input. When the number of variables is a positive multiple of thirty, we classify all maximizers among polynomials of degree at most one less than the number of variables. Every maximizer is asymmetric and has degree exactly one less than the number of variables. The proof uses truth-table parity and binomial sums over five residue classes. The result disproves Conjecture 2 of Ivanov, Pavlovic and Viola.

## Introduction

Ivanov, Pavlovic and Viola proposed finding exact correlation bounds for complex modular functions by first proving that symmetric polynomials attain the maximum. Their Conjecture 2 asserts symmetric attainment for every degree, number of variables and phase under the complex correlation of Definition 1. Their Theorem 5 proves symmetric attainment for quadratic polynomials at every fixed phase and sufficiently many variables. Their Theorem 44 gives an asymptotic upper bound in terms of the quadratic optimum for cubics with symmetric degree-three part. Earlier enumerations of Green, Kreymer and Viola found symmetric optima for several small cases over the two-element field at modulus three. Our contribution is the full classification of maximizers at modulus five and degree at most one less than the number of variables, for every positive multiple of thirty variables. [Ivanov, Pavlovic and Viola, CCC 2023, Definition 1, Conjecture 2 and Theorems 5 and 44](https://arxiv.org/pdf/2311.09370v1#page=4) · [Green, Kreymer and Viola, ECCC 2011, §2.1, p. 3](https://eccc.weizmann.ac.il/report/2011/039/download/#page=3)

Write $\mathbb F_2$ for the two-element field, $|x|$ for the Hamming weight of a Boolean vector, and let $z=e^{2\pi i/5}$. For a polynomial function $p$ on the Boolean cube, represent $p$ by its multilinear polynomial over $\mathbb F_2$. Its correlation is
$$
C(p)=2^{-n}\left|\sum_{x\in\{0,1\}^n}(-1)^{p(x)}z^{|x|}\right|.
$$
Call $p$ symmetric if it is invariant under every permutation of the input coordinates.

**Theorem 1.** Suppose $n$ is a positive multiple of $30$. For any vector $a\in\{0,1\}^n$ of weight congruent to $2\pmod 5$, the function
$$
p_a(x)=\mathbf 1_{\{|x|\bmod 5\in\{0,1\}\}}+\mathbf 1_{\{x=a\}}
\qquad\text{over }\mathbb F_2
$$
has degree exactly $n-1$ and maximizes $C$ among polynomial functions of degree at most $n-1$. Every maximizer is one of these functions, up to adding the constant $1$ and complementing all input bits. In particular, $C(p_a)$ strictly exceeds the correlation of every symmetric polynomial function of degree at most $n-1$.

Because the maximizers have exact degree $n-1$, the strict gap also holds when both classes are restricted to exact degree. This disproves Conjecture 2.

In this degree range the truth table is subject to a single parity condition. We first use that condition to reduce extremizers to sign patterns on adjacent fifth roots with at most one altered input. We then compare the possible patterns by the fifth-root filter for binomial coefficients. 

## Truth-table parity and maximizing signs

The coefficient of a monomial indexed by $S\subseteq\{1,\ldots,n\}$ is the exclusive-or of $p(x)$ over inputs whose support is contained in $S$. Indeed, summing the monomial expansion on that subcube counts a monomial indexed by $R\subseteq S$ precisely $2^{|S|-|R|}$ times. This recovers each coefficient, and equivalently the cube evaluations determine all coefficients by triangular inversion. In particular, degree at most $n-1$ is equivalent to an even number of ones in the truth table.

Put $Q(p)=\sum_x(-1)^{p(x)}z^{|x|}$. If $p$ maximizes $|Q|$ over all even truth tables and has nonzero sum, its table maximizes $\operatorname{Re}(\bar\eta Q)$ for any unit $\eta$ in some open arc about the direction $Q(p)/|Q(p)|$. At the central direction, every distinct sum has strictly smaller projection, since all sums have norm at most $|Q(p)|$. There are finitely many distinct sums, so each strict comparison persists on a common open arc. Equal sums give equal projections everywhere. A nonzero sum is possible, for example from the zero polynomial since $1+z\ne0$.

Choose $\eta$ on this arc so that all five projections $\operatorname{Re}(\bar\eta z^j)$ are nonzero. The signs preferred by the projection are the signs of these real numbers. Their negative set is either a pair of adjacent residues or its complement, since a half-circle contains two or three of the five equally spaced directions. Negating all signs preserves parity and norm, so take a negative pair. If the preferred table has even parity it is the unique projection maximizer. If it has odd parity, changing an odd number of signs is necessary, and each change costs a strictly positive amount in the projection. Every maximizing even table changes exactly one sign, because any set of at least three changes costs more than one of those changes alone. Thus every norm maximizer comes from a pair of adjacent residues with either no change or one change, as required by parity.

## Comparing the five residue classes

Let $N_j=\sum_{k\equiv j\pmod 5}\binom nk$. For $30\mid n$, we have $N_1=N_4$ and $N_2=N_3$ by $k\mapsto n-k$. The parities of $N_0,\ldots,N_4$ are $0,1,1,1,1$. To see this, reduce $(1+X)^n$ modulo $X^5-1$ over $\mathbb F_2$. Modulo $\Phi_5(X)=1+X+X^2+X^3+X^4$, the Frobenius identity gives $(1+X)^{16}=1+X^{16}=1+X$, so $(1+X)^{15}=1$ there. Cancellation holds since $\Phi_5(1)=1$ over $\mathbb F_2$. The polynomial $X+X^2+X^3+X^4$ is $1$ modulo $\Phi_5$ and vanishes at $X=1$, just like $(1+X)^n$. The two coprime factors give the asserted parities.

Set $g=(1+\sqrt5)/2$, $h=g-1$, $T=2^n$, $A=g^n$ and $B=h^n$. From $1+(z+z^{-1})+(z^2+z^{-2})=0$ and $z+z^{-1}>0$, we have $2\operatorname{Re}z=h$ and $2\operatorname{Re}z^2=-g$. With $r=N_0, s=N_1, t=N_2$, the fifth-root filter gives
$$
5r=T+2A+2B,\qquad
5s=T+hA-gB,\qquad
5t=T-gA+hB.
$$
Indeed $5N_j=\sum_{l=0}^4z^{-lj}(1+z^l)^n$, and $(1+z)^n=(1+\bar z)^n=A$ and $(1+z^2)^n=(1+\bar z^2)^n=B$ since $10\mid n$.

Complementing all input bits conjugates the sum. Up to that operation, the preferred pairs are $\{0,1\}$, $\{1,2\}$ and $\{2,3\}$, with sums
$$
F=A-2r-2sz,\qquad G=A-2sz-2tz^2,\qquad H=A+2gt.
$$
The last two pairs are even. The first is odd, so it requires a single change.

We first compare the possible changes to $F$. Write $F=-u-vz$ with $u=2r-A>0$ and $v=2s$. The formula for $r$ gives $5u=2T-A+4B>0$. Also
$$
5(v-u)=(1+2h)A-2(2+g)B>0,
$$
since $B/A=(1/g^2)^n<1/1000$ for $n\ge30$. In order of residue $j=0,\ldots,4$, let
$$
q_j=\sigma_j\operatorname{Re}(F\bar z^j),\qquad
(\sigma_0,\ldots,\sigma_4)=(-1,-1,1,1,1).
$$
The five values are
$$
u+vh/2,\quad uh/2+v,\quad ug/2-vh/2,\quad
(u+v)g/2,\quad vg/2-uh/2.
$$
The third value is strictly the smallest. Subtracting it from the other four gives $(1-g/2)u+hv$, $(1+h/2)v-u/2$, $(g+h)v/2$, and $(g+h)(v-u)/2$, respectively. A change at residue $j$ gives squared norm $|F|^2+4-4q_j$. Hence exactly the changes at residue $2$ maximize the norm among the repairs of $F$.

It remains to compare $F-2z^2$ to $G,H$. Expanding the squared norms and using $g^2=2+h$ gives
$$
\begin{aligned}
|F|^2-|G|^2
 &=4(r-t)(r+t+hs)-A(4r+2gt),\\
|G|^2-|H|^2
 &=4(s-t)(s+gt)-2A(hs+gt).
\end{aligned}
$$
For $n\ge30$, $1.61<g<1.62$, $A/T<(81/100)^{30}<1/500$, $B/A<1/1000$ and $A>400$. The residue formulas place each of $r/T,s/T,t/T$ between $0.198$ and $0.202$. They also give $r-t>3.61A/5$ and $s-t>2.22(0.999)A/5$. Substituting these bounds, the two differences divided by $AT$ exceed, respectively, the following exact rational numbers:
$$
\begin{aligned}
4(3.61/5)(2.61)(0.198)-(7.24)(0.202)&=0.02998064,\\
4(2.22/5)(0.999)(2.61)(0.198)-2(2.24)(0.202)&=0.01192347872.
\end{aligned}
$$
Both exceed $1/100$. The repair can reduce $|F|^2$ by at most $4|F|\le 4T<AT/100$. Therefore $|F-2z^2|>|G|>|H|$.

The norm maximizers are thus precisely the claimed tables up to the two operations. Each changes one bit in a weight layer of size greater than one, making it asymmetric. Its degree is exactly $n-1$. To see this, the base table is symmetric, so all of its coefficients of degree $n-1$ agree. Adding the singleton at $a$ changes the coefficient of the monomial omitting coordinate $i$ exactly when $a_i=0$. Since $0<|a|<n$, the modified coefficients of degree $n-1$ include both a zero and a one. The parity condition eliminates the degree-$n$ coefficient. This proves Theorem 1.

## Verification

Written proof with independent AI mathematical review and exact computational checks. Human specialist review and Lean formalization remain pending. The degree in the counterexamples grows with the number of variables. Symmetric attainment for arbitrary cubics at fixed phase and sufficiently large dimension remains open in the literature surveyed.

The proof covers the infinite family by exact inequalities. The Python 3.14.4 replay uses integer arithmetic in the real subfield of the fifth cyclotomic field. It checks every single change of the odd preferred table and the comparisons with the two even patterns for $n=30,60,\ldots,300$. An independent implementation used the full integer cyclotomic ring for the corresponding checks at $n=30,60,\ldots,600$.

A supplementary check at $n=8$ evaluates an asymmetric degree-seven function with correlation approximately $0.654186025195$ and enumerates all $256$ eligible symmetric truth tables, whose best correlation is approximately $0.653090944017$. The exact scores, defined as $2|Q|^2$, are $34625+9601\sqrt5$ for the witness and $34415+9611\sqrt5$ for the symmetric maximum. Independent enumeration reproduced these scores and the exact degree.

Extract the companion replay archive, run `sha256sum -c SHA256SUMS`, then run `python3 -I -B code/verify.py`. The archived output records the exact values. A release replay on an Intel Core i5-10400 under Linux in WSL used one process and took less than one second.

OpenAI Codex (GPT-6, 9 December 2026) developed the proof, code and draft and ran the checks. Gemini 4 Neon independently reviewed the proof and repeated exact computations with separate code. OpenAI Codex prepared the publication edition. The author takes responsibility for the content as published.

## References

- Peter Ivanov, Liam Pavlovic and Emanuele Viola. *On Correlation Bounds Against Polynomials*. 38th Computational Complexity Conference, LIPIcs 264, article 3 (2023). [Conference paper](https://doi.org/10.4230/LIPIcs.CCC.2023.3)
- Frederic Green, Daniel Kreymer and Emanuele Viola. *In Brute-Force Search of Correlation Bounds for Polynomials*. Electronic Colloquium on Computational Complexity, TR11-039 (2011). [Technical report](https://eccc.weizmann.ac.il/report/2011/039/)
