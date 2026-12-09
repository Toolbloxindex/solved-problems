# Expected internal-equilibrium density strictly increases with player count in two-strategy games with independent standard Gaussian payoff differences

In a two-strategy evolutionary game with independent standard Gaussian payoff differences, the continuous expected density of internal equilibria strictly increases with the integer number of players from two onward, at every positive ratio of the two strategy frequencies. This proves Conjecture 1 of Manh Hong Duong and The Anh Han. Gaussian conditioning and binomial moments give the density formula. A lower bound for the ratio of consecutive Legendre polynomials and exact positive polynomial expansions prove the quartic inequality that controls the density comparison. Lean checks the quartic and strict monotonicity of the explicit formula, and the written argument identifies the formula with the expected density. The proof has independent machine review.

## Introduction

In the two-strategy model of Manh Hong Duong and The Anh Han, the internal equilibria are the positive zeros of a random polynomial with independent Gaussian coefficients multiplied by binomial weights. The variable is the odds ratio \(t=y/(1-y)\), where \(y\) is the fraction playing the first strategy. Duong and Han derived a Legendre formula for the expected equilibrium density and showed that the density divided by the number of co-players decreases with player count. Their Conjecture 1 asks for the increase of the unnormalized density at each positive odds ratio [Duong and Han, §3.2.3](https://arxiv.org/pdf/1505.04676v3#page=17). Can, Duong and Pham obtained the leading asymptotic for the total expected number of internal equilibria [Can, Duong and Pham, Theorem 1.2](https://arxiv.org/pdf/2010.14198v1#page=4). For Legendre polynomials, Hart and Rinott bounded the product of adjacent values divided by the square of the central value [Hart and Rinott, Theorem 13](https://arxiv.org/pdf/2209.11728v1#page=18).

**Theorem 1.** Let \(f_d(t)\) be the density with respect to \(t>0\) of the expected positive-root counting measure of \(\sum_{j=0}^{d-1}\xi_j\binom{d-1}{j}t^j\), with independent standard normal coefficients \(\xi_j\). Take the continuous version of this density. Then \(f_{d+1}(t)>f_d(t)\) for every integer \(d\ge2\) and every \(t>0\).

**Theorem 2.** Let \(P_0=1,\ P_1=x\), and \((n+1)P_{n+1}=(2n+1)xP_n-nP_{n-1}\). For every integer \(n\ge1\) and every \(x>1\),
\[
(2n+1)P_n^4-P_{n-1}^2\big((2n-1)P_{n+1}^2+2P_n^2\big)>0.
\]
The Gaussian density formula and its reduction to a quartic inequality are due to Duong and Han [Duong and Han, Proposition 1, Theorem 4 and Proposition 2](https://arxiv.org/pdf/1505.04676v3). We prove strict positivity of that quartic using a lower bound for the ratio of successive Legendre polynomials. We then derive the density formula by conditioning and use a normalized first-difference identity to transfer quartic positivity to strict density increase. A binomial moment identity handles equal strategy frequencies, and reversal of the polynomial handles odds ratios greater than one.

## 1. Legendre ratios

Throughout this section \(x>1\), and all \(P_n\) are evaluated at \(x\). The recurrence gives
\[
(n+1)(P_{n+1}-P_n)=n(P_n-P_{n-1})+(2n+1)(x-1)P_n.
\]
Since \(P_1>P_0=1\), the sequence is positive and strictly increasing. Put \(r_n=P_n/P_{n-1}\) and \(T_n(y)=((2n+1)x-n/y)/(n+1)\), so \(r_{n+1}=T_n(r_n)\). The map \(T_n\) increases on positive arguments.

For \(n\ge3\), write \(a=n(n-2),\ b=n^2-3n+1,\ e=n-1\). Set
\[
B_n=\frac{bx+e\sqrt{e^2x^2-a}}a,\qquad
F_n(y)=ay^2-2bxy+e^2-(2n-1)x^2.
\]
Here \(e^2-a=1\) and \(b^2-e^4=-(2n-1)a\), so \(B_n\) is the larger root of \(F_n\). Since \(F_n(x)=e^2(1-x^2)<0\), \(B_n>x\) and, for \(y>x\), \(F_n(y)>0\) implies \(y>B_n\). For the base case \(r_3>B_3\), substitute \(P_2=(3x^2-1)/2,\ P_3=(5x^3-3x)/2\) and \(B_3=(x+2\sqrt{4x^2-3})/3\). After multiplying by positive denominators, the desired inequality is \(12x^3-8x>2(3x^2-1)\sqrt{4x^2-3}\). Both sides are positive and the difference of their squares is \(12(x^2-1)^2\).

Let \(u=(ex+\sqrt{e^2x^2-a})/n\). The square root exceeds 1, so \(u>1\). Set
\[
N=nu^2+n-2,\quad M=(2n-1)u^2-1,\quad D=2eu,\quad
V=(2n+1)NM-nD^2.
\]
The product \((ex+\sqrt{e^2x^2-a})(ex-\sqrt{e^2x^2-a})=a\) gives \(ex=(nu+(n-2)/u)/2\) and \(\sqrt{e^2x^2-a}=(nu-(n-2)/u)/2\). Substituting these into \(x\) and \(B_n\) gives \(x=N/D\) and \(B_n=M/D\). Thus \(T_n(B_n)=V/(D(n+1)M)\). All these denominators are positive. Expanding \(F_{n+1}\) and collecting factors gives
\[
D^2(n+1)^2M^2 F_{n+1}(T_n(B_n))
=4(2n-1)(n-1)^3(n+1)n^2u^2(u^2-1)^2>0.
\]
Also \(T_n(B_n)-x=n(x-1/B_n)/(n+1)>0\). Hence \(T_n(B_n)>B_{n+1}\), which proves \(r_n>B_n\) by induction.

## 2. The quartic

Denote the left side of Theorem 2 by \(L_n(x)\). Write \(q=x^2-1\). Direct substitution gives
\[
L_1(x)=q(3x^2+1)/4,\qquad
L_2(x)=q(105q^3+168q^2+84q+16)/16.
\]
For \(n\ge3\), the recurrence gives \((n+1)^2 L_n/P_{n-1}^4=Q(r_n)\), where
\[
Q(y)=(2n+1)(n+1)^2y^4-(2n-1)((2n+1)xy-n)^2-2(n+1)^2y^2.
\]
Use \(u,N,M,D,V\) from the ratio bound, and set \(k=n-3,\ w=u-1\). The numerators of \(Q(B_n),Q'(B_n),Q''(B_n)\), with denominators \(D^4,D^3,D^2\), are respectively
\[
\begin{aligned}
 &(2n+1)(n+1)^2M^4-(2n-1)V^2-2(n+1)^2M^2D^2,\\
 &4(2n+1)(n+1)^2M^3-2(2n-1)(2n+1)NV-4(n+1)^2MD^2,\\
 &12(2n+1)(n+1)^2M^2-2(2n-1)(2n+1)^2N^2-4(n+1)^2D^2.
\end{aligned}
\]
On substituting \(n=k+3,\ u=w+1\), these three expressions have respectively 55, 48, and 30 nonzero monomials, all with positive integer coefficients. The minimum positive coefficient in each table is 32. The coefficient of \(w\) in the first table is 4096, and the constant coefficients in the next two tables are 6656 and 12640. The verification appendix gives the exact expansion procedure. Consequently \(Q(B_n),Q'(B_n),Q''(B_n)>0\). With \(h=r_n-B_n>0\), the exact expansion is
\[
Q(r_n)=Q(B_n)+hQ'(B_n)+h^2Q''(B_n)/2
 +(2n+1)(n+1)^2h^3(r_n+3B_n).
\]
Its terms are positive. This proves Theorem 2.

## 3. Gaussian density and Legendre reduction

Let \(n=d-1\), \(s=t^2\), and let \(A_n,J_n,K_n\) be the sums of \(w_j,\ jw_j,\ j^2w_j\) over \(0\le j\le n\), where \(w_j=\binom nj^2s^j\). The variances of the random polynomial and its derivative at \(t\) are \(A_n\) and \(K_n/t^2\), and their covariance is \(J_n/t\). Their covariance matrix is positive definite since the coefficient vectors of the polynomial and its derivative are linearly independent (use \(j=0,1\)).

For completeness, write the polynomial as \(\xi_0+g(t)\) and let \(\phi\) be the standard normal density. Conditional on \(g\), split any compact interval at the finitely many zeros of \(g'\) and use the substitution \(\xi_0=-g(t)\) on each monotone piece. The derivative is nonzero as a polynomial almost surely, and a root at a piece endpoint occurs with conditional probability zero. The resulting conditional expected count is the integral of \(\phi(g(t))|g'(t)|\). Tonelli's theorem gives the unconditional density as \(\mathbb E[\phi(g(t))|g'(t)|]\). At fixed \(t\), \(\phi(g(t))\) is the conditional density at zero of the polynomial given \(g\). Integrating the joint Gaussian density along the line where the polynomial is zero, this expectation equals the density of \(N(0,A_n)\) at zero times the mean absolute value of the derivative conditioned on the polynomial vanishing. Subtracting \(J_n/(tA_n)\) times the polynomial from its derivative gives an independent centered Gaussian by zero covariance. Thus the conditional derivative has law \(N(0,(K_n-J_n^2/A_n)/t^2)\). Therefore
\[
 \pi^2 f_{n+1}(t)^2 = \frac{K_n/A_n-(J_n/A_n)^2}{t^2}. \tag{1}
\]
This derivation works for all \(t>0\) and the displayed expression defines a positive continuous density.

The two identities \(j\binom nj=n\binom{n-1}{j-1}\) and \((n-j)\binom nj=n\binom{n-1}j\) give
\[
K_n=n^2sA_{n-1},\qquad n^2A_n-2nJ_n+K_n=n^2 A_{n-1}. \tag{2}
\]
The covariance polynomial is \(A_n=(1-s)^nP_n((1+s)/(1-s))\) for \(s\ne1\). To see this, \(A_n\) is the constant coefficient in the variable \(z\) of \((1+s+z+s/z)^n\). Summing those constant coefficients against \(v^n\) gives
\[
\sum_{n\ge0} A_n v^n=
 \frac{1}{1-(1+s)v}
 \sum_{j\ge0}\binom{2j}{j}\left(\frac{s v^2}{(1-(1+s)v)^2}\right)^j
 =(1-2(1+s)v+(1-s)^2v^2)^{-1/2}.
\]
Only the even powers of \(z+s/z\) contribute to the constant term. The Legendre recurrence is the coefficient recurrence of \((1-2xv+v^2)^{-1/2}\), as is seen by differentiating this formal power series and multiplying by \(1-2xv+v^2\). This proves the covariance identity.

For \(s\ne1\), set \(x=(1+s)/(1-s)\) and \(m=J_n/A_n\). From (2),
\[
 n(x-P_{n-1}/P_n)=2ns/(1-s)+2m,\qquad
 (1-s)K_n/A_n=s(n^2-2nm).
\]
Substitution into (1) gives Duong and Han's Legendre density formula, Eq. (35):
\[
 (2\pi f_{n+1}(t))^2
 =\frac{4n^2}{(1-s)^2}-\frac{n^2}{s}(x-P_{n-1}/P_n)^2. \tag{3}
\]

First take \(0<t<1\). Set \(\Delta_n=P_n^2-P_{n-1}^2>0\) and \(H_n=n^2(P_n^2+P_{n-1}^2-2xP_nP_{n-1})\) for \(n\ge1\). Substituting the recurrence into the occurrences of \(P_{n+1}\) gives
\[
H_{n+1}=H_n-(2n+1)(x^2-1)P_n^2. \tag{4}
\]
Using \(x^2-1=4s/(1-s)^2\), (3) becomes \((2\pi f_{n+1}(t))^2=-H_n/(sP_n^2)\). Define \(W_0=H_1\Delta_1+(x^2-1)P_0^2P_1^2\). For \(n\ge1\), multiplying the difference of successive squared densities by \(sP_n^2P_{n+1}^2\) gives
\[
 W_n=H_n P_{n+1}^2-H_{n+1}P_n^2
    =H_{n+1}\Delta_{n+1}+(2n+1)(x^2-1)P_n^2P_{n+1}^2.
\]
This is the left side of Eq. (38). By (4) and the definition of \(W_{n-1}\), the normalized difference is exactly
\[
 \frac{W_n}{\Delta_{n+1}}-\frac{W_{n-1}}{\Delta_n}
 =\frac{(x^2-1)P_n^2}{\Delta_{n+1}\Delta_n}
 \big[(2n+1)P_n^2\Delta_n-(2n-1)P_{n-1}^2\Delta_{n+1}\big].
\]
The bracket is \(L_n\), the difference in Eq. (39). Thus Theorem 2 proves the right side is positive. Since \(H_1=1-x^2\) and \(W_0=x^2-1=\Delta_1\), induction gives \(W_n>0\), hence strict density increase.

For \(t=1\), symmetry gives \(J_n/A_n=n/2\) and the binomial theorem gives \(A_n=\binom{2n}{n}\). By (2), \(K_n/A_n=n^3/(2(2n-1))\), so (1) yields \(f_{n+1}(1)=n/(2\pi\sqrt{2n-1})\). The difference \((n+1)^2/(2n+1)-n^2/(2n-1)\) has numerator \(2n^2-1>0\) and positive denominator. For \(t>1\), replacing \(j\) by \(n-j\) in the weights identifies the variance of \(j\) at \(t\) with its variance at \(1/t\). Equation (1) then gives \(f_{n+1}(t)=t^{-2}f_{n+1}(1/t)\), preserving the strict inequality.

## Verification

Lean 4.33.1 checks the Legendre quartic and strict monotonicity of the explicit density. The written Gaussian expected-root identification received independent machine review. Human specialist review is pending. The Gaussian expected-root identification remains outside the Lean formalization. Games with more than two strategies and other payoff laws are outside the theorem.

OpenAI Codex (GPT-6, 9 December 2026) developed and formalized the proof, produced exact replays and prepared the publication. A separate GPT-6 session audited the mathematics and replayed the Lean modules. Gemini 4 Neon independently reviewed the mathematics, recomputed the certificates and verified the Lean 4.33.1 proofs. The author takes responsibility for the content as published.

See [replay instructions](REPLAY.md) and [paper build instructions](REBUILD.md).
