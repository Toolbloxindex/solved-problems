# A computer-assisted census and multiplier count for Erdős’s largest-term problem

Review draft for version 2 of Tomás Correia’s [computer-assisted census](https://doi.org/10.5281/zenodo.24875798), 5 December 2026 UTC. See [Stage 2](STAGE-2.md) for reproduction and claim status.

**Abstract.** We certify the complete census of 398 pairs below the strict cutoff \(m<10^{3000}\) in Erdős’s largest-term problem. The count comes from intervals of odd multipliers, with at most two boundary multipliers per sufficiently large convergent. The same estimate identifies the weighted continued-fraction sum that controls the claimed logarithmic growth bound. The census is computer-verified and the derivation is machine-reviewed.

## Results

**Theorem 1 (exact computation).** There are exactly **398** ordered pairs of integers \((m,n)\) with \(3\le m<10^{3000}\), \(n\ge1\),
\[
 2(m-2)^n<(m-1)^n,\qquad \sum_{k=1}^{m-1} k^n>m^n. \tag{1}
\]
The nested exact counts are 50 for \(m<10^{399}\) and 130 for \(m<10^{1000}\). Thus 268 pairs have \(10^{1000}\le m<10^{3000}\). The theorem uses both strict inequalities and places the cutoff only on \(m\).

**Theorem 2 (multiplicity and the logarithmic bound).** Let \(p_j/q_j=[0;a_1,\ldots,a_j]\) be the regular convergents of \(L=\log 2\), starting at \(p_0/q_0=0/1\). Let \(J\) consist of even \(j\) with positive even \(p_j\) and odd \(q_j\). For \(j\in J\), \(q_j\ge10^6\), the number of positive odd \(t\) giving a solution via \((m,n)=((tq_j+3)/2,tp_j/2)\) is
\[
 C\sqrt{a_{j+1}}+E_j,\qquad |E_j|<4,\qquad
 C=\tfrac12\left(\sqrt{L/3}-\sqrt{4L(25/12-3L)}\right)>0. \tag{2}
\]
Write \(N(X)\) for the number of pairs satisfying (1) with \(m\le X\). Then
\[
 N(X)=O(\log X)\quad\Longleftrightarrow\quad
 \sum_{\substack{j\in J\\q_j\le Q}}\sqrt{a_{j+1}}=O(\log Q). \tag{3}
\]
The same equivalence holds for the count of distinct \(m\le X\) with a witness \(n\) when the second inequality is weak, which is the form considered by Best and te Riele. Their argument for Theorem 7 counts reduced convergents and leaves their multiplicities uncontrolled. Equation (3) supplies the condition those multiplicities must satisfy. The condition and the infinitude question remain unresolved here.

## Proof of the reduction and of Theorem 2

Put \(s=2m-3\), \(r=2n/s\), and \(R_s=\sum_{i\ge1}s^{-2i}/(2i+1)\). The logarithm of \((s+1)/(s-1)\) equals \(2(1+R_s)/s\) by the power series for \(\operatorname{atanh}\), so the first inequality says \(r(1+R_s)>L\). For real \(u\) let \(F_m(u)=\sum_{k=1}^{m-1}(k/m)^u\), and let \(\kappa_m\) be its unique positive root of \(F_m(u)=1\), by strict decrease and continuity. Use \(\gamma_m=m(s/2-\kappa_m/L)\) and \(\gamma_0=25/12-3L\). Mehdi-Nezhad and Rahimi prove \(\gamma_m>0\) for all integers \(m\ge3\), and \(-87/m<\gamma_m-\gamma_0<116/m\) for \(m\ge10^5\). [Uniform estimates, Theorems 6.6 and 5.5](https://arxiv.org/html/2610.39315v2)

Thus any pair, even with \(F_m(n)\ge1\), has \(r<L\). It satisfies
\[
 0<s^2(L-r)< B(s):=\frac{Ls^2 R_s}{1+R_s}
 \le L\left(\frac13+\frac{1}{5(s^2-1)}\right)<\frac14. \tag{4}
\]
The last bound uses \(s\ge3\) and \(L<25/36\). Also the possible interval for \(n\) is \((Ls/(2(1+R_s)),Ls/2)\), of length \(B(s)/(2s)<1/(8s)\). Hence each \(m\) gives at most one integer \(n\) in either variant.

Let \(t=\gcd(2n,s)\), which is odd. Reducing \(r\) only decreases its denominator, and Legendre's criterion using (4) makes the reduced fraction the convergent \(p_j/q_j\), with \(j\in J\) because it lies below \(L\). Conversely, the displayed parametrization from \((j,t)\) defines integers and has exactly that gcd. Set \(D_j=\alpha_{j+1}+q_{j-1}/q_j\), where \(\alpha_{j+1}=[a_{j+1};a_{j+2},\ldots]\). The convergent determinant gives \(q_j(q_jL-p_j)=1/D_j\) and \(a_{j+1}<D_j<a_{j+1}+2\). In particular \(s^2(L-r)=t^2/D_j\), and a candidate in (1) must have \(4t^2<a_{j+1}+2\). This is the continued-fraction reduction of Proposition 8 with the quarter bound (4). [Two-sided criterion, §5](https://arxiv.org/html/2611.28637v1#S5)

For an eligible \(j\) and any positive odd \(t\) with \(s=tq_j\ge3\), membership is equivalent to
\[
 A(s)<t^2/D_j<B(s),\qquad
 A(s)=\frac{4L\gamma_{(s+3)/2}}{1+3/s}. \tag{5}
\]
Use a weak left endpoint in (5) for \(F_m(n)\ge1\). Indeed, \(m(s/2-n/L)=(1+3/s)t^2/(4LD_j)\) and monotonicity of \(F_m\) compares this to \(\gamma_m\). Write \(A=4L\gamma_0\) and \(B=L/3\). For \(q_j\ge10^6\) we have \(m\ge10^5\) and
\[
 |A(s)-A|<\frac{1000}{s},\qquad |B(s)-B|<\frac{1}{s^2}. \tag{6}
\]
For the first bound, the error is at most \(4L(116/m+3\gamma_0/(s+3))\). For the second, use \(0<s^2R_s-1/3\le1/(5(s^2-1))\) and \(R_s\le1/(3(s^2-1))\) in (4). The rational bracket \(0.69314718<L<0.69314719\), obtained from the positive atanh series below, gives \(1/100<A<1/50<B<1/4\) and \(0<\gamma_0<1/100\).

Consider either endpoint \(c=A\) or \(c=B\). Whenever the corresponding comparison in (5) differs from its fixed-threshold version with \(c\), including a possible equality, we have \(|t^2/D_j-c|\le1000/(tq_j)\). That bound is at most \(0.001<c/2\), so \(t\ge\sqrt{cD_j/2}\). Factoring the difference of squares gives
\[
 |t-\sqrt{cD_j}|
 \le\frac{1000D_j}{tq_j(t+\sqrt{cD_j})}
 \le\frac{1000\sqrt2}{cq_j}<\frac14. \tag{7}
\]
Each endpoint band has at most one odd integer. With the cutoff imposed, the number of odd integers in the fixed-threshold interval differs from half its length by at most 1 (the odd lattice has spacing 2). Therefore for \(q_j\ge10^6\) and any \(X\ge3\) the pair count at that index differs by at most 3 from
\[
 \frac12\left[\min\!\left(\sqrt{BD_j},\frac{2X-3}{q_j}\right)-\sqrt{AD_j}\right]_+ . \tag{8}
\]
Taking the full index gives (2) since \(0<\sqrt{D_j}-\sqrt{a_{j+1}}<1\) and \(0<C<1\).

The number of eligible indices with \(q_j\le Q\) is \(O(\log Q)\) by Fibonacci growth. There are finitely many indices with \(q_j<10^6\), and at each only finitely many multipliers by (4). Equation (2) gives the upper direction in (3) because every pair with \(m\le X\) has \(q_j\le2X-3\). For the converse, put \(y_j=\sqrt{a_{j+1}}\). Every solution of a given index has \(m\le2q_jy_j\) since (4) yields \(t^2<(a_{j+1}+2)/4\le a_{j+1}\). If \(N(X)=O(\log X)\), then (2) implies \(Cy_j\le 4+N(2q_jy_j)=O(1+\log q_j+\log y_j)\). Absorbing \(\log y_j\) into the left for large \(y_j\) shows \(y_j=O(\log q_j)\). Thus a single cutoff \(X=KQ\log Q\), with fixed sufficiently large \(K\), includes the complete contributions of the large indices with \(q_j\le Q\). Summing (2) and bounding this sum of counts by \(N(KQ\log Q)\) proves the reverse direction, since both this count and the accumulated additive errors are \(O(\log Q)\). The proof applies to the weak variant because (4), (7) and the uniqueness in \(m\) hold for it too.

## Exact computation for Theorem 1

For the strict cutoff \(m<10^e\), the integer condition is \(tq_j\le2\cdot10^e-5\). The regular continued fraction is generated by taking common Euclidean quotients of two rational endpoints for \(L\). The endpoints come from \(L=2\operatorname{atanh}(1/5)+2\operatorname{atanh}(1/7)\), with integer fixed-point rounding bounds and a geometric tail for each series. The first denominator above \(2\cdot10^e-5\) supplies the last next quotient, and subsequent denominators grow. At large eligible \(j\), the algorithm encloses each square root in (8) in a rational interval of width at most \(1/2\), computed by integer square roots. Extending each interval by \(1/4\) on either side suffices by (7). The open interval between the two resulting closed bands yields a block of certain odd multipliers. Each band can contain at most one odd multiplier because its width is at most 1. Count the block by integer division, then evaluate the remaining multipliers in the bands individually. Small \(q_j\) use the explicit multiplier cap and direct enumeration. The cap and the cutoff may be applied throughout. See [`code/stage2_bulk.py`](code/stage2_bulk.py) and the per-index certificates in [`data/stage2/`](data/stage2/).

For single-multiplier checks, the baseline exact generator uses direct integer powers when \(m<10^5\). Otherwise it encloses the strict first sign by the Gregory-series estimate and the second sign by Theorem 5.5 with rational arithmetic, aborting on unresolved signs. Its proof is in [the stage 1 report](REPORT.md). An independent replay uses a different log series and direct atanh bounds on the first sign. It exhausts small \(m\) separately and verifies each remaining power-sum sign using a separately derived geometric-moment error bound, with independent enumeration of the quarter-cap candidates. [Independent expansion](redteam/ANALYTIC-CHECK.md) · [Replay](code/stage2_checks.py)

## Historical scope and verification

Paul Erdős posed Advanced Problem 4347 in *American Mathematical Monthly* 56 (1949), p. 343. Marc R. Best and Herman J. J. te Riele gave 33 examples in *On a conjecture of Erdős concerning sums of powers of integers*, NW 23/76 (May 1976), §4. Their Theorem 7 (§5, printed p. 12) uses Legendre's criterion (Appendix (A7), printed p. 14) on \((2m-3)/n\). It counts the resulting reduced convergents via Fibonacci growth. Different inputs can give the same reduced fraction, since \((2m-3)/n=2q_j/p_j\) for every \(t\) of the index. The certified \(j=108\) contains both \(t=1\) and \(t=3\). This proves noninjectivity in the claimed domain. It gives no counterexample to the logarithmic order of growth itself. [Erdős](https://doi.org/10.2307/2306056) · [Best–te Riele, Theorem 7](https://ir.cwi.nl/pub/9046/9046D.pdf#page=16) · [Mehdi-Nezhad–Rahimi, Theorem 9](https://arxiv.org/html/2611.28637v1#Thmtheorem9)

Theorem 1 is an exact computer-assisted census. Theorem 2 is a written derivation from the cited analytic results. Both are machine-reviewed only. Human expert and Lean kernel verification remain pending. The 130-pair project result was published on 5 December 2026 under DOI `10.5281/zenodo.24875798` and is carried forward here. The 50-pair census is credited to the external authors and independently reproduced. An OpenAI Codex session produced the reduction, software, replay, literature assessment and text. This version is an internal review draft.
