# Strict opposite-place spectral bounds for one-dimensional state-integral cocycles with positive exponent

An explicit opposite-place spectral bound gives unit moduli for the figure-eight arithmetic spectra when the hyperbolic matrix has trace at most seven.

## Result

Let $\gamma\in\mathrm{SL}_2(\mathbb Z)$ have trace greater than $2$ and let $\varepsilon>1$ be its expanding eigenvalue. For integers $A,B$ with $B>0$ and $A(A-B)\ne0$, let $r$ be the rank of the one-dimensional state-integral cocycle. Each arithmetic eigenvalue at the attracting fixed point $\lambda$ satisfies

$$
 |\sigma(\lambda)|\le\sqrt\varepsilon\,(1-\varepsilon^{-L})^{1/L}<\sqrt\varepsilon,
 \qquad L=4^{r-1},
$$

under every embedding $\sigma$ sending $\varepsilon$ to $\varepsilon^{-1}$. In the figure-eight family, the conjugated characteristic polynomial has the form $X^2-uX+1$ with $u$ real. If $N=\operatorname{tr}\gamma-2$, then $|u|\le(N-1+\varepsilon^{-1})/\sqrt N$. Both moduli lie strictly between $\varepsilon^{-1/2}$ and $\varepsilon^{1/2}$ and equal one when $N\le5$.

## Source and scope

Garoufalidis, Radchenko and Wheeler ask for a half-integral-power law in Conjecture 1.1 and propose modulus one for the state-integral family after equation (8). This result sharpens their outer spectral bound for positive exponents. For the figure-eight family, the half-integral-power law reduces to $|u|\le2$. That inequality remains open for arbitrary positive-trace hyperbolic matrices. [Conjecture 1.1, Theorem 1.2 and equation (8)](https://arxiv.org/pdf/2611.12257v1)

## Proof

The positive-power arithmetic trace formula of Garoufalidis, Radchenko and Wheeler, Theorem 1.2 and equation (7), is a normalized sum over the row-lattice quotient of order $N_n=\varepsilon^n+\varepsilon^{-n}-2$. At the other real place, Stark reciprocity gives modulus one at each nonzero class. At zero, the finite quantum dilogarithm has conjugated modulus $\varepsilon^{-n/2}$. The Gaussian factors have modulus one. For exponent $B>0$, this gives
$$
 |\sigma(p_n)|\le \frac{N_n-1+\varepsilon^{-Bn/2}}{\sqrt{N_n}}
 \le \varepsilon^{n/2}(1-\varepsilon^{-n}).
$$

Divide the conjugated eigenvalues by one of maximal modulus. Write the phases of the other nonzero ratios in turns. Among $4^{r-1}+1$ consecutive multiples of this vector of phases, two lie in the same quarter-turn box. Their difference gives $1\le n\le4^{r-1}$ for which the real parts of all normalized powers are nonnegative. The distinguished power contributes exactly one. Taking the $n$th root of the trace bound gives the claimed strict radius, since $(1-\varepsilon^{-n})^{1/n}$ increases with $n$.

In the figure-eight case, the signed residue calculation in the paper identifies the arithmetic traces with the determinant-one normalization of the Wronskian of Garoufalidis and Zagier. The normalization follows the trace identity in §3.2 of the source and tracks the eta multiplier. It yields $p_2=p_1^2-2$. Reflection and Stark reciprocity pair the nonzero terms of the conjugated trace by complex conjugation. The origin and denominator contribute real values, so the trace $u$ is real. Newton's identity now gives $X^2-uX+1$, and the $n=1$, $B=2$ trace estimate gives
$$
 |u|\le D=\frac{N-1+\varepsilon^{-1}}{\sqrt N},\qquad N=\operatorname{tr}\gamma-2.
$$
Both roots have modulus one when $D\le2$. Otherwise their moduli lie in $[R^{-1},R]$ with $R=(D+\sqrt{D^2-4})/2$. The inequality $D<\sqrt N<\sqrt\varepsilon+1/\sqrt\varepsilon$ excludes the endpoints in this family. For $N\le5$ the bound gives $D<2$, so both moduli equal one. This includes the previously published Example 1.3. The paper gives the complete contour calculation and the proof of its convergence.

## Verification

The written proof has received independent machine review. Human expert review and Lean kernel verification are pending. Python 3.14.4 checks 600 phase congruences exactly and compares two numerical evaluations at three nonreal inputs. A separate script checks strip coverage for 431 matrices and 3,436 classes and evaluates nine real fixed points. The quadrature uses binary64 without certified enclosures. [Replay](REPLAY.md)

## References

- Stavros Garoufalidis, Danylo Radchenko and Campbell Wheeler, *Real quadratic fields and finite quantum dilogarithms II*, Conjecture 1.1, Theorem 1.2, (8) and Example 1.3. [arXiv v1](https://arxiv.org/abs/2611.12257v1)
- Danylo Radchenko and Campbell Wheeler, *Real quadratic fields and finite quantum dilogarithms I*, Proposition 2 and Theorem 2. [arXiv v2](https://arxiv.org/abs/2609.21892v2)
- Danylo Radchenko and Campbell Wheeler, *Stark units for real quadratic fields and reciprocity laws*, Proposition 7. [Hexagon v1](https://hexagonmath.org/2610.00186v1)
- Stavros Garoufalidis and Don Zagier, *Knots and Their Related $q$-Series*, (4.2) and (5.2). [SIGMA](https://doi.org/10.3842/SIGMA.2023.082)

- Stavros Garoufalidis and Campbell Wheeler, *Modular $q$-holonomic modules*, Lemma 5.4 and §5.5. [arXiv v1](https://arxiv.org/abs/2203.17029v1)

## Credits and license

The source conjecture is due to Stavros Garoufalidis, Danylo Radchenko and Campbell Wheeler. OpenAI Codex (GPT-6, 8 December 2026) developed the argument, wrote the replays, prepared the article and independently reviewed the proof in a separate session. The author takes responsibility for the content as published. Text and PDF under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and code under [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
