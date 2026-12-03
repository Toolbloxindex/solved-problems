# A counterexample to low-exponent Hilbert transform boundedness

## Source and exact scope

[Bazin's MathOverflow problem (2017)](https://mathoverflow.net/questions/262378) asks about bounds from $L^p$ to $L^q$ for the Hilbert transform on the real line when both exponents are below one. The formulation uses complex-valued spaces for Lebesgue measure and the $L^2$ Fourier transform with forward exponential $e^{-2\pi i x\xi}$. On an $L^2$ input, the prescribed output has Fourier transform equal almost everywhere to the input transform multiplied by $\operatorname{sign}(\xi)$. Agreement of outputs means equality almost everywhere. The overall sign difference in the source's singular-integral convention does not affect a bound.

**Counterexample.** There do not exist $p,q\in(0,1)$, a complex-linear map $T:L^p(\mathbb R)\to L^q(\mathbb R)$ and a finite $C\ge0$ such that $\|Tf\|_q\le C\|f\|_p$ for all $f\in L^p$ and such that for every $f\in L^p\cap L^2$ there is $g\in L^2$ with
$$
Tf=g\text{ a.e.},\qquad \widehat g(\xi)=\operatorname{sign}(\xi)\widehat f(\xi)\text{ a.e.}
$$
In each case the input $f=\mathbf 1_{[0,1]}$ prevents agreement.

## Proof

The test input $f$ belongs to $L^p$, $L^2$ and $L^1$, since its support has measure one and its nonzero value is one. If $T$ existed, the agreement condition would supply a $g\in L^2$ equal almost everywhere to $Tf$. In particular $g\in L^q$. On the set $\{|g|\le1\}$, we have $|g|\le |g|^q$, including at zero. On $\{|g|>1\}$, we have $|g|\le |g|^2$. Both dominating powers are integrable, so $g\in L^1$.

For an $L^1$ function $h$, the Fourier integral is continuous by dominated convergence, using $|h|$ as a bound for the integrand. If $h$ also belongs to $L^2$, its Fourier integral agrees almost everywhere with its $L^2$ Fourier transform. In the checked argument, both transforms are locally integrable and are compared against every smooth compactly supported test function $\phi$. Testing the $L^2$ transform against $\phi$ gives $\int h\,\widehat\phi$ by the Fourier transform identity for distributions. Testing the Fourier integral gives the same answer by Fubini, since the double integral of the absolute value is bounded by $\|h\|_1\|\phi\|_1$. Equality against all such test functions gives equality almost everywhere.

Apply this to $f$ and $g$. Their continuous Fourier integrals satisfy $\widehat g=\widehat f$ almost everywhere on $(0,\infty)$ and $\widehat g=-\widehat f$ almost everywhere on $(-\infty,0)$. Each equality holds everywhere on the indicated half-line because its failure set is open and every nonempty open set in $\mathbb R$ has positive measure. By continuity at zero, $\widehat g(0)=\widehat f(0)=-\widehat f(0)$, so $\widehat f(0)=0$. But at zero the Fourier integral is $\int f=1$. The contradiction uses agreement and the output space, so in particular it rules out the asserted bounded extension.

## Lean statements

`OMA.S_mo_262378.IsHilbertTransform` defines agreement by the sign Fourier multiplier. `OMA.S_mo_262378.main` states existence of the bounded extension, and `OMA.disproof` negates it with the indicator of the unit interval. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030006/results/mo-262378/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030006/results/mo-262378/proof.lean)
