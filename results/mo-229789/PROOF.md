# Invertibility of strip-analytic Fourier multipliers with two half-line weights

Let $m$ and $1/m$ be analytic and bounded on a neighborhood of a closed strip of positive half-width about the real axis, with bounds on that strip. Then the unweighted $L^2$ Fourier multiplier with symbol $m$ extends to a bounded invertible operator on each $L^2$ space with density $(1+x^2)^{\gamma_-}$ for $x<0$ and $(1+x^2)^{\gamma_+}$ for $x\ge0$, for arbitrary real $\gamma_-,\gamma_+$. The extension agrees on the intersection with unweighted $L^2$.

## Proof

Take unit intervals $I_j=[j,j+1)$ for integers $j$, and choose $\eta>0$ less than the half-width. For smooth functions $f,g$ compactly supported in $I_j,I_i$ respectively, use Plancherel to write the unweighted pairing as

$$
\langle M_m f,g\rangle=\int_{\mathbb R}m(\xi)\widehat f(\xi)\overline{\widehat g(\xi)}\,d\xi.
$$

Shift the contour to imaginary part $\eta$ if $i>j$, or $-\eta$ if $i<j$. The analytic integrand uses $\overline{\widehat g(\bar z)}$ in the second factor. The vertical integrals tend to zero because the Fourier transforms of the compactly supported smooth functions decay rapidly along horizontal strips. On the shifted line the two transforms are transforms of $f$ and $g$ multiplied by real exponentials of opposite signs. By Cauchy–Schwarz and Plancherel, with constants depending on the strip bound and $\eta$,

$$
|\langle M_m f,g\rangle|\le C e^{-2\pi\eta|i-j|}\|f\|_2\|g\|_2.
$$

The possible unit interval difference in the exponent is absorbed in $C$. The estimate also holds for $i=j$ by the unweighted multiplier bound, and extends by density to inputs and tests supported in the corresponding intervals.

On $I_j$ the square root of the weight is comparable to $w_j=(1+|j|)^{\gamma}$, where $\gamma$ is the exponent for the corresponding half-line. The ratios $w_i/w_j$ are bounded by a fixed power of $1+|i-j|$ times a constant. For indices on the same side use the triangle inequality for $1+|i|$ and its reciprocal ratio. For opposite signs, both $1+|i|$ and $1+|j|$ are bounded by $1+|i-j|$. Thus the sequence whose $i$th term is $w_i\|1_{I_i}M_m f\|_2$ is bounded termwise by a convolution of $w_j\|1_{I_j}f\|_2$ with an absolutely summable sequence, since exponential decay absorbs the polynomial ratio. The $\ell^1$–$\ell^2$ convolution bound gives boundedness in the weighted norm.

Apply the same argument to $1/m$. Both operators extend by density from compactly supported inputs. On the intersection of weighted and unweighted $L^2$ they agree with the original unweighted multipliers: truncation to bounded intervals converges in both norms, and both limits agree locally in $L^2$. The two operators are inverses there by multiplication of their Fourier symbols. Their inverse identities extend to all of the weighted space by continuity.

[Source problem on MathOverflow](https://mathoverflow.net/questions/229789)
