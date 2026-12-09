# Exact ℓ² norms and maximizing frequencies of sampled diagonal Riesz-transform differences

In every integer dimension at least two, we determine the norm on square-summable lattice sequences of convolution with the difference of two distinct diagonal second-order Riesz kernels sampled on the nonzero lattice points. The absolute Fourier multiplier is largest exactly at the two frequencies obtained by placing a half period in one of the selected coordinates and zero in all others. The norm is one plus a positive one-dimensional theta integral, strictly exceeds the continuous norm of one, and strictly increases with dimension. The analytic proof uses Poisson summation and monotonicity from the Jacobi product and has undergone independent AI mathematical review.

## Result

For every integer $d\ge 2$, let $T_d$ be convolution on $\mathbb Z^d$ with $\Gamma(d/2+1)(n_1^2-n_2^2)/(\pi^{d/2}|n|^{d+2})$ for $n\ne 0$, and zero coefficient at the origin. Put $A(t,x)=\sum_{n\in\mathbb Z} e^{-tn^2}e^{inx}$, $q(t)=A(t,0)$ and $h(t)=\sqrt{t/\pi}\,q(t)$ for $t>0$. Then
$$
\|T_d\|_{\ell^2\to\ell^2}
=1+\int_0^\infty (h(t)^d)'\left(1-\frac{A(t,\pi)}{q(t)}\right)dt>1.
$$
This norm strictly increases with $d$. Off the origin, the continuous representative of the absolute Fourier multiplier reaches its maximum exactly at $(0,\pi,0,\ldots,0)$ and $(\pi,0,0,\ldots,0)$ modulo $2\pi$. Permuting the two selected coordinates gives the corresponding result for any diagonal difference.

## Source and scope

Bañuelos and Kim proposed equality with the continuous norm in Conjecture 1.4, equation (1.23). Tang and Xu proved failure in large dimensions. Their lower bound evaluates the half-period point. Theorem 1 proves this point is a global maximizer and gives the exact norm in every dimension. The exact norms for other exponents lie outside the theorem.

## Proof

### The multiplier

Let $B(t,x)=-\partial_t A(t,x)$. The Mellin representation of the kernel gives the multiplier

$$
 M_d(\theta)=\pi^{-d/2}\int_0^\infty t^{d/2}
 \big(B(t,\theta_1)A(t,\theta_2)-A(t,\theta_1)B(t,\theta_2)\big)
 \prod_{i=3}^d A(t,\theta_i)\,dt. \tag{1}
$$

To justify (1), first integrate on $[a,b]\subset(0,\infty)$, where the Gaussian series can be integrated termwise. For the small-time integral, put $P(v)=v_1^2-v_2^2$. Differentiating the Poisson formula for a Gaussian gives

$$
 \sum_{n\in\mathbb Z^d}P(n)e^{-t|n|^2}e^{in\cdot\theta}
 =-\left(\frac\pi t\right)^{d/2}\frac1{4t^2}
 \sum_{k\in\mathbb Z^d} P(\theta+2\pi k)e^{-|\theta+2\pi k|^2/(4t)}.
$$

The trace terms in the two Gaussian derivatives cancel. The integral of each dual term in (1) from $0$ to $1$ is $-P(v)|v|^{-2} e^{-|v|^2/4}$ for $v=\theta+2\pi k\ne0$, with zero used at $v=0$. Since $|P(v)|\le |v|^2$, the integrals of the termwise absolute values are bounded by a Gaussian sum which converges uniformly on $[-\pi,\pi]^d$. At large times the Gaussian series and its derivatives converge exponentially to their constant terms, and the bracket in (1) is $O(e^{-t})$ uniformly in $\theta$. These bounds hold for every truncated integral. On compact frequency sets away from the origin, the small-time integral tends uniformly to zero as its upper endpoint tends to zero, since there $|\theta+2\pi k|$ is bounded below for every $k$ and the Gaussian tails are summable. Thus (1) is bounded and continuous off the origin. Dominated convergence for the truncated integrals identifies its Fourier coefficients with the sampled kernel, because $\int_0^\infty t^{d/2}e^{-t|n|^2}dt=\Gamma(d/2+1)/|n|^{d+2}$ for $n\ne0$. For finitely supported inputs, convolution with the sampled kernel has multiplier $M_d$ because it has these Fourier coefficients. Boundedness of $M_d$ therefore gives a unique bounded extension by density. Plancherel gives $\|T_d\|_{\ell^2\to\ell^2}=\operatorname{ess\,sup}|M_d|$.

### Reduction to a coordinate axis

For fixed $t>0$, Jacobi's product is

$$
 A(t,x)=\prod_{m=1}^\infty(1-e^{-2mt})
 \big(1+2e^{-(2m-1)t}\cos x+e^{-2(2m-1)t}\big).
$$

This is positive and strictly decreasing on $[0,\pi]$. The same monotonicity in $x$ holds for $b(t,x)=B(t,x)/A(t,x)=-\partial_t\log A(t,x)$. Indeed, each $x$-dependent term of this logarithmic derivative is

$$
 (2m-1)\frac{2u(c+u)}{1+2uc+u^2},\qquad u=e^{-(2m-1)t},\quad c=\cos x,
$$

whose derivative with respect to $c$ is $(2m-1)2u(1-u^2)/(1+2uc+u^2)^2>0$. All differentiated products and sums converge locally uniformly for $t>0$. [Walker, equation (4)](https://doi.org/10.6028/jres.117.017)

By evenness in each coordinate and by interchanging coordinates 1 and 2, the absolute value reduces to $M_d(\theta)$ with $0\le\theta_1\le\theta_2\le\pi$ and with the other coordinates in $[0,\pi]$. The integrand in (1) is nonnegative in this chamber. If $\theta_1=\theta_2$, the multiplier is zero. Otherwise replacing $\theta_1$ and all passive coordinates by zero increases the integrand, strictly if any of the replaced coordinates is nonzero. This follows by writing the bracket as $A(t,\theta_1)A(t,\theta_2)\big(b(t,\theta_1)-b(t,\theta_2)\big)$. It remains to maximize $M_d(0,y,0,\ldots,0)$ for $0<y\le\pi$.

### The axis maximum

Write $r_y(t)=A(t,y)/q(t)$. Formula (1) on the axis becomes

$$
 M_d(0,y,0,\ldots,0)=\int_0^\infty h(t)^d r_y'(t)\,dt.
$$

The Gaussian Poisson formula gives $h(t)=\sum_{k\in\mathbb Z}e^{-\pi^2k^2/t}$. Thus $h(t)\to1$ as $t\downarrow0$ and $h'(t)>0$ at every $t>0$. The same Poisson formula gives $r_y(t)\to0$ as $t\downarrow0$ for each fixed $y\in(0,\pi]$. From the direct theta series, $r_y(t)-1=O(e^{-t})$ and $h(t)=O(\sqrt{t})$ at infinity. Integrate by parts with $r_y-1$ on a compact interval and then take both endpoint limits. This gives

$$
 M_d(0,y,0,\ldots,0)=1+\int_0^\infty (h(t)^d)'(1-r_y(t))\,dt.
$$

For convergence near zero, use $(h^d)'=O(t^{-2}e^{-\pi^2/t})$ and $0\le1-r_y\le1$. At infinity, differentiating $h(t)=\sqrt{t/\pi}\,q(t)$ and using $q(t)=1+O(e^{-t})$ and $q'(t)=O(e^{-t})$ gives $(h^d)'(t)=O(t^{d/2-1})$. The Jacobi product shows $1-r_y(t)$ is positive and strictly increasing in $y\in(0,\pi]$. This proves the claimed maximizers, and continuity at them identifies the maximum with the essential supremum. The integral is positive there, and $d h(t)^{d-1}h'(t)$ strictly increases with $d$ since $h(t)>1$. This proves the norm and dimension claims.

## Verification

Written analytic proof with independent AI mathematical review. Human specialist review and Lean formalization remain pending. The theorem covers the directly sampled diagonal difference on square-summable sequences. Exact norms for other exponents and for the sampled off-diagonal transform lie outside its scope.

## References

- [Bañuelos and Kim (2026), Theorem 1.1 and Conjecture 1.4, equation (1.23)](https://arxiv.org/pdf/2504.18739v2#page=6)
- [Tang and Xu (2026), Theorem 1.4](https://arxiv.org/pdf/2609.09770v1#page=6)
- [Tang and Xu (2026), §5.2, half-period lower bound](https://arxiv.org/pdf/2609.09770v1#page=21)
- [Walker (2012), equation (4), Jacobi product](https://doi.org/10.6028/jres.117.017)

## Credits and license

OpenAI Codex developed the proof, code and exposition. Gemini 4 Neon independently reviewed the analytic argument and cross-checked the multiplier with separate numerical code. The author takes responsibility for the content as published.

The text and PDF are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The replay code is licensed under [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
