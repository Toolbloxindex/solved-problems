# Riesz capacity is superadditive on planar ellipse pairs for exponents between zero and one

Tomás Correia · 9 December 2026 · Version 1.0

## Theorem

Let $0<p<1$. For a compact set $K$, let $C_p(K)$ be the inverse $p$th root of the infimum of the $|x-y|^{-p}$ energy over Borel probabilities on $K$, with capacity zero if the infimum is infinite. If $K$ and $L$ are translates of linear images of the closed planar unit disk, then $C_p(K+L)\ge C_p(K)+C_p(L)$. If both capacities are positive, equality holds exactly when $L=cK+b$ for $c>0$ and $b\in\mathbb R^2$. If a summand is a point, equality holds.

This proves the ellipse-pair case of Conjecture 3 for the full planar exponent interval. Arbitrary planar compact pairs and the conjectured higher-dimensional range remain open. [Clark and Laugesen, Conjecture 3 and Theorem 13](https://arxiv.org/html/2611.19258v2#S1).

## Capacity from projections

Fix $0<p<1$, and put $J=[-1,1]$. The interval equilibrium measure $\nu$ has density proportional to $(1-u^2)^{(p-1)/2}$ on $J$. The interval formula is classical. Set $\delta=(1-p)/2$. For $|x|<1$ the substitution $u=(x-v)/(1-xv)$ gives
$$
\begin{aligned}
 \int_{-1}^1 |x-u|^{-p}(1-u^2)^{-\delta}\,du
 &= (1-x^2)^\delta
    \int_{-1}^1 \frac{|v|^{-p}(1-v^2)^{-\delta}}{1-xv}\,dv \\
 &= (1-x^2)^\delta
    \int_0^1\frac{t^{\delta-1}(1-t)^{-\delta}}{1-x^2t}\,dt
  = \mathrm B(\delta,1-\delta).
\end{aligned}
$$
The second equality pairs $v$ with $-v$ and sets $t=v^2$. In the last integral the geometric series has beta moments $\mathrm B(\delta+k,1-\delta)=\mathrm B(\delta,1-\delta)(\delta)_k/k!$, where $(a)_k=a(a+1)\cdots(a+k-1)$ and $(a)_0=1$. The binomial series sums the moments. For $x=1$, the substitution $t=(1-u)/2$ gives the same beta value directly. Reflection gives the value at $-1$.

After normalizing the density this shows that $\nu$ has constant potential on $J$. For any finite-energy probability $\eta$ on $J$, the cross energy of $\eta$ and $\nu$ equals the energy of $\nu$. The difference of their energies is therefore the energy of the signed measure $\eta-\nu$, which is nonnegative. Indeed, the inverse-power kernel is a positive mixture of the Gaussian kernels $e^{-s|x-y|^2}$, with measure $s^{p/2-1}\,ds/\Gamma(p/2)$. Each Gaussian is positive definite by its Gaussian Fourier transform. Interchanging the mixture and signed integrals is valid because the energy of the total variation is finite, as follows from the self energies and the finite cross energy. This proves the claimed minimization. Denote the minimum by $V_p(J)$. [Borodachov, Hardin and Saff, Proposition 4.6.1](https://doi.org/10.1007/978-0-387-84808-2).

Let $\sigma$ be normalized arc length on the unit circle, and let $P_\theta(x)=x\cdot\theta$ for a unit vector $\theta$. Define $c_p=\int|\theta_1|^{-p}\,d\sigma(\theta)$, which is finite and positive for $0<p<1$. By rotation invariance,
$\int |P_\theta(x-y)|^{-p}\,d\sigma(\theta)=c_p|x-y|^{-p}$, including the infinite value when $x=y$. Tonelli's theorem gives, for any Borel probability measure $\mu$ on the plane,
$$
 \iint |x-y|^{-p}\,d\mu(x)d\mu(y)
 =c_p^{-1}\int \iint |s-t|^{-p}\,d(P_{\theta\#}\mu)(s)d(P_{\theta\#}\mu)(t)\,d\sigma(\theta).
 \tag{1}
$$

Let $D$ be the closed unit disk and let $A$ be a real symmetric positive semidefinite $2\times2$ matrix. Any centered ellipse can be represented as $AD$, by taking the positive semidefinite square root of the linear image's matrix times its transpose. Inside $D$, put a probability density proportional to $(1-|x|^2)^{(p-2)/2}$, and denote its measure by $\rho$. This density is integrable since $(p-2)/2>-1$. Its projection onto any unit vector is $\nu$. To see this in the first coordinate, integrate in the second coordinate after scaling it by $\sqrt{1-u^2}$, which gives the factor $(1-u^2)^{(p-1)/2}$. Rotation invariance gives the other projections. The disk density is classical. [Riesz, Section 16, equation (1)](https://acta.bibl.u-szeged.hu/13487/1/math_009_001-042.pdf#page=16).

In direction $\theta$ the set $AD$ projects onto $|A\theta|J$, and $P_{\theta\#}(A_\#\rho)$ is a dilation of $\nu$ by $|A\theta|$. Thus for almost every $\theta$ when $A\ne0$ its projection has the minimum energy on the projected interval. Formula (1) shows both that every probability measure on $AD$ has at least the integrated minimum energy and that $A_\#\rho$ attains it. In particular,
$$
 V_p(AD)= \frac{V_p(J)}{c_p}\int |A\theta|^{-p}\,d\sigma(\theta).
 \tag{2}
$$
In rank one the exceptional perpendicular directions have zero angular measure, and the integral is finite by $p<1$. When $A=0$ the capacity is zero.

## Concavity on shape matrices

For $A\ne0$, put $T=\operatorname{tr}(A)/2$ and $v=((A_{11}-A_{22})/2,A_{12})$. Its eigenvalues are $T\pm |v|$, so $T>0$ and $0\le r=|v|/T\le1$. Upon diagonalizing $A$, the squared length of $A(\cos\phi,\sin\phi)$ is $T^2(1+r^2+2r\cos(2\phi))$. Put $a=p/2$, and let $\beta_a$ be the beta probability measure with parameters $a,1-a$ on $(0,1)$. Then
$$
 \int |A\theta|^{-p}\,d\sigma(\theta)
 = T^{-p}\int_0^1 (1-sr^2)^{-a}\,d\beta_a(s).
 \tag{3}
$$
For $r<1$, expand $(1+r e^{i\phi})^{-a}$ and its complex conjugate in absolutely convergent binomial series. The angular integral of their product is $\sum_{k\ge0}(a)_k^2r^{2k}/(k!)^2$. The beta measure has $k$th moment $(a)_k/k!$, so the right side of (3) yields the same series. At $r=1$ the beta integral passes to the limit by monotone convergence. The angular integral passes by dominated convergence. For $r\ge1/2$, the squared norm $1+2r\cos\phi+r^2$ is at least $1+\cos\phi$, whose power $-a$ is integrable because $2a=p<1$.

For $0<s<1$ define $G_s(A)=\sqrt{T^2-s|v|^2}$, with $G_s(0)=0$. On the positive semidefinite cone $G_s$ is homogeneous of degree one and superadditive. Indeed, it is $T$ times the strictly concave function $w\mapsto \sqrt{1-s|w|^2}$ evaluated at $w=v/T$ in the unit disk. For two nonzero matrices the superadditivity is strict when their normalized vectors $v/T$ differ. They agree only when the matrices are proportional.

For positive measurable functions $f$ with finite negative $p$th moment, write $M(f)=(\int f^{-p}\,d\beta_a)^{-1/p}$. This mean is increasing and superadditive. To prove superadditivity, apply convexity of $z^{-p}$ to the functions $f/M(f)$ and $g/M(g)$ with respective weights $M(f)/(M(f)+M(g))$ and $M(g)/(M(f)+M(g))$. The normalized sum has negative $p$th moment at most one. For the functions $G_s(A)$ all these moments are finite by (3). Equations (2) and (3) now give
$$
 C_p\bigl((A+B)D\bigr)
 \ge C_p(AD)+C_p(BD).
 \tag{4}
$$
Indeed, up to the fixed multiplier $(V_p(J)/c_p)^{-1/p}$, the capacity is $M(G_s(A))$. The pointwise strict inequality for $G_s$ when the matrices are nonzero and nonproportional gives a strict inequality for that mean.

For any $x\in D$, $(A+B)x=Ax+Bx$ belongs to $AD+BD$. Monotonicity and (4) give Theorem 1 after translating the centers to the origin. Proportional shape matrices achieve equality by homogeneity and convexity. A point summand acts by translation.

## A projection bound for general compact sets

Define $\mathcal Q_p(K)=c_p^{1/p}(\int V_p(P_\theta K)\,d\sigma(\theta))^{-1/p}$ for nonempty compact planar $K$. The projected energy is a measurable function of direction. Indeed, it is the infimum over $\mu\in\mathcal P(K)$ of the projected energy of $\mu$, since a probability on $P_\theta K$ lifts to $K$. One may lift by taking the smallest perpendicular coordinate on each nonempty compact fiber, a Borel function by compactness. The integrand in the projected energy is nonnegative and lower semicontinuous jointly in the direction and point pair. The energy is jointly lower semicontinuous by weak convergence of product measures and the Portmanteau theorem. Taking the infimum over the weakly compact space $\mathcal P(K)$ preserves lower semicontinuity here.

Equation (1) gives $C_p(K)\le \mathcal Q_p(K)$, and equation (2) gives equality on ellipses. The one-dimensional Brunn–Minkowski theorem, followed by superadditivity of the negative power mean with respect to $\sigma$, gives
$$
 \mathcal Q_p(K+L)\ge \mathcal Q_p(K)+\mathcal Q_p(L).
$$
The mean argument in Section 3 applies when both means are positive and finite, which makes the directional capacities positive almost everywhere. If one mean is zero, monotonicity of the directional capacity gives the inequality. The projection functional bounds the capacity of the sum from above, so a lower estimate for the capacity of that sum would require further information about the simultaneous minimization in (1). [Clark and Laugesen, Theorem 1](https://arxiv.org/abs/2611.17640v2).

## Verification

Written analytic proof with independent AI review. Human expert review and Lean kernel verification are pending. The numerical and integer checks are supplied in the companion replay archive.

OpenAI Codex (GPT-6, serving variant unspecified) developed the proof, code and draft. Gemini 4 Neon independently audited the proof and ran separate numerical checks. A further Codex session prepared the preprint and website summary. The author takes responsibility for the content as published.

Text and PDF are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Code is licensed under [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
