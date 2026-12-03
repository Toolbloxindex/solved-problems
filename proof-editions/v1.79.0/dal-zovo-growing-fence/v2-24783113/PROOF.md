# Exact counts and bounded-excess asymptotics for Dal Zovo’s two-cell strips

## Source and exact scope

Dal Zovo’s 2026 problem asks for explicit generating functions and asymptotics for growing families of strips. This theorem concerns the printed two-cell rows translated by $(1,-1)$. [Dal Zovo, §2.2, equations (2), (4)–(6), and §4](https://arxiv.org/html/2605.29520v1)

**Theorem.** For $r\ge1$, let $d=2r$ and use Dal Zovo's printed diagram with two cells per row, translated by $(1,-1)$ between consecutive rows. Let $f_d(m)$ count the surjective words of length $m$ in its cells for which every occurrence of a strictly smaller cell in coordinatewise order precedes every occurrence of a larger cell. The empty diagram has one empty word.

Put $H_d(t)=\sum_{s\ge0}f_d(d+s)t^s/(d+s)!$. With $a=t/2$ and $v^2=w e^t-a^2$, the exact series is
$$
\sum_{r\ge0} H_{2r}(t) w^r
=\frac{e^a}{\cos v+a\mathrm{sinc}v},
\qquad \mathrm{sinc} v=\frac{\sin v}{v}.
\tag{1}
$$
Both $\cos v$ and $\mathrm{sinc}v$ are entire functions of $v^2$, with $\mathrm{sinc}0=1$. To recover the ordinary series in cells and exponential series in labels, put $w=t^2 z^2$.

For $t\ge0$, define $k=k(t)\in[\pi/2,\pi)$ by $-k\cot k=a$ and set
$$
\lambda(t)=\frac{e^a}{\sqrt{k^2+a^2}},\qquad
L(t)=\log\lambda(t),\qquad
C(t)=\frac{2\lambda(t)k^2}{k^2+a^2+a}.
\tag{2}
$$
For an integer $s\ge0$ choose the unique $t\ge0$ solving $tL'(t)=s/d$ and put $y=L'(t)$. For every fixed real $B\ge0$ there is the relative equivalent
$$
f_d(d+s)\sim
\frac{(d+s)!}{s!}\,
 C(t)\lambda(t)^d(dy)^s e^{-s}
 \left(1+\frac{tL''(t)}{y}\right)^{-1/2}
\tag{3}
$$
uniformly over integers $0\le s\le Bd$ as even $d\to\infty$. Uniformity means that the supremum of the absolute difference between the ratio and $1$ tends to zero.

## Proof

### From chronological words to an integral

The two cells in row $i$ are $A_i=(i,-i)$ and $B_i=(i,1-i)$. Direct comparison gives $A_i<B_i$ and $A_i<B_{i+1}$ whenever the indicated cells exist. These are all strict comparisons. In the order $B_1,A_1,B_2,A_2,\ldots,B_r,A_r$ they form a path with alternating peaks and valleys. We also use an odd path of the same kind, with a singleton treated as a valley.

Fix a positive multiplicity for each cell, with respective sizes $b_1,\ldots,b_d$ and sum $m$. Give each of the $m$ occurrences an independent uniform point of $[0,1]$ and read their cell names in increasing point order. Every word with the given multiplicities has probability $\prod_i b_i!/m!$. For a valley take $x_i$ to be its largest point and for a peak take $x_i$ to be one minus its smallest point. The variables are independent, each with density $b_i x_i^{b_i-1}$. The chronological condition, up to a null boundary, is $x_i+x_{i+1}\le1$ at every edge. Let $K_d\subseteq[0,1]^d$ be this domain and $S=\sum_i x_i$. Dividing the probability by the word weight and summing over multiplicities gives
$$
\frac{f_d(d+s)}{(d+s)!}
=\int_{K_d}\sum_{\substack{b_1+\cdots+b_d=d+s\\b_i\ge1}}
 \prod_i\frac{x_i^{b_i-1}}{(b_i-1)!}\,dx
=\frac{1}{s!}\int_{K_d}S^s\,dx,qquad
H_d(t)=\int_{K_d}e^{tS}\,dx .
\tag{4}
$$
In particular $H_1(t)=(e^t-1)/t$ with the continuous value at zero. The other singleton convention gives the same integral.

### The generating function

For each fixed real $t$, let $u$ be small, and let $g(x)$ be the series for all path lengths of the integral in (4) with a preceding coordinate $x$. Splitting at its first new coordinate yields
$$
g(x)=1+u\int_0^{1-x}e^{ty}g(y)\,dy,
\qquad g(0)=\sum_{d\ge0}H_d(t)u^d .
$$
The series converges uniformly for $|u|e^{\max(t,0)}<1$. Differentiation gives $g'(x)=-u e^{t(1-x)}g(1-x)$ and hence
$$
g''+t g'+u^2e^t g=0,\qquad
g(1)=1,\qquad g'(0)=-u e^t .
$$
Writing $g(x)=e^{-ax}h(x)$ gives $h''+v^2 h=0$ with $v^2=u^2e^t-a^2$. If $A=g(0)$, the initial derivative of $h$ is $aA-u e^t$. Imposing $h(1)=e^a$ gives
$$
g(0)=\frac{e^a+u e^t\mathrm{sinc}v}{\cos v+a\mathrm{sinc}v}.
\tag{5}
$$
Taking the terms of even degree in $u$ proves (1). The denominator at $u=0$ is $e^a$. The coefficient of $u$ in (5) is the singleton in (4). At $t=0$, the even generating function is $\sec\sqrt w$, giving the classical count of ordinary alternating permutations. The two-cell chain gives $f_2(m)=m-1$ for $m\ge2$. For four cells the first four counts are $5,32,131,438$ at lengths $4,5,6,7$.

For another exact check, put $U_d=f_d(d)$ for even $d$. Differentiate (1) at $t=0$ with $w=u^2$. The resulting series is $(\sec u+(u-u^{-1})(\sec u)')/2$. Its $u^d$ coefficient gives
$$
f_d(d+1)=\frac{(d+1)^2 U_d-U_{d+2}}{2}.
$$

### The leading pole and its prefactor

Write $D(w,t)=\cos v+a\mathrm{sinc}v$. For real $t$ near any nonnegative compact interval we have $a>-1$. Every zero of $D$ gives a nonzero solution $b(x)=\cos(vx)+a\sin(vx)/v$ to
$$
-b''=v^2b,\qquad b'(0)=a b(0),\qquad b(1)=0 .
$$
Integration against the conjugate of $b$ gives
$$
v^2\int_0^1|b|^2\,dx=\int_0^1|b'|^2\,dx+a|b(0)|^2 .
$$
The right side is strictly positive, using $|b(0)|^2\le\int_0^1|b'|^2\,dx$ if $a<0$. Thus $v^2$ is positive real and the roots are among the positive solutions of $-k\cot k=a$. For $a\ge0$ the first root is in $[\pi/2,\pi)$ and the second in $[3\pi/2,2\pi)$. The equation has exactly one root in each such half-period, since the derivative of $-k\cot k$ is $(k-\sin k\cos k)/\sin^2 k>0$. For $-1<a<0$ the first root is in $(0,\pi/2)$ and the second in $(\pi,3\pi/2)$. The roots stay simple and vary analytically as $t$ passes through zero by the implicit function theorem. At the first root, $k^2+a^2+a=k(k-\sin k\cos k)/\sin^2 k>0$.

The smallest zero in $w$ is $w_0=e^{-t}(k^2+a^2)=\lambda(t)^{-2}$ and the next is a strictly larger positive $w_1$. At the first zero,
$$
w_0 D_w(w_0,t)
=-\frac{(k^2+a^2)\sin k}{2k^3}(k^2+a^2+a).
$$
The pole of (1) therefore contributes $C(t)/(1-w/w_0)$, with $C=-e^a/(w_0D_w(w_0,t))$. The identity $\sin k=k/\sqrt{k^2+a^2}$ yields (2). Subtract the pole and apply the Cauchy estimate on $|w|=\sqrt{w_0w_1}$. On every compact real interval in $(-2,\infty)$ the subtracted function is uniformly bounded on these circles, and $w_0/w_1$ is uniformly smaller than one. The resulting estimate along even $d$ is
$$
H_d(t)=C(t)\lambda(t)^d(1+O(q^d)),
\qquad 0<q<1,
\tag{6}
$$
with both constants uniform on the chosen interval. At zero this gives $\lambda(0)=2/\pi$ and $C(0)=4/\pi$, as the pole of the secant series also shows.

### Extracting coefficients uniformly

By (4), $d^{-1}\log H_d$ is convex. By (6), its pointwise limit is $L$, so $L$ is convex. Differentiation of (2) using $-k\cot k=t/2$ gives
$$
\alpha=L'(0)=\frac12-\frac{2}{\pi^2}>0,
\qquad v_0=L''(0)=\frac{12}{\pi^4}-\frac{1}{\pi^2}.
$$
Consequently $tL'(t)$ is continuous, strictly increasing from zero, and at least $t\alpha$ for $t\ge0$. The parameter required in (3) exists and lies in $[0,B/\alpha]$ throughout the quoted range.

Give $K_d$ the probability density $e^{tS}/H_d(t)$ with respect to volume. Along any sequence $t\to t_0\in[0,B/\alpha]$, the moment generating functions of $Z=(S-dy)/\sqrt d$ converge in a neighborhood of zero to those of a centered Gaussian with variance $L''(t_0)$. Indeed, for real $u$ the function is
$$
e^{-u\sqrt d y}\frac{H_d(t+u/\sqrt d)}{H_d(t)}
\longrightarrow \exp\bigl(u^2 L''(t_0)/2\bigr).
$$
This follows by (6) on a slightly larger compact interval and Taylor expansion of $L$. Thus $Z$ converges in distribution, with the point mass at zero allowed when the variance vanishes.

Using $s=dty$, the integral for $s$ in (4), divided by $H_d(t)(dy)^se^{-s}$, is the tilted expectation of
$$
\exp\left(s\log\frac{S}{dy}-t(S-dy)\right).
$$
At $s=0$ the expectation equals one. At $s>0$ the integrand is taken as zero when $S=0$ and is bounded by one because $\log(1+b)\le b$. On every fixed bounded interval of $Z$ the exponent equals $-tZ^2/(2y)+O(d^{-1/2})$ uniformly for the parameters above, since $y\ge\alpha$. Tightness and convergence in law give the limit $(1+t_0 L''(t_0)/L'(t_0))^{-1/2}$. This argument also applies along sequences with $t_0=0$ and any mixture of $s=0$ and $s>0$. The limiting factor is positive and continuous on the compact parameter interval. If uniform relative convergence failed, a sequence with error bounded away from zero would admit a subsequence with convergent $t$, contradicting this calculation. Combining with (6) proves (3).

The fixed-excess approximation has a quantifiable boundary. Suppose $s/\sqrt d\to c\ge0$. Then
$$
\frac{f_d(d+s)}{U_d(\alpha d^2)^s/s!}
\longrightarrow
\exp\!\left(\frac{c^2}{2}\left(1+\frac{v_0}{\alpha^2}\right)\right).
\tag{7}
$$
To see this, put $p=s/d$. Then $t=p/\alpha+O(p^2)$ and
$$
L(t)-L(0)-ty+p\log(y/\alpha)=\frac{v_0}{2\alpha^2}p^2+O(p^3).
$$
The log of $(d+s)!/(d!d^s)$ tends to $c^2/2$ by summing $\log(1+j/d)$ for $1\le j\le s$. The two remaining prefactor ratios tend to one. In particular the fixed-excess equivalent holds for $s=o(\sqrt d)$ and misses a positive constant factor when $s$ is of order $\sqrt d$ with a positive limiting coefficient.

## Verification

[Verification record](https://github.com/Toolbloxindex/solved-problems/blob/v1.79.0/results/dal-zovo-growing-fence/WrittenVerification.json) · [Independently reviewed written proof](https://github.com/Toolbloxindex/solved-problems/blob/v1.79.0/results/dal-zovo-growing-fence/PROOF.md) · [Companion checks](https://github.com/Toolbloxindex/solved-problems/blob/v1.79.0/results/dal-zovo-growing-fence/check_counts.py)
