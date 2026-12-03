# Strict polylogarithm dominance on the cube-root ray above the threshold

## Source and exact scope

[MathOverflow problem](https://mathoverflow.net/questions/218158) (2015).

**Theorem.** Let $\omega=e^{2\pi i/3}$ and define
$$
f_k(z;s)=\frac1k\operatorname{Re}\bigl(\operatorname{Li}_{s+1}(z^k)^{1/(s+1)}\bigr)
$$
using the principal power. Suppose $c$ is the unique positive real number satisfying $f_1(\omega;c)=f_3(1;c)$. Then $f_1(r\omega;s)>f_3(r\omega;s)$ for every $s>c$ and $0<r<1$.

## Proof

### Integral ratios

Write $r=e^{-d}$ and, for $x>0$, set
$$
K_j(x)=\frac{e^{-jx}}{1-e^{-3x}}\quad (j=1,2,3),\qquad
U=K_1-K_2,\quad B=K_2-K_3.
$$
Write $M_{s,d}(K)=\int_d^\infty (x-d)^sK(x)\,dx$. The geometric series and the gamma integral give
$$
\frac{M_{s,d}(K_j)}{\Gamma(s+1)}
=\sum_{m\ge0}\frac{e^{-d(3m+j)}}{(3m+j)^{s+1}}.
$$
All integrals here are finite since $s>0$ and $d\ge0$. Put $C=M_{s,d}(K_3)/\Gamma(s+1)$ and
$$
Z_{s,d}=\frac{M_{s,d}(U)}{M_{s,d}(K_3)}\,\omega
-\frac{M_{s,d}(B)}{M_{s,d}(K_3)}.
$$
Grouping the polylogarithm series by residue classes and using $1+\omega+\omega^2=0$ gives $\operatorname{Li}_{s+1}(r\omega)=CZ_{s,d}$. Also $\operatorname{Li}_{s+1}(r^3)=3^{s+1}C$. Thus the desired comparison is equivalent to $\operatorname{Re}(Z_{s,d}^{1/(s+1)})>1$. The threshold equality says $\operatorname{Re}(Z_{c,0}^{1/(c+1)})=1$.

The weight at $(s,d)$ is the weight at $(c,0)$ multiplied by $(x-d)^s/x^c$ for $x>d$ and by zero for $x\le d$. This ratio is increasing, and strictly increasing for $x>d$. Normalizing against any positive kernel, the new average of a strictly increasing function is larger than the old average. To see this, the difference has the sign of the covariance of the ratio and the test function under the old law. That covariance is half the double integral of the product of their pairwise differences. It is positive here. A strictly decreasing test function reverses the inequality.

Apply this to $U/K_3=e^x(e^x-1)$ and $(U+2B)/K_3=(e^x+2)(e^x-1)$, both increasing, with kernel $K_3$. Apply it also to the decreasing ratio $B/U=e^{-x}$ with kernel $U$. The first two comparisons show that the positive imaginary part of $Z_{s,d}$ and the magnitude of its negative real part both increase. The third shows that the argument decreases, since the argument is that of $\omega-M_{s,d}(B)/M_{s,d}(U)$. Thus $|Z_{s,d}|>|Z_{c,0}|$ and $0<\arg Z_{s,d}\le\arg Z_{c,0}$.

### The principal power

Let $a=1/(s+1)$, $b=1/(c+1)$, and $\theta=\arg Z_{c,0}$. The threshold gives $|Z_{c,0}|^b\cos(b\theta)=1$. Since $0<b<1$ and $0<\theta<\pi$, this implies $0<b\theta<\pi/2$. Concavity of $\log\cos$ on this range, and its value zero at zero, yield $\cos(a\theta)\ge\cos(b\theta)^{a/b}$. Reducing the argument to that of $Z_{s,d}$ only increases the cosine. Increasing the modulus strictly gives
$$
\operatorname{Re}(Z_{s,d}^a)>
|Z_{c,0}|^a\cos(b\theta)^{a/b}=1.
$$
This proves the inequality.

## Lean statements

- `OMA.S_mo_218158.main` assumes a unique positive threshold and states the strict inequality at each interior radius. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030014/results/mo-218158/statement.lean).
- `OMA.solution` proves the comparison through integral ratios and principal powers. [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030014/results/mo-218158/proof.lean).
