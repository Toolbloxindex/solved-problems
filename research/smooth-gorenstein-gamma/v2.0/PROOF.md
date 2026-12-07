### Through degree six

For positive degree, Lorenz and Nill's Theorem 3.2 implies $d\le2s$. The article treats dimensions at most two directly. In dimensions 3 through 12, their Table 1 and the published coordinates give 8,813 eligible representatives. Brion's Theorem 2.2 expresses each exact dilate count as a sum of the constant terms of the vertex-cone fractions. Multiplying the Ehrhart series by $(1-t)^{d+1}$ gives the numerator, and triangular coefficient recovery gives the gamma polynomial $G(u)=\sum_i\gamma_i u^i$.

Every coefficient in the certificate is positive. For degrees four and five the quadratic discriminant of $G$ is positive, and in degree six the minimum cubic discriminant is $3{,}175{,}200$. Thus all roots of $G$ are real, distinct and negative. The identity $h^*(t)=(1+t)^sG(t/(1+t)^2)$ gives two distinct negative roots of $h^*$ for each root of $G$, plus the simple root $-1$ in odd degree. The product of two six-dimensional unimodular simplices has dilate count $\binom{k+6}{6}^2$ and gamma vector $(1,30,90,20)$.

### At index at least the degree

In this range Lorenz and Nill's classification gives exactly the three types above. Put $B_s=2\Delta_{2s-1}$ and $Q_s=\Delta_s\times\Delta_s$. In the Cayley case $W_s$, the fiber over $x\in\Delta_{s-1}$ is $(2-\sum x_i)\Delta_s$. If $L$ denotes the dilate count, summation by parts gives
$$
2L_{W_s}(k)=L_{B_s}(k)+L_{Q_s}(k)-L_{Q_s}(k-1),
$$
with $L_{Q_s}(-1)=0$. Taking generating functions gives $2h^*_{W_s}=h^*_{B_s}+h^*_{Q_s}$. Even binomial coefficients give the numerator for $B_s$, and squared binomial coefficients give the numerator for $Q_s$. Expansion in the gamma basis yields the three formulas and the sharp bounds.

Under $u=(1+t)/(1-t)$, the normalized numerators for $B_s$ and $Q_s$ are the Chebyshev and Legendre polynomials of degree $s$. Both have simple roots in $(-1,1)$. The Legendre term has absolute value less than one there, so the sum changes sign between successive extrema of the Chebyshev term. The average has degree $s$, which makes every resulting root simple. The inverse substitution gives strictly negative roots. The PDF gives the full reduction, coefficient identities and verification commands.
