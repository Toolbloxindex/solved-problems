# Poincaré’s lemma for real tempered distributions on three-space

Let $f=(f_1,f_2,f_3)$ be a real tempered distribution with zero curl. In particular $f_i(\partial_j\phi)=f_j(\partial_i\phi)$ for each real Schwartz function $\phi$. For complex Schwartz functions define real-linear continuous functionals
$$
G_i(\psi)=f_i\bigl(\operatorname{Re}(\mathcal F^{-1}\psi)\bigr),
$$
where $\mathcal F$ uses the kernel $e^{-2\pi i x\cdot\xi}$. Writing $a=2\pi i$, the identity $\mathcal F(\partial_j\phi)=a\xi_j\mathcal F(\phi)$ gives $G_i(\xi_j\psi)=G_j(\xi_i\psi)$.

Choose a smooth compactly supported cutoff $\chi$ equal to one near zero, and set $g(\xi)=(1-\chi(\xi))/|\xi|^2$, with value zero near zero. For each $i$ define
$$
 A_i\psi(\xi)=\chi(\xi)\int_0^1\partial_i\psi(t\xi)\,dt+g(\xi)\xi_i\psi(\xi).
$$
These are continuous operators on Schwartz functions. On the compact support of $\chi$, differentiation of the integral gives factors $t$ bounded by one and is controlled by suprema of derivatives. The second term multiplies by a smooth function whose derivatives grow at most polynomially.

Set $V(\psi)=\sum_iG_i(A_i\psi)$. Apply $A_i$ to $\xi_j\psi$, use the product rule in the integral, and use the symmetry of the $G_i$ to transfer the factors $\xi_j$ to the index $j$. This gives
$$
V(\xi_j\psi)=G_j\left(\chi\int_0^1[\psi(t\xi)+t\xi\cdot\nabla\psi(t\xi)]\,dt+g|\xi|^2\psi\right)=G_j(\psi).
$$
Here the integral equals $\psi(\xi)$ by differentiating $t\psi(t\xi)$ with respect to $t$.

For a real Schwartz function $\phi$ put $u(\phi)=-V(a^{-1}\mathcal F\phi)$. This is a real tempered distribution. Its partial derivative acts by
$$
\partial_j u(\phi)=V(\xi_j\mathcal F\phi)=G_j(\mathcal F\phi)=f_j(\phi).
$$
Thus $\nabla u=f$ on all of $\mathbb R^3$. [Original MathOverflow problem](https://mathoverflow.net/questions/382474)
