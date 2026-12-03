# Every curl-free tempered vector distribution on three-space has a tempered potential

## Source and exact scope

Kosh M. Woldfrid asked whether the distributional Poincaré lemma holds when both the field and the potential are required to be tempered. The checked result is for real distributions on all of $\mathbb R^3$. A scalar tempered distribution is a continuous real-linear functional on real Schwartz functions, and $\partial_j T$ acts on a test function $\varphi$ by $-T(\partial_j\varphi)$. [MathOverflow 382474 (2021)](https://mathoverflow.net/questions/382474).

**Theorem.** For every real tempered vector distribution $f=(f_1,f_2,f_3)$ on $\mathbb R^3$ with $\operatorname{curl} f=0$, there is a real scalar tempered distribution $u$ with $\partial_j u=f_j$ for all three coordinates.

## Proof

### Continuous operators on the Fourier side

Write $M_j\psi(\xi)=\xi_j\psi(\xi)$ for coordinate multiplication on complex Schwartz functions. Choose a smooth real bump $h$ equal to one on $[-1,1]$ and zero outside $(-2,2)$, and set
$$
\chi(\xi)=h(|\xi|^2),\qquad \eta(\xi)=h'(|\xi|^2),\qquad
g(\xi)=-2\int_0^1 t\,\eta(t\xi)\,dt .
$$
Integrating the derivative of $h(t^2|\xi|^2)$ gives $|\xi|^2 g(\xi)=1-\chi(\xi)$, also at $\xi=0$.

For a Schwartz function $\psi$, the radial average $R_m\psi(\xi)=\int_0^1 t^m\psi(t\xi)\,dt$ is smooth. Differentiating $l$ times in $\xi$ under the integral gives integrands $t^{m+l}D^l\psi(t\xi)$, bounded by $\sup_y\|D^l\psi(y)\|$. The bounds on each derivative justify differentiation by dominated differentiation and give the same supremum bound on the derivative of the average. Applied to $\eta$ this shows that $g$ and all its derivatives are bounded. Multiplication by $g(\xi)\xi_i$ is therefore continuous on Schwartz space by the product rule and the weighted derivative seminorms. Likewise multiplication of $R_m\psi$ by $\chi$ gives a continuous operator from Schwartz space to itself. For every weight $|\xi|^k$ and derivative order $l$, the product rule bounds the output seminorm by a constant depending on $\chi,k,l$ times the maximum of the unweighted derivative seminorms of $\psi$ of orders at most $l$.

Define continuous real-linear test operators by
$$
A_i\psi=\chi R_0(\partial_i\psi)+g\,\xi_i\psi,\qquad
C_i\psi=\chi R_1(\partial_i\psi)+g\,\xi_i\psi,\qquad B\psi=\chi R_0\psi.
$$
The product rule, with $\xi_j$ at $t\xi$ equal to $t\xi_j$, yields
$$
A_i M_j\psi=\delta_{ij} B\psi+M_j C_i\psi .
$$
Also $B\psi+\sum_i M_i C_i\psi=\psi$. In fact the integrals in its left side combine to $\chi(\xi)$ times the integral of the derivative of $t\psi(t\xi)$, which is $\chi(\xi)\psi(\xi)$. The other terms give $g(\xi)|\xi|^2\psi(\xi)=(1-\chi(\xi))\psi(\xi)$.

### The potential

Write $\mathcal F$ for the Fourier transform with kernel $e^{-2\pi i x\cdot\xi}$ and $a=2\pi i$. On complex Schwartz functions it is a continuous linear isomorphism satisfying $\mathcal F(\partial_j\varphi)=aM_j\mathcal F\varphi$. Set $G_i(\psi)=f_i(\operatorname{Re}\mathcal F^{-1}\psi)$. These are continuous real-linear functionals. By the transform identity,
$$
\operatorname{Re}\mathcal F^{-1}(M_j\psi)
=\partial_j\operatorname{Re}\mathcal F^{-1}(a^{-1}\psi).
$$
Zero curl says $f_i(\partial_j\varphi)=f_j(\partial_i\varphi)$ for all real tests, as follows by expanding the three curl components. Thus $G_i(M_j\psi)=G_j(M_i\psi)$.

Put $V(\psi)=\sum_i G_i(A_i\psi)$. The product-rule identity, symmetry and resolution of the identity give
$$
V(M_j\psi)=G_j(B\psi)+\sum_iG_i(M_jC_i\psi)
=G_j\!\left(B\psi+\sum_iM_iC_i\psi\right)=G_j(\psi).
$$
For real $\varphi$, write $\varphi_{\mathbb C}$ for the same test viewed as complex-valued and define $u(\varphi)=-V(a^{-1}\mathcal F\varphi_{\mathbb C})$. It is a continuous real-linear functional. Finally
$$
-u(\partial_j\varphi)
=V(M_j\mathcal F\varphi_{\mathbb C})
=G_j(\mathcal F\varphi_{\mathbb C})=f_j(\varphi).
$$
This is the required distributional gradient.

## Lean statements

`OMA.S_mo_382474.main` states the tempered gradient conclusion and `OMA.solution` constructs $u$. The proof uses `radial_ftc` for radial integration, `from_radial_test_operators` for the functional identity, and `productRule` and `resolution` for the two test-operator formulas. [Audited statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030012/results/mo-382474/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030012/results/mo-382474/proof.lean).
