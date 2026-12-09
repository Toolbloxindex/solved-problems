For a tuple pair with equal entry sums and greatest common divisor one, define
`[m]_q!` as the product of the first $m$ geometric sums in $q$. The scaled
ratio $D_n(a,b;q)$ is the product of the factorials indexed by $na_i$ divided
by the product indexed by $nb_j$. Landau's criterion says the floor difference
$\sum_i\lfloor a_i x\rfloor-\sum_j\lfloor b_j x\rfloor$ is nonnegative for each
$x\ge0$. At scale $n$, its value at $n/d$ is the exponent of the cyclotomic
factor of order $d\ge2$. This gives an integer polynomial.

### An admissible family

Use the signed products of central Gaussian binomials from *A q-rious
counterexample*, Eq. (2). For $N=2^k$ the normalized exponent of the central
binomial of index $m$, for $1\le m\le4N$, is
$\mathbf 1_{m=1}-\mathbf 1_{m\le N}\mu(m)/m+1/(4kN)$, where $\mu$ is the
Möbius function. Clearing denominators and cancelling common factorials leaves
a balanced pair with an entry equal to $1$ and largest entry $8N$. Thus the
pairs are coprime and distinct. The uniform Davenport estimate bounds the
Möbius weighted part of the floor difference. A positive contribution from
the last term dominates the possible error for all sufficiently large $k$.
The paper gives the details at the jump points.

### A strict modulus comparison

Set $z=(198+40i)/203$, write $z=e^{-\lambda}$ with $\Re\lambda>0$, and compare
$|D_n(a,b;e^{-\lambda/n})|$ with $D_n(a,b;e^{-\Re\lambda/n})$.
For each fixed pair, the logarithmic gap divided by the scale and the common
denominator of the exponents tends to a linear combination of integrals of
$\log(|1-e^{-\lambda t}|/(1-e^{-\Re\lambda t}))$. Next let $k$ tend to infinity.
A divisor sum and a geometric tail estimate reduce the sign of the resulting
limit to a finite rational calculation. The independently reproduced bounds
put it above $0.69$.

For each sufficiently large fixed $k$ the strict modulus comparison then
holds at every sufficiently large $n$. The factor $1+q$ contributes a
vanishing term to the normalized gap and the same strict comparison holds
after smoothing. By the triangle inequality, a polynomial with all
coefficients nonnegative cannot satisfy that comparison. Both polynomials
have endpoints equal to $1$, so a negative coefficient also rules out
unimodality. See the paper for the full estimates and the arithmetic replay.

## Verification

The source archive contains the full written proof. The replay archive
contains two exact calculations that certify the strict sign inequality
and a floating-point quadrature cross-check. The result has independent
machine review. Human expert review and Lean kernel verification remain
pending.

Third-party Lean provenance for the scale-one result is
[iZafiro/q-rious-counterexample (MIT license)](https://github.com/iZafiro/q-rious-counterexample).
