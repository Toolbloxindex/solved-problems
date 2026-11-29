# The width operator and Conjecture 19


Let $`P(k)`$ be the degree-eight numerator polynomial in the printed $`u(k)/8`$, with leading coefficient $`25216`$ and constant term $`-90`$. The denominator contains $`(3k+1)^{\overline3}(4k+1)^{\overline4}`$. Expanding them and collecting the factors of $`k+1`$ gives the source factor

```math
u(k)=\frac{P(k)}{3(k+1)^2(2k-1)(2k+1)(3k+1)(3k+2)(4k-1)(4k+1)(4k+3)}.
```

The source nested sum $`b_n`$ is the unique sequence satisfying the separate OEIS order-three recurrence for all $`n\ge1`$ with initial values $`1,1,16`$. This verifies the operator-to-sum relationship stated by the authors. Its agreement with the actual count at every width remains open. [Separate OEIS recurrence](https://oeis.org/A181199/internal)

To prove the equivalence, put $`X_n=(-1)^n u(n)(5n)!/((3n)!(n!)^2)`$ and $`Y_n=(-1)^n v(n)(3n)!/(n!)^3`$. The nested sum gives

```math
b_{n+1}-b_n=-\tfrac{27}4 X_n\sum_{i=1}^{n-1}Y_i.
```

Write $`r(n)=X_{n+1}/X_n`$, $`q(n)=Y_{n+1}/Y_n`$ and $`h(n)=r(n+1)q(n)`$. Subtracting $`r(n)`$ times the difference at $`n`$ from the difference at $`n+1`$ gives $`-27X_{n+1}Y_n/4`$, whose next-term ratio is $`h(n)`$. If $`E`$ is the forward shift, the monic annihilator obtained in this way is $`(E-h(n))(E-r(n))(E-1)`$.

Let $`c_0,\ldots,c_3`$ be the signed OEIS coefficients in ascending shift order. The exact polynomial checks in the accompanying checker verify

```math
\begin{aligned}
c_0&=-c_3\,h(n)\,r(n),\\
c_1&= c_3\,[r(n+1)+h(n)(1+r(n))],\\
c_2&=-c_3\,[1+r(n+1)+h(n)].
\end{aligned}
```

These are the coefficients from the product above, with the shift on $`r(n)`$ included. The numerator and denominator degrees of $`r`$ are at most $`22`$, since those of $`u`$ are $`8,9`$ and the factorial ratio adds $`5`$ on each side. For $`q`$ the bound is $`40`$, since the degrees for $`v`$ are $`14,23`$ and the factorial ratio adds $`3`$ on each side. The second degree-eight denominator polynomial in the source's $`v(n)`$ is $`P(n+1)`$ by expansion. After clearing the common denominator for $`r(n),r(n+1),q(n)`$, each identity is a polynomial of degree at most $`108=24+22+22+40`$. Exact substitution at $`n=1,\ldots,109`$ therefore certifies every identity. The checker also verifies positivity of the coefficients of $`P(n+1)`$ and of the source degree-eleven polynomial translated by $`1`$, giving nonzero ratios and a positive $`c_3(n)`$ throughout $`n\ge1`$. The initial values of the source sum are $`1,1,16`$. Induction using the positive leading coefficient completes the equivalence.
