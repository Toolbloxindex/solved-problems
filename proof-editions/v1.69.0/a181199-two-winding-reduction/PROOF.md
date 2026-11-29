# Replacing the inner sum by the three-row count

Let $`a_{k,n}`$ count the $`k\times n`$ bijective fillings with the four source increases. Write $`M_k(n)=(kn)!/(n!)^k`$ and let $`u,v`$ be the factors in Kauers and Koutschan's published Conjecture 19, including the rising factorials. With $`P`$ the degree-eight numerator polynomial from [PROOF.md](SOURCE-OPERATOR.md), define

```math
\begin{aligned}
N(n)={}&126+1791n+7385n^2-463n^3-58923n^4-126792n^5\\
       &-131892n^6-107088n^7-55376n^8-12608n^9,\\
R(n)={}&\frac{N(n)}{54(n+1)^2(2n-1)(2n+1)P(n)}.
\end{aligned}
```

The exact source width recurrence is equivalent to the following first-order assertion about the actual counts:

```math
a_{5,n+1}-a_{5,n}
=-u(n)M_5(n)\left(\frac{a_{3,n}}{2M_3(n)}+\frac{27}{4}R(n)\right)
\qquad(n\ge1).
```

The equivalence below transforms the known formal solution of the recurrence. The assertion for the actual five-row counts remains open. [Conjecture 19](https://arxiv.org/html/2303.02793#S6.SS4) · [OEIS operator](https://oeis.org/A181199/internal)

## Exact reduction

Sun's Theorem 1 for exactly three rows and every width $`n\ge1`$ reads

```math
a_{3,n+1}+a_{3,n}=J(n)M_3(n),\qquad
J(n)=\frac{7n+1}{2(n+1)^2(2n-1)(2n+1)},\qquad a_{3,1}=1.
```

This is his binomial right-hand side after cancelling factorials. [Sun, 24 June 2015, Theorem 1](https://arxiv.org/pdf/1506.07256)

Put $`\chi_n=(-1)^n M_3(n)`$, $`G_n=(-1)^n a_{3,n}`$, and $`t_k(n)=M_k(n+1)/M_k(n)`$. Then $`G_{n+1}-G_n=-J(n)\chi_n`$. The key arithmetic identity is

```math
v(n)=-\frac{2}{27}J(n)-t_3(n)R(n+1)-R(n).
```

To check it, multiply by $`(n+1)^2(n+2)^2(2n-1)(2n+1)(2n+3)P(n)P(n+1)`$. Each side becomes a polynomial of degree at most 20 after cancelling the factorial ratio $`t_3(n)=3(3n+1)(3n+2)/(n+1)^2`$. The exact verifier tests 21 distinct positive integers. The positive-width denominator factors are nonzero, using the positivity check for $`P`$ in the source factorization.

Multiplying by $`\chi_n`$ makes the identity

```math
\chi_n v(n) = \frac{2}{27}(G_{n+1}-G_n)
                    +R(n+1)\chi_{n+1}-R(n)\chi_n.
```

The constant at width one vanishes because $`G_1=-1`$, $`\chi_1=-6`$, $`R(1)=-1/81`$. Hence the inner sum of Conjecture 19 is exactly $`\tfrac{2}{27}G_n+R(n)\chi_n`$. Multiplying it by the negative outer factor $`27(-1)^n u(n)(5n)!/(4(3n)!(n!)^2)`$ gives the displayed mixed first-order assertion. The initial value $`a_{5,1}=1`$, together with this first-order identity, characterizes the nested sum. The source operator also characterizes it using initial values $`1,1,16`$, by [PROOF.md](SOURCE-OPERATOR.md). This proves the equivalence. The arithmetic reduction and the actual winding counts match through base width 30. At base width three the predicted increment is $`985-16=969`$. [Exact checker](https://github.com/Toolbloxindex/solved-problems/blob/v1.69.0/results/a181199-two-winding-reduction/check_mixed_height.py)

## The next certificate with two sum indices

Use the row sets and $`\mathcal D_2`$ of [WINDING-FORMULA.md](WINDING-FORMULA.md). Define the normalized two-index expression

```math
S_n=\frac{(n!)^5}{2}
 \left(\mathcal D_2(R_1)+\mathcal D_2(R_2)-\frac{\mathcal D_2(R_0)}{n!}\right).
```

Set $`g_n=a_{3,n}/M_3(n)`$, $`d_n=(4n-1)/(4n-2)`$ and $`k_n=1/[8(2n-1)^2]`$. Since $`a_{2,n}=\mathop{\mathrm{Cat}}\nolimits_{n-1}`$, the winding identity gives $`a_{5,n}/M_5(n)=S_n-d_ng_n+k_n`$. The index $`n-1`$ on the Catalan number is essential. Using $`t_3(n)g_{n+1}+g_n=J(n)`$, the remaining identity for $`n\ge2`$ becomes

```math
\begin{aligned}
t_5(n)S_{n+1}-S_n
={}&-\left(d_n+\frac{t_5(n)d_{n+1}}{t_3(n)}+\frac{u(n)}2\right)g_n\\
   &+\frac{t_5(n)d_{n+1}}{t_3(n)}J(n)-t_5(n)k_{n+1}+k_n-\frac{27}{4}u(n)R(n).
\end{aligned}
```

The base step at width one is zero by direct substitution. The proposed attack is to seek a certificate for this two-index identity, retaining the single-index $`g_n`$ term on the boundary.
