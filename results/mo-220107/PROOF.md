# Two vertical-line samples determine the coefficients of a Dirichlet polynomial supported on $\{1,2\}$

## Source and exact scope

The source problem asks whether the values of a Dirichlet series $F(s)=\sum_{n\ge 1}a(n)n^{-s}$ at $s=\tfrac{1}{2}+im$ for every integer $m$ suffice to recover its coefficients. The catalogue credits davidlowryduda for the problem. [MathOverflow problem](https://mathoverflow.net/questions/220107)

In the special case where all coefficients outside $\{1,2\}$ vanish, the samples at $s=\tfrac{1}{2}$ and $s=\tfrac{1}{2}-i$ suffice. Use $n^{-s}=\exp(-s\log n)$, with the real natural logarithm. For $F(s)=a(1)+a(2)2^{-s}$, set $A=a(1)$ and $B=2^{-1/2}a(2)$. The two samples are $A+B$ and $A+B\exp(i\log 2)$. The normalization is invertible because $2^{-1/2}\ne 0$.

The Lean theorem states that any two pairs of complex normalized coefficients that agree at both samples must agree in both entries. The proof below gives the recovery formula for this two-term case.

The Lean statement comes from the upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`, with the credit “statement submitted by @Genbox”. The Lean proof credits @Toolbloxindex.

**Theorem.** For all $A,B,C,D\in\mathbb C$, if

$$
A+B=C+D
\qquad\text{and}\qquad
A+B\exp(i\log 2)=C+D\exp(i\log 2),
$$

then $A=C$ and $B=D$.

## Proof

Write $t=\log 2$ and $z=\exp(it)$. Since $2>1$, we have $t>0$. The bound $\log x<x-1$ for positive real $x\ne 1$ gives $t<1$. Since $\pi>3$, we have $0<t<\pi$ and therefore $\sin t>0$.

The imaginary part of $\exp(w)$ is $\exp(\operatorname{Re}w)\sin(\operatorname{Im}w)$. At $w=it$, this gives $\operatorname{Im}z=\sin t>0$. Since $1$ has imaginary part zero, $z\ne 1$.

Subtracting the first sample equality from the second gives $Bz-B=Dz-D$, hence

$$
(B-D)(z-1)=0.
$$

Since $z-1\ne 0$ and the complex numbers have no zero divisors, $B=D$. Substituting into the first equality and cancelling the common summand gives $A=C$.

For recovery, let $u=F(\tfrac{1}{2})$ and $v=F(\tfrac{1}{2}-i)$. Subtracting $u=A+B$ from $v=A+Bz$ gives $v-u=B(z-1)$. Dividing by $z-1$ and undoing the normalization gives

$$
a(1)=u-\frac{v-u}{z-1},
\qquad
a(2)=\sqrt{2}\,\frac{v-u}{z-1}.
$$

## Lean statements

- `OMA.S_mo_220107.main` states uniqueness of the normalized coefficients for the two sample expressions. [Lean statement](statement.lean)
- `OMA.solution` proves that uniqueness statement. [Lean proof](proof.lean)
