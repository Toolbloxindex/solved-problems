# Compressed apolar algebras of general arrangements of six or more lines

Tomás Correia · Independent researcher · 8 December 2026 · Version 1.0

## Abstract

Let $F$ define a general arrangement of $d$ lines in $\mathbf P^2$ over an infinite or sufficiently large field of characteristic zero or greater than $d$. We prove that $A_F$ is compressed for every $d\ge 6$. A roots-of-unity specialization gives factorial Hankel blocks in the middle catalecticant. In the exceptional even-degree characteristics, a two-parameter deformation gives a nonzero mixed coefficient of the determinant. This proves the ternary case of Buczyński, Teitler and Woo's Conjecture 6.1.

## 1. Introduction

A product of linear forms lies in a proper subvariety of the space of forms in three or more variables and sufficiently large degree. The Hilbert function of its apolar algebra measures how independent its derivatives remain under this factorization constraint. For general arrangements, Buczyński, Teitler and Woo determine the Hilbert function through degree $d=2n-1$ and conjecture compressedness for $d\ge 2n$. They report ternary experiments through degree 28. [Buczyński, Teitler and Woo, Theorem 1.1, pp. 2–3](https://arxiv.org/pdf/2610.34517v1#page=2) · [Conjecture 6.1, p. 20](https://arxiv.org/pdf/2610.34517v1#page=20)

In characteristic zero, DiPasquale, Flores and Peterson prove a lower bound of three on the initial apolar degree for arrangements of at least six lines in combinatorially general position. Their six-line examples include uniform arrangements with middle apolar rank six. The result below concerns the generic Hilbert function on the arrangement parameter space. [DiPasquale, Flores and Peterson, Proposition 4.10, p. 7](https://arxiv.org/pdf/2002.04818v1#page=7) · [Theorem 5.1(*), p. 9](https://arxiv.org/pdf/2002.04818v1#page=9)

**Theorem 1.** Let $d\ge 6$ and let $k$ be an infinite or sufficiently large field of characteristic zero or greater than $d$. For the product $F$ of $d$ general linear forms in $k[x,y,z]$, put $A_F=k[X,Y,Z]/\operatorname{Ann}(F)$, where $X,Y,Z$ act by partial differentiation. Then
$$
\dim_k (A_F)_i=\min\!\left\{\binom{i+2}{2},\binom{d-i+2}{2}\right\}\qquad(0\le i\le d).
$$
In particular, $\operatorname{indeg}\operatorname{Ann}(F)=\lfloor d/2\rfloor+1$.

We choose coefficient vectors $(1,t,t^2)$ with $t$ ranging through roots of a monic polynomial. Roots of unity break the middle catalecticant into blocks indexed by the difference of the $X$ and $Z$ exponents. Each ordinary block is a factorial Hankel matrix. The two extreme weights in even degree form a separate $2\times2$ block. When that block drops rank, deforming the two coefficients of $t^2$ and $t^{d-2}$ restores full rank.

## 2. Catalecticants and the specialization

Write $m=\lfloor d/2\rfloor$ and $T=k[X,Y,Z]$. We use the pairing $T_m\times T_{d-m}\to k$ given by $(U,V)\mapsto (UV)F$. On monomials its entry is the coefficient of the monomial with exponent vector equal to the sum of the two exponents, times the product of the three factorials of that sum. The differential pairing between $T_{d-m}$ and $k[x,y,z]_{d-m}$ is perfect since $d!\ne0$ in $k$. Hence full row rank implies $\operatorname{Ann}(F)_m=0$. A nonzero element in a smaller degree could be multiplied by a monomial to yield a nonzero element of $\operatorname{Ann}(F)_m$, so all these lower pieces vanish as well. Swapping the arguments in the pairing gives the transposed catalecticant and yields symmetry of the Hilbert function. Since $\dim T_{m+1}>\dim k[x,y,z]_{d-m-1}$, the annihilator first appears in degree $m+1$.

It suffices to find full row rank over an extension of $k$. A nonzero minor at a specialization proves that the corresponding polynomial in the ordered coefficients of the linear forms is nonzero over $k$. The rank condition then holds on a dense Zariski open set in the space of arrangements. The open set intersects the uniform arrangements, which themselves form a dense open set. Over a finite field, a nonzero polynomial of total degree smaller than the field size has a nonzero value somewhere, by induction on the number of variables and the univariate root bound. For example, $|k|>d\binom{m+2}{2}+3\binom{d}{3}$ suffices for the product of a full-row-rank minor and the uniformity minors.

Let $P$ be a monic polynomial of degree $d$ with roots $t_1,\ldots,t_d$, counted with multiplicity in a splitting field. Put $F_P=\prod_{j=1}^d(x+t_j y+t_j^2 z)$. If $r,s$ are the roots of $z u^2+yu+x$, we have $r+s=-y/z$, $rs=x/z$, and
$$
 F_P=z^d P(r)P(s).
$$
Indeed, $x+t_jy+t_j^2z=z(t_j-r)(t_j-s)$, and the two signs from the products cancel. This identity can be used in the rational function field in $x,y,z$; its left side is a polynomial.

For $e>0$, the coefficient formula
$$
 z^e(r^e+s^e)=
 \sum_{j=0}^{\lfloor e/2\rfloor}
 (-1)^{e+j}\frac{e(e-j-1)!}{j!(e-2j)!}\,x^j y^{e-2j} z^j
 \tag{1}
$$
follows from the recurrence $Q_e=-y Q_{e-1}-xz Q_{e-2}$ with $Q_0=2,\ Q_1=-y$. For verification, the magnitude of the coefficient at index $j$ is $\binom{e-j}{j}+\binom{e-j-1}{j-1}$, with invalid lower indices counting as zero. Pascal's rule gives the corresponding unsigned recurrence for $e\ge3$, and $Q_2=y^2-2xz$ gives the other base case.

Take $P(u)=u^d+1$. Then $F_P=x^d+z^d+z^d(r^d+s^d)$. Thus a weight-zero monomial $x^j y^{d-2j}z^j$ in $F_P$ contributes the factorial-weighted entry
$$
 (-1)^{d+j}d\,j!(d-1-j)!.
 \tag{2}
$$
Here the weight is the exponent of $X$ minus that of $Z$, or the analogous difference for $x,z$. The remaining monomials $x^d$, $z^d$ have weights $d,-d$.

## 3. The factorial Hankel blocks

**Lemma 2.** Suppose $w\ge0$, $h\ge1$ and $w+2h-2\le d-1$. The matrix
$$
 H_{ij}=(w+i+j)!(d-1-w-i-j)!,\qquad 0\le i,j<h,
$$
is invertible in characteristic zero or greater than $d$.

**Proof.** Set $v_i=w+i$. Divide row $i$ by $v_i!(d-h-v_i)!$, which is a unit under the hypotheses. The resulting entry is $P_j(v_i)$, where
$$
 P_j(v)=\prod_{u=1}^{j}(v+u)\prod_{u=j+1}^{h-1}(d-v-u).
$$
These polynomials have degree at most $h-1$. Their evaluations at $-1,\ldots,-h$ are triangular. At $-r$, columns $j\ge r$ vanish, and column $j=r-1$ gives
$$
 (-1)^{r-1}(r-1)!\prod_{u=r}^{h-1}(d+r-u).
$$
All factors are nonzero. Thus the $P_j$ form a basis, and evaluation at the distinct $v_i$ is invertible. $\square$

In $T_m$, the monomials of weight $w\ge0$ are $X^{w+i}Y^{m-w-2i}Z^i$, where $0\le i<h=\lfloor(m-w)/2\rfloor+1$. For negative weights exchange $X$ and $Z$. Against the opposite weight in $T_m$, exponent sums give $j=|w|+i+i'$ in (2). The signs in (2) split into row and column factors, and Lemma 2 applies since $|w|+2h-2\le m$. In odd degree $d=2m+1$, use the columns $Y T_m\subseteq T_{m+1}$ and the same weight ordering. None of their entries can come from $x^d,z^d$, so Lemma 2 gives full row rank for every allowed characteristic.

In even degree $d=2m$, only $X^m,Z^m$ participate in entries from $x^d,z^d$. The middle matrix has an invertible complementary block, and on $\langle X^m,Z^m\rangle$ it has the block
$$
 \begin{pmatrix}D&E\\E&D\end{pmatrix},
 \qquad D=d!,\qquad E=(-1)^m 2(m!)^2.
 \tag{3}
$$
In characteristic zero, $D^2-E^2\ne0$ since $\binom{2m}{m}>2$. The same specialization works in positive characteristic whenever $D^2-E^2\ne0$.

## 4. The even-degree deformation

Assume $D^2-E^2=0$ in $k$. Both $D,E$ are units. Write $\epsilon=-D/E\in\{1,-1\}$ and $v=X^m+\epsilon Z^m$. The block (3) has radical spanned by $v$. Take
$$
 P(u)=u^d+a u^2+b u^{d-2}+1.
$$
Write the middle matrix in blocks for $\langle X^m,Z^m\rangle$ and its monomial complement as $M(a,b)=\begin{pmatrix}A&B\\B^{\mathsf T}&C\end{pmatrix}$. The complement $C_0=C(0,0)$ is invertible, and $B(0,0)=0$. All formulas below can be read in $k[[a,b]]$.

Expanding $z^d P(r)P(s)$, the coefficient of $a$ is
$$
 z^d(r^2+s^2)+x^2 z^{d-2}(r^{d-2}+s^{d-2}).
$$
Its weights are $-(d-2),2$, and the coefficient of $b$ exchanges $x,z$. Neither linear coefficient reaches the block $A$, whose entries have weights $d,0,-d$. The coefficient of $ab$ in $F_P$ is $x^2 z^{d-2}(r^{d-4}+s^{d-4})$. Its weight is zero, and (1) gives coefficient $2(-1)^m$ on $x^m z^m$. Consequently $[ab]A=\begin{pmatrix}0&E\\ E&0\end{pmatrix}$.

The coefficient of $a$ in the row $v^{\mathsf T}B$ is supported on the two monomials $U_0=Y^2 Z^{m-2}$ and $U_1=XZ^{m-1}$, of weight $2-m$. This follows by adding the column weight to $m$ or $-m$ and checking the two weights of the coefficient of $a$. On $U_0,U_1$ the contributions from $X^m$ and $Z^m$, respectively, are
$$
 E\left(\frac{m-1}{m},-\frac{m+1}{m}\right),
 \qquad
 D\left(\frac{2}{d(d-1)},-\frac{2}{d}\right).
$$
For the first row these are obtained from (1) at $e=d-2,\ j=m-2,m-1$, then multiplied by the monomial factorials. For the second row, $z^d(r^2+s^2)=y^2 z^{d-2}-2xz^{d-1}$. Since $\epsilon D=-E$, the coefficient row is $E g^{\mathsf T}$, where
$$
 g=
 \begin{pmatrix}(2m-3)/(2m-1)\\-1\end{pmatrix}.
$$
Exchanging $X,Z$ shows that the coefficient of $b$ is $\epsilon E g^{\mathsf T}$ on $V_0,V_1$, the exchanged monomials of opposite weight. These supports are disjoint since $m\ge3$.

By (2), the block of $C_0$ between $U_0,U_1$ and $V_0,V_1$ is $E L$, with
$$
 L=\begin{pmatrix}(m+1)/(m-1)&-1\\-1&1\end{pmatrix}.
$$
Indeed, its entries use indices $j=m-2,m-1,m$ in (2). All other weights are paired separately, so the inverse block between these two supports is $E^{-1}L^{-1}$. The Schur complement $S=A-BC^{-1}B^{\mathsf T}$ has no linear term. Its mixed coefficient on $v$ is
$$
 \begin{aligned}
 [ab](v^{\mathsf T}Sv)
   &= 2\epsilon E\big(1-g^{\mathsf T}L^{-1}g\big)\\
   &= -\frac{4\epsilon E(m-1)}{(2m-1)^2}.
 \end{aligned}
$$
For the last equality, set $q=(m+1)/(m-1)$ and $g=(g_0,-1)^{\mathsf T}$. Then $g^{\mathsf T}L^{-1}g=1+(g_0-1)^2/(q-1)=1+2(m-1)/(2m-1)^2$. All factors in the last displayed mixed coefficient are units under the characteristic hypothesis.

In the basis $v, X^m-\epsilon Z^m$, $S(0,0)$ is diagonal with entries $0,4D$. Since $S$ has no linear term, the mixed coefficient of its determinant in that basis is $4D[ab](v^{\mathsf T}Sv)$, which is nonzero. The change of basis is invertible and $\det M=\det C\,\det S$, so the middle determinant is nonzero over $k(a,b)$. The discriminant of $P$ is nonzero there since $u^d+1$ is separable. The specialized coefficient vectors give a reduced uniform arrangement over a splitting field: each triple has a nonzero Vandermonde determinant. This gives the required full row rank and completes the proof of Theorem 1. $\square$

## 5. Verification

The algebraic proof has received independent AI review. Exact finite-field computations provide supplementary checks. Human specialist review and Lean kernel verification remain outstanding. [Replay instructions](REPLAY.md)

OpenAI Codex (GPT-6, serving variant unspecified, 8 December 2026) developed and checked the argument, wrote the replay code and drafted the text. Gemini 4 Neon via Antigravity independently reviewed the proof and ran separate computations. OpenAI Codex prepared the preprint and website summary. The author takes responsibility for the content as published.

Text and PDF are licensed [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The original verification code is licensed [Apache-2.0](LICENSE-APACHE-2.0.txt).
