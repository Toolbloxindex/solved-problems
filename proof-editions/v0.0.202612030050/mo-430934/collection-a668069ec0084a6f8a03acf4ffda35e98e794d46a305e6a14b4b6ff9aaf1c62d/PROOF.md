# A nonzero cubic vanishes on the secants of the rational normal quartic

## Source and exact scope

Hans asks for a complete classification of projective varieties whose secant variety is a cubic hypersurface and names the rational normal quartic as an example. [MathOverflow problem](https://mathoverflow.net/questions/430934)

The Lean statement comes from the upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`. Statement submitted by @Genbox.

Work over $\mathbb C$. The rational normal quartic in $\mathbb P^4$ is parametrized by $[s:t]\mapsto[s^4:s^3t:s^2t^2:st^3:t^4]$. Its secant variety is the Zariski closure of the union of lines through pairs of distinct points on the curve. The determinant in the theorem is built from a Hankel matrix, whose entries are constant along each antidiagonal.

The determinant vanishes on the complex span of any two parametrizing vectors, including coincident or zero vectors. Its value at the third coordinate vector is $-1$, so it defines a nonzero cubic. This supporting result establishes one inclusion for the example, placing the quartic's secant variety inside the cubic hypersurface defined by the determinant.

**Theorem.** For $s,t\in\mathbb C$ put $P(s,t)=(s^4,s^3t,s^2t^2,st^3,t^4)$. For $x=(x_0,x_1,x_2,x_3,x_4)\in\mathbb C^5$ set
$$
H(x)=\begin{pmatrix}
x_0&x_1&x_2\\
x_1&x_2&x_3\\
x_2&x_3&x_4
\end{pmatrix}.
$$
Then for all $a,b,s,t,u,v\in\mathbb C$,
$$
\det H\bigl(aP(s,t)+bP(u,v)\bigr)=0,
$$
and $\det H(0,0,1,0,0)=-1$.

## Proof

The determinant formula for a $3\times3$ matrix, used in Lean as `Matrix.det_fin_three`, gives
$$
D(x)=\det H(x)
=x_0x_2x_4+2x_1x_2x_3-x_0x_3^2-x_4x_1^2-x_2^3.
$$
Write $p=P(s,t)$ and $q=P(u,v)$. In $D(ap+bq)$ the coefficient of $a^3$ is $D(p)$. Each monomial in $D(p)$ evaluates to $s^6t^6$ before multiplication by its scalar coefficient, so $D(p)=(1+2-1-1-1)s^6t^6=0$. The coefficient of $b^3$ vanishes by the same calculation with $u,v$.

Collecting the terms with two factors from $p$ and one from $q$ gives the following coefficient of $a^2b$.
$$
\begin{aligned}
&q_0(p_2p_4-p_3^2)
+2q_1(p_2p_3-p_1p_4)\\
&\quad+q_2(p_0p_4+2p_1p_3-3p_2^2)
+2q_3(p_1p_2-p_0p_3)
+q_4(p_0p_2-p_1^2).
\end{aligned}
$$
Since $p_i=s^{4-i}t^i$, the product $p_ip_j=s^{8-i-j}t^{i+j}$ depends only on the sum $i+j$. Within each parenthesis the products have the same index sum and their scalar coefficients sum to zero. Interchanging $p$ with $q$ and $a$ with $b$ gives the vanishing of the coefficient of $ab^2$. These four coefficients exhaust the cubic expansion in $a,b$. Lean simplifies the matrix entries after expanding the determinant and machine-checks the resulting polynomial identity by ring normalization over $\mathbb C$.

For the single tuple $(0,0,1,0,0)$, only $-x_2^3$ survives in the determinant formula, giving $-1$. Lean machine-checks this evaluation by simplifying the determinant formula at that tuple.

Thus $D$ is a nonzero homogeneous cubic, so its projective zero locus is a cubic hypersurface. Every point on a secant line has a nonzero representative of the form $ap+bq$, so the line lies in that zero locus. Since the zero locus is Zariski closed, it also contains the secant variety.

## Lean statements

- `OMA.S_mo_430934.hankel` defines the Hankel matrix $H(x)$ over $\mathbb C$.
- `OMA.S_mo_430934.main` states the universal determinant identity and the evaluation at $(0,0,1,0,0)$.
- `OMA.solution` proves both parts of the statement.

[Lean statement](statement.lean) · [Lean proof](proof.lean)
