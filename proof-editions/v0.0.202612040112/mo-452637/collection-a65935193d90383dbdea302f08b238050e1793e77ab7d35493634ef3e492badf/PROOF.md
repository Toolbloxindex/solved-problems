# Gauss hypergeometric quadratic transformation for real $a,b,x$ with $-1<x<1$ and $(a+b+1)/2\notin\{0,-1,-2,\ldots\}$

## Source and exact scope

In the MathOverflow problem *New ₂F₁ identity?*, japalmer asks whether a formula arising in the distribution of the sample binormal correlation coefficient is known. The problem writes $x=r\rho$ and gives $-1<x<1$ without specifying a range for $a$ and $b$. The accompanying Lean statement reports that a comment pointed to the Wolfram Functions site and that japalmer recognized the formula as a known quadratic transformation. [MathOverflow problem](https://mathoverflow.net/questions/452637)

The source text is supplied by LeftToSolve. The Lean statement comes from the upstream repository at commit `cd8b7d20a59f2971ff5de739ef9a063a4f0075c1`, statement credited to @jeremyfo.

The proof of the displayed identity is a supporting result for the question about its prior appearance. For any real upper parameters $a,b$ and any real $x$ strictly between $-1$ and $1$, the formula expresses the Gauss hypergeometric function at $(x+1)/2$ as a Gamma-weighted sum of an even term and an odd term, both built from Gauss hypergeometric series in $x^2$. The lower parameter $(a+b+1)/2$ on the left must avoid the nonpositive integers. A coefficient with a Gamma pole in its denominator is zero.

Write $(p)_n=\prod_{j=0}^{n-1}(p+j)$, with $(p)_0=1$. The Gauss hypergeometric function used here is the sum
$$
{}_2F_1(p,q;s;v)=\sum_{n=0}^{\infty}
\frac{(p)_n(q)_n}{n!(s)_n}v^n
$$
for $|v|<1$ and $s\notin\{0,-1,-2,\ldots\}$. All three instances have these properties in the theorem. Mathlib takes $\Gamma$ to be zero at its poles and division by zero to be zero, so a displayed Gamma quotient with a pole in a denominator is interpreted as zero.

**Theorem.** For all $a,b,x\in\mathbb R$ such that $-1<x<1$ and $c=(a+b+1)/2\ne-k$ for every integer $k\ge0$, with the convention on Gamma quotients above,
$$
\begin{aligned}
{}_2F_1\left(a,b;c;\frac{x+1}{2}\right)
={}&\frac{\sqrt\pi\,\Gamma(c)}{\Gamma((a+1)/2)\Gamma((b+1)/2)}
{}_2F_1\left(\frac a2,\frac b2;\frac12;x^2\right)\\
&+\frac{2\sqrt\pi\,\Gamma(c)}{\Gamma(a/2)\Gamma(b/2)}\,
x\,{}_2F_1\left(\frac{a+1}{2},\frac{b+1}{2};\frac32;x^2\right).
\end{aligned}
$$

## Proof

### Series and their parity

Let $g(p)=1/\Gamma(p)$ in the stated convention. The Gamma functional equation gives $g(p)=p\,g(p+1)$ for $p\ne0$, including negative integers, where both reciprocal Gamma values vanish. At $p=0$ both sides are zero as well. Iterating gives $g(p)=(p)_n g(p+n)$. If $p>0$, all the Gamma values are positive and this equivalently gives $\Gamma(p+n)=\Gamma(p)(p)_n$.

Use the coefficients
$$
L_n(a,b,c)=\frac{(a)_n(b)_n}{n!}g(c+n),\qquad
R_n(a,b)=\frac{\sqrt\pi\,(a)_n(b)_n}{2^n n!}
g\left(\frac{a+n+1}{2}\right)g\left(\frac{b+n+1}{2}\right).
$$
Write $L(a,b,c;z)=\sum_{n\ge0} L_n(a,b,c)z^n$ and $R(a,b;x)=\sum_{n\ge0}R_n(a,b)x^n$. If $c$ avoids the nonpositive integers, every factor of $(c)_n$ is nonzero and the iterated Gamma relation gives, for $|z|<1$,
$$
L(a,b,c;z)=g(c)\,{}_2F_1(a,b;c;z).
$$
If an upper parameter equals $-m$ for an integer $m\ge0$, its rising factorial vanishes at every index $n>m$ and the series terminates. Otherwise the radius theorem for the ordinary hypergeometric series gives radius $1$, since all three parameters avoid the nonpositive integers. Thus the series converges for $|z|<1$, as does its scalar multiple $L$.

The rising factorial identity $(p)_{n+1}=(p+n)(p)_n$ and the reciprocal Gamma relation give
$$
(n+1)(n+2)R_{n+2}(a,b)=(a+n)(b+n)R_n(a,b).
$$
Indeed, the factors $a+n+1$ and $b+n+1$ from the rising factorials, divided by $4$, are exactly the two factors from the Gamma shifts. The initial coefficients are
$$
R_0(a,b)=\sqrt\pi\,g((a+1)/2)g((b+1)/2),\qquad
R_1(a,b)=2\sqrt\pi\,g(a/2)g(b/2).
$$
For $R_1$ this uses $g(p/2)=(p/2)g((p+2)/2)$ for $p=a,b$.

For $j\in\{0,1\}$ put $A=(a+j)/2$, $B=(b+j)/2$, $C=j+1/2$. If $h_n=(A)_n(B)_n/(n!(C)_n)$, then
$$
(n+1)(C+n)h_{n+1}=(A+n)(B+n)h_n
$$
by the rising factorial and factorial identities, with $C>0$ ensuring the denominators are nonzero. The recurrence for $R$ at index $2n+j$ reduces to the same recurrence for $R_{2n+j}$ because
$$
(2n+j+1)(2n+j+2)=4(n+1)(C+n),\qquad
(a+2n+j)(b+2n+j)=4(A+n)(B+n).
$$
For the first equality, Lean checks $j^2=j$ for the two allowed indices $j=0$ and $j=1$. Since $(n+1)(C+n)>0$ and $h_0=1$, induction gives $R_{2n+j}=R_j h_n$. For $|x|<1$, the bound $|x^2|=|x|^2<1$ gives convergence of both parity series by the Gauss-series convergence above. Summing the even and odd series and adding their sums gives
$$
R(a,b;x)=R_0(a,b)\,{}_2F_1(a/2,b/2;1/2;x^2)
+R_1(a,b)x\,{}_2F_1((a+1)/2,(b+1)/2;3/2;x^2).
$$

### The positive-parameter identity

Assume $a,b,d>0$ and $a=b+2d-1$. Then $c=b+d=(a+b+1)/2$. Put $z=(x+1)/2$ and assume $|x|<1$, so $0<z<1$. On $(0,1)$ let
$$
w(u)=u^{b-1}(1-u)^{d-1},\qquad q(u)=u^{b-1}(1-u^2)^{d-1}.
$$
All integrals below are with respect to Lebesgue measure on $(0,1)$. Euler's beta integral converges for positive real parts of its two parameters and equals the product of their Gamma values divided by Gamma of their sum. For positive real parameters the complex powers in that integral agree with the real powers on $(0,1)$, so taking real parts gives the real beta integral. In particular $w$ is integrable. Applying that formula with parameters $b+n,d$ gives the first moment formula below. For the second, substitute $v=u^2$, a bijection of $(0,1)$ onto itself with inverse $\sqrt v$ and positive derivative $2u$. Since $2u\,v^{(b+n)/2-1}(1-v)^{d-1}=2q(u)u^n$ at $v=u^2$, the change-of-variables theorem and the beta integral with positive parameters $(b+n)/2,d$ give
$$
\int_0^1 w(u)u^n\,du=\frac{\Gamma(b+n)\Gamma(d)}{\Gamma(b+n+d)},
\qquad
\int_0^1 q(u)u^n\,du=\frac{\Gamma((b+n)/2)\Gamma(d)}{2\Gamma((b+n)/2+d)}.
$$
The same substitution at $n=0$ transfers integrability of the beta weight to $q$.

The real binomial expansion at zero gives $(1-y)^{-a}=\sum_{n\ge0}(a)_n y^n/n!$ for $|y|<1$. Its coefficients are the Gauss series coefficients with upper parameters $a,1$ and lower parameter $1$ because $(1)_n=n!$. For $W=w$ or $W=q$ and $s=z$ or $s=x$, respectively, we may integrate the expansion at $y=su$ term by term. The summands are measurable and their absolute values are bounded by $W(u)(a)_n |s|^n/n!$ because $W\ge0$, $a>0$, and $0<u<1$. The bounds sum to a constant times the integrable function $W$ by binomial convergence at $|s|<1$. The pointwise expansion holds since $|su|<1$, so dominated convergence gives
$$
\int_0^1 W(u)(1-su)^{-a}\,du
=\sum_{n\ge0}\frac{(a)_n}{n!}s^n\int_0^1 W(u)u^n\,du.
$$

In the integral with weight $w$, set $t=2u/(1+u)$. This map takes $(0,1)$ bijectively onto itself, with inverse $t/(2-t)$ and positive derivative $2/(1+u)^2$. Here $1-t=(1-u)/(1+u)$ and $1-zt=(1-xu)/(1+u)$, with all bases positive. In the transformed integrand, the constant factor is $2^b$ and the power of $1+u$ is $-(b-1)-(d-1)+a-2=d-1$. Combining this with $(1-u)^{d-1}$ gives $(1-u^2)^{d-1}$. Thus
$$
\int_0^1 w(t)(1-zt)^{-a}\,dt=2^b\int_0^1 q(u)(1-xu)^{-a}\,du.
$$

Divide this equality by $\Gamma(b)\Gamma(d)$, which is positive. The expansion on the left and the first moment formula give $L(a,b,c;z)$, since $\Gamma(b+n)/\Gamma(b)=(b)_n$. On the right, $\Gamma((b+n)/2+d)=\Gamma((a+n+1)/2)$. The Gamma duplication formula at $v=(b+n)/2>0$ yields
$$
\Gamma((b+n)/2)=
\frac{2^{1-b-n}\sqrt\pi\,\Gamma(b)(b)_n}{\Gamma((b+n+1)/2)}.
$$
The denominator is positive. After substitution in the second moment formula, the powers of two combine as $2^b2^{1-b-n}/2=2^{-n}$. The resulting coefficients are $R_n(a,b)$, proving $L(a,b,c;z)=R(a,b;x)$ in this range.

### Extension by parameter shifts

For arbitrary real $a,b,c$, use $L_k^{(i)}=L_k(a+i,b+i,c+i)$ and $R_k^{(i)}=R_k(a+i,b+i)$, with coefficients of negative index set to zero. Put $D=(a+1)(b+1)$ and $E=a+b+1$. The coefficient identities are
$$
\begin{aligned}
L_n^{(0)}&=cL_n^{(1)}-E L_{n-1}^{(1)}
             +D L_{n-1}^{(2)}-D L_{n-2}^{(2)},\\
R_n^{(0)}&=\frac D4 R_n^{(2)}-\frac E2 R_{n-1}^{(1)}
             -\frac D4 R_{n-2}^{(2)}.
\end{aligned}
$$
To verify the first identity for $n\ge2$, use $(p)_{k+1}=p(p+1)_k=(p+k)(p)_k$ and $g(c+n)=(c+n)g(c+n+1)$. Express all terms as multiples of
$$
\frac{(a+1)_{n-1}(b+1)_{n-1}}{n!}g(c+n+1).
$$
The multipliers on the left and right are, respectively, $ab(c+n)$ and
$$
c(a+n)(b+n)-En(c+n)+n(a+n)(b+n)-n(n-1)(c+n).
$$
These are equal since $(a+n)(b+n)=ab+nE+n(n-1)$. For the second identity use the common factor
$$
\frac{\sqrt\pi\,(a+1)_{n-1}(b+1)_{n-1}}{2^n n!}
g((a+n+1)/2)g((b+n+1)/2).
$$
The unshifted coefficient has multiplier $ab$. In the first term on the right, for $p=a,b$ use
$$
\frac{p+1}{2}(p+2)_n g((p+n+3)/2)
=(p+1)_n g((p+n+1)/2),
$$
which follows by shifting $g$ and applying the two rising factorial identities. The multiplier is then $(a+n)(b+n)$. The middle term has multiplier $-En$ from shifting the index by one. In the last term the Gamma shifts supply $(a+n-1)(b+n-1)/4$. These factors extend the two rising factorials from length $n-2$ to $n-1$, while the power of two in the denominator changes by a factor of $4$. With the factorial ratio the multiplier is $-n(n-1)$. The sum is $ab$.

At $n=0$ the identities reduce to $g(c)=c g(c+1)$ and $R_0^{(0)}=(D/4)R_0^{(2)}$, the latter by the reciprocal Gamma relation in both factors. Lean verifies the two coefficient identities at $n=0$ and $n=1$ by numerical simplification of the indices and symbolic algebra in the real parameters. At $n=1$, the common factors above are defined with $(a+1)_0=(b+1)_0=1$. The negative-index terms vanish, and the same displayed polynomial equalities apply with $n(n-1)=0$. These verifications factor products without cancelling any parameter-dependent factor.

Suppose now that $c=E/2$ avoids the nonpositive integers. For each integer $t\ge0$, $c+t$ does also, since $c+t=-k$ would imply $c=-(k+t)$. All the shifted $L$ series therefore converge at $z=(x+1)/2$ and the shifted $R$ series converge at $x$. Summing the coefficient identities is justified by convergence and linearity. In each series an index shift by $k$ with zeros in the first $k$ places multiplies its sum by the $k$th power of the argument. Writing $L^{(i)}$ and $R^{(i)}$ for the sums at the fixed arguments $z$ and $x$, respectively, gives
$$
\begin{aligned}
L^{(0)}&=(c-Ez)L^{(1)}+D(z-z^2)L^{(2)},\\
R^{(0)}&=-\frac{Ex}{2}R^{(1)}+\frac{D(1-x^2)}4 R^{(2)}.
\end{aligned}
$$
These are the same coefficients, since $c-Ez=-Ex/2$ and $z-z^2=(1-x^2)/4$.

By symmetry of the two series in $a,b$, assume $b\le a$. Prove equality for all such pairs with $b+N>0$ by induction on the nonnegative integer $N$, keeping $|x|<1$ and the exclusion on $c$. For $N=0$, take $d=(a-b+1)/2>0$. Then $a\ge b>0$ and $a=b+2d-1$, so the positive-parameter argument applies. For the step from $N$ to $N+1$, both pairs $(a+1,b+1)$ and $(a+2,b+2)$ preserve the order and satisfy $(b+i)+N>0$ for $i=1,2$. Their lower parameters are $c+i$, which satisfy the exclusion. The induction hypothesis supplies equality at both shifts, and the matching recurrences then give equality at $(a,b)$. Every real $b$ admits a nonnegative integer $N>-b$ by the Archimedean property, which proves the equality throughout the stated range.

Finally, replace $L$ by $g(c)$ times the Gauss function on the left of the theorem, and replace $R$ by its even and odd sums. The Gamma nonvanishing theorem gives $\Gamma(c)\ne0$ by the exclusion on $c$, so multiplication by $\Gamma(c)$ removes the factor $g(c)$. For any real $p,q$, $g(p)g(q)=1/(\Gamma(p)\Gamma(q))$. This is ordinary reciprocal multiplication when both factors are nonzero, and both sides are zero if either Gamma factor is zero. Inserting $R_0$ and $R_1$ gives the stated formula.

## Lean statements

- `OMA.S_mo_452637.main` states the real quadratic transformation with the lower-parameter exclusion and the strict bounds on $x$. `OMA.solution` proves that exact statement. [Lean statement](statement.lean) · [Lean proof](proof.lean)
- In `OMA.Mo452637`, `L452` and `R452` define the two coefficient sequences. `L452_eval` identifies the left series with the Gamma-normalized Gauss function. `R452_parity` identifies the coefficients on each parity, and `R452_hasSum` gives the sum of the two series.
- `beta452_moment` and `qw452_moment` evaluate the moments of the two weights. `bin452_integral` justifies termwise integration, `change452` gives the substitution between the integrals, and `positive452` proves the normalized identity for the positive-parameter range.
- `L452_recCoeff` and `R452_recCoeff` establish the coefficient identities. `L452_rec` and `R452_rec` sum them. `all452` proves equality by induction on the shift into the positive range, and `normalized452` uses symmetry to cover both orders of the upper parameters.

## References

[Source problem](<https://mathoverflow.net/questions/452637>) — japalmer  
Formal statement — credited to @jeremyfo
