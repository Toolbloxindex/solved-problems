# The order-three recurrence for the five-row rectangle

Let $`a_{k,n}`$ count bijections from the cells of a $`k`$-by-$`n`$ rectangle to $`1,\ldots,kn`$, strictly increasing at each adjacent comparison to the right, down, down-right and down-left. For every integer $`n\ge1`$, the actual five-row counts satisfy
$$
 \sum_{j=0}^3 C_j(n)\,a_{5,n+j}=0,
$$
where $`C_0,\ldots,C_3`$ are the signed polynomials of degree at most 24 in Koutschan's 27 February 2023 OEIS formula. The exact table of coefficients, in ascending degree and ascending shift, is [operator.json](operator.json). The same counts satisfy the nested-sum formula in Kauers and Koutschan's Conjecture 19 for every $`n\ge1`$. [OEIS A181199](https://oeis.org/A181199/internal) · [Conjecture 19](https://arxiv.org/html/2303.02793#S6.SS4) · [Equivalent catalogue statement](https://lefttosolve.com/p/oeis-a181199)

Kauers and Koutschan obtained their proposed sum by factoring the guessed recurrence and solving the resulting first-order equations. Sun proved the three-row recurrence. The earlier published version of this proof reduced the five-row claim to a first-order relation with the three-row counts and derived a two-index sum for the actual five-row counts. Here the new width certificate proves that relation. The two-index formula uses Dal Zovo's tableau-walk correspondence and the quadratic extension of the open walk studied by Nakerst, Prosen and Haque. [Sun, Theorem 1](https://arxiv.org/pdf/1506.07256) · [Pinned earlier reduction, v1.69.0](https://github.com/Toolbloxindex/solved-problems/blob/c3de935df7f735576bc8552bb05e2aa00eed3727/results/a181199-two-winding-reduction/PROOF.md)

Widths one and two each give a chain, so $`a_{5,1}=a_{5,2}=1`$. At width three, write $`A_i,B_i,C_i`$ for row $`i`$. All constraints follow from the row chains and the down-left comparisons $`B_i<A_{i+1}`$ and $`C_i<B_{i+1}`$. Between $`B_i`$ and $`B_{i+1}`$ the two cells $`C_i,A_{i+1}`$ can occur in either order. The four choices are independent, giving $`a_{5,3}=2^4=16`$.

## The source sum and operator


Let $`P(k)`$ be the degree-eight numerator in the printed $`u(k)/8`$, with leading coefficient $`25216`$ and constant term $`-90`$. The factors $`u,v`$ are the rational functions in Conjecture 19. The denominator of $`u`$ contains $`(3k+1)^{\overline3}(4k+1)^{\overline4}`$. Expanding them and collecting the factors of $`k+1`$ gives the source factor
$$
 u(k)=\frac{P(k)}{3(k+1)^2(2k-1)(2k+1)(3k+1)(3k+2)(4k-1)(4k+1)(4k+3)}.
$$
In the source's second factor,
$$
 v(k)=\frac{(3k+1)(3k+2)(4k+3)\,V_{\mathrm{src}}(k)}
 {(k+1)^2(k+2)^2(2k-1)(2k+1)(2k+3)P(k)P(k+1)}.
$$
The coefficients of $`P,V_{\mathrm{src}}`$ are the arrays U and V in [check_source_factorization.py](check_source_factorization.py).
The source nested sum $`b_n`$ is the unique sequence satisfying the separate OEIS order-three recurrence for all $`n\ge1`$ with initial values $`1,1,16`$. This verifies the operator-to-sum relationship stated by the authors. The rest of the proof identifies that solution with the actual counts. [Separate OEIS recurrence](https://oeis.org/A181199/internal)

To prove the equivalence, put $`X_n=(-1)^n u(n)(5n)!/((3n)!(n!)^2)`$ and $`Y_n=(-1)^n v(n)(3n)!/(n!)^3`$. The nested sum gives
$$
b_{n+1}-b_n=-\tfrac{27}4 X_n\sum_{i=1}^{n-1}Y_i.
$$
Write $`r(n)=X_{n+1}/X_n`$, $`q(n)=Y_{n+1}/Y_n`$ and $`h(n)=r(n+1)q(n)`$. Subtracting $`r(n)`$ times the difference at $`n`$ from the difference at $`n+1`$ gives $`-27X_{n+1}Y_n/4`$, whose next-term ratio is $`h(n)`$. If $`E`$ is the forward shift, the monic annihilator obtained in this way is $`(E-h(n))(E-r(n))(E-1)`$.

Let $`c_0,\ldots,c_3`$ be the signed OEIS coefficients in ascending shift order. The exact polynomial checks in the verifier establish
$$
\begin{aligned}
c_0&=-c_3\,h(n)\,r(n),\\
c_1&= c_3\,[r(n+1)+h(n)(1+r(n))],\\
c_2&=-c_3\,[1+r(n+1)+h(n)].
\end{aligned}
$$
These are the coefficients from the product above, with the shift on $`r(n)`$ included. The numerator and denominator degrees of $`r`$ are at most $`22`$, since those of $`u`$ are $`8,9`$ and the factorial ratio adds $`5`$ on each side. For $`q`$ the bound is $`40`$, since the degrees for $`v`$ are $`14,23`$ and the factorial ratio adds $`3`$ on each side. The second degree-eight denominator polynomial in the source's $`v(n)`$ is $`P(n+1)`$ by expansion. After clearing the common denominator for $`r(n),r(n+1),q(n)`$, each identity is a polynomial of degree at most $`108=24+22+22+40`$. Exact substitution at $`n=1,\ldots,109`$ therefore certifies every identity. The checker also verifies positivity of the coefficients of $`P(n+1)`$ and of the source degree-eleven polynomial translated by $`1`$, giving nonzero ratios and a positive $`c_3(n)`$ throughout $`n\ge1`$. The initial values of the source sum are $`1,1,16`$. Induction using the positive leading coefficient completes the equivalence. [Exact replay](verify.py)

## The mixed first-order relation

Let $`a_{k,n}`$ count the $`k\times n`$ bijective fillings with the four source increases. Write $`M_k(n)=(kn)!/(n!)^k`$ and let $`u,v`$ be the factors in Kauers and Koutschan's published Conjecture 19, including the rising factorials. With $`P`$ the degree-eight numerator polynomial just used, define
$$
\begin{aligned}
N(n)={}&126+1791n+7385n^2-463n^3-58923n^4-126792n^5\\
       &-131892n^6-107088n^7-55376n^8-12608n^9,\\
R(n)={}&\frac{N(n)}{54(n+1)^2(2n-1)(2n+1)P(n)}.
\end{aligned}
$$
The exact source width recurrence is equivalent to the following first-order assertion about the actual counts:
$$
a_{5,n+1}-a_{5,n}
=-u(n)M_5(n)\left(\frac{a_{3,n}}{2M_3(n)}+\frac{27}{4}R(n)\right)
\qquad(n\ge1).
$$
The equivalence transforms the known formal solution of the recurrence. [Conjecture 19](https://arxiv.org/html/2303.02793#S6.SS4) · [OEIS operator](https://oeis.org/A181199/internal)

### Three-row reduction of the inner sum

Sun's Theorem 1 for exactly three rows and every width $`n\ge1`$ reads
$$
a_{3,n+1}+a_{3,n}=J(n)M_3(n),\qquad
J(n)=\frac{7n+1}{2(n+1)^2(2n-1)(2n+1)},\qquad a_{3,1}=1.
$$
This is his binomial right-hand side after cancelling factorials. [Sun, 24 June 2015, Theorem 1](https://arxiv.org/pdf/1506.07256)

Put $`\chi_n=(-1)^n M_3(n)`$, $`G_n=(-1)^n a_{3,n}`$, and $`t_k(n)=M_k(n+1)/M_k(n)`$. Then $`G_{n+1}-G_n=-J(n)\chi_n`$. The key arithmetic identity is
$$
 v(n)=-\frac{2}{27}J(n)-t_3(n)R(n+1)-R(n).
$$
To check it, multiply by $`(n+1)^2(n+2)^2(2n-1)(2n+1)(2n+3)P(n)P(n+1)`$. Each side becomes a polynomial of degree at most 20 after cancelling the factorial ratio $`t_3(n)=3(3n+1)(3n+2)/(n+1)^2`$. The verifier compares every coefficient of the cleared identity. An exact test at 21 distinct positive integers also suffices. The positive-width denominator factors are nonzero, using the positivity check for $`P`$ in the source factorization.

Multiplying by $`\chi_n`$ makes the identity
$$
\chi_n v(n) = \frac{2}{27}(G_{n+1}-G_n)
                    +R(n+1)\chi_{n+1}-R(n)\chi_n.
$$
The constant at width one vanishes because $`G_1=-1`$, $`\chi_1=-6`$, $`R(1)=-1/81`$. Hence the inner sum of Conjecture 19 is exactly $`\tfrac{2}{27}G_n+R(n)\chi_n`$. Multiplying it by the negative outer factor $`27(-1)^n u(n)(5n)!/(4(3n)!(n!)^2)`$ gives the displayed mixed first-order assertion. The initial value $`a_{5,1}=1`$, together with this first-order identity, characterizes the nested sum. The source operator also characterizes it using initial values $`1,1,16`$, as above. This proves the equivalence.


## The winding identities for the actual counts

Let $`a_{k,n}`$ count the four-direction increasing $`k\times n`$ fillings, and put $`b_{k,n}=a_{k,n}/(kn)!`$, with $`b_{0,n}=1`$. For $`n\ge2`$, define the three row sets
$$
 R_0=(0,\ldots,n-2),\qquad R_1=(1,\ldots,n),\qquad
 R_2=(0,\ldots,n-2,2n-1).
$$
Write $`p=2n`$, $`\eta=4(-1)^{n-1}`$. For an ordered set $`R=(r_1,\ldots,r_l)`$ and $`q\ge0`$, let
$$
\mathcal D_q(R)=\eta^q
\sum_{k_1+\cdots+k_l=q,\ k_i\ge0}
\frac{\prod_{i<j}(r_j+p k_j-r_i-p k_i)}{\prod_i(r_i+p k_i)!}.
$$
Only $`q=0,1,2`$ is needed for the five-row count. The identities are
$$
\begin{aligned}
 b_{1,n}&=1/n!,\\
 2b_{2,n}&=\mathcal D_1(R_0)+b_{1,n}^2,\\
 2b_{3,n}&=\mathcal D_1(R_1)+\mathcal D_1(R_2)-2b_{1,n}b_{2,n},\\
 2b_{4,n}&=\mathcal D_2(R_0)+2b_{1,n}b_{3,n}-b_{2,n}^2,\\
 2b_{5,n}&=\mathcal D_2(R_1)+\mathcal D_2(R_2)
                 -2b_{1,n}b_{4,n}-2b_{2,n}b_{3,n}.
\end{aligned}
$$
Width one gives one filling at every height. The width proof uses these coefficients through winding order two. [OEIS statement](https://oeis.org/A181199/internal)

### The exclusion walk and the auxiliary mode

At a tableau prefix, the partially filled rows have distinct lengths in $`1,\ldots,n-1`$. The full rows precede them and the empty rows follow them. To verify this, order cells by their labels. A lower row with a positive unfinished length $`x`$ requires length at least $`x+1`$ immediately above, from the down-left comparisons. A full lower row requires a full upper row by the last column. These local inequalities also imply each cell's four immediate predecessors are present. Reading the labels therefore gives a walk of occupied sites $`1,\ldots,n-1`$. Incrementing a partial row moves its particle right into a vacant site. Starting a row injects at site 1 and completing it removes the particle at site $`n-1`$. Conversely follow the order of rows from rightmost occupied site to leftmost, injecting the earliest empty row and removing the earliest partial row. The walk starts and ends empty, and each complete particle uses exactly $`n`$ steps. Thus the closed walks of length $`kn`$ count $`a_{k,n}`$. This is the empty-configuration case of Dal Zovo's open exclusion correspondence. [Dal Zovo, 28 May 2026](https://arxiv.org/html/2605.29520v1)

Use exterior creation $`c_i^\dagger`$ and annihilation $`c_i`$ for modes $`0,1,\ldots,L`$ with $`L=n-1`$, satisfying $`\{c_i,c_j^\dagger\}=\delta_{ij}`$, and zero anticommutators within each kind. Exterior basis vectors are ordered by increasing occupied index. Put $`a=c_0^\dagger-c_0`$, $`b=c_0^\dagger+c_0`$, and
$$
 H=a c_1^\dagger+\sum_{i=1}^{L-1}c_{i+1}^\dagger c_i-b c_L.
$$
In the even parity subspace the auxiliary site 0 is occupied exactly when the number of occupied physical sites is odd. Injection has sign $`+1`$, since the sign of creating after an occupied auxiliary mode is cancelled by that of its annihilation in $`a`$. Bulk hops have sign $`+1`$ by adjacency. At the exit, $`c_L`$ removes the last occupied mode, with sign $`(-1)^{\#\text{ modes}-1}`$, and the prefactor minus sign makes the even-subspace exit positive. On the odd subspace the identical argument gives negative exits and positive other moves. Therefore, writing $`t`$ for formal time, $`u=t^n`$ and $`F(u)=\sum_{k\ge0} b_{k,n}u^k`$, the vacuum diagonal of $`\exp(tH)`$ is $`F(u)`$ and the diagonal at the state containing only mode 0 is $`F(-u)`$. The quadratic extension is the open noninteracting operator studied for its spectrum by Nakerst, Prosen and Haque. [Nakerst, Prosen and Haque, 1 February 2024, §IV and Appendix A](https://arxiv.org/html/2402.00662v1)

### Two determinant identities

Write the conjugated annihilators as $`\widehat c_i=e^{tH}c_i e^{-tH}=\sum_j(P_{ij}c_j+Q_{ij}c_j^\dagger)`$, and let $`P_{\rm int}`$ delete row and column 0 from $`P`$. Then
$$
 F(u)^2=\det P,\qquad F(u)F(-u)=\det P_{\rm int}.
$$
For completeness, let $`\psi=e^{tH}|0\rangle`$ and $`Z=\langle0|\psi\rangle`$. Since $`P(0)=I`$, the equations $`\widehat c_i\psi=0`$ give $`c_i\psi=\sum_j R_{ij} c_j^\dagger\psi`$ with $`R=-P^{-1}Q`$. The anticommutators make $`R`$ skew. Write the quadratic operator as $`c^\dagger A c+\tfrac12\sum B_{ij}c_i^\dagger c_j^\dagger+\tfrac12\sum C_{ij}c_i c_j`$ with skew $`B,C`$, where $`\mathop{\mathrm{tr}}\nolimits A=0`$. The vacuum equation gives $`Z'/Z=\tfrac12\mathop{\mathrm{tr}}\nolimits (CR)`$. The commutator on annihilator coefficients gives $`P'=-PA-QC`$, so $`(\det P)'/\det P=\mathop{\mathrm{tr}}\nolimits (RC)`$ and both sides of $`Z^2=\det P`$ start at one.

Write the conjugated creators as $`\widehat c_i^\dagger=\sum_j(\widetilde Q_{ij}c_j+\widetilde P_{ij}c_j^\dagger)`$. The coefficient of the one-particle states in $`e^{tH}c_i^\dagger|0\rangle=\widehat c_i^\dagger\psi`$ is the $`i`$-th row of $`Z(\widetilde P+\widetilde Q R)`$. The mixed anticommutators give $`P\widetilde P^\mathsf T+Q\widetilde Q^\mathsf T=I`$, so $`\widetilde P+\widetilde Q R=P^{-\mathsf T}`$. Multiplying the auxiliary one-particle diagonal entry by $`Z`$ gives $`\det P\,(P^{-1})_{00}=\det P_{\rm int}`$.

### The signed cycle and its odd coefficients

The commutator $`[H,\cdot]`$ acts along a $`2n`$-cycle on the linear forms
$$
 a,\ c_1^\dagger,\ldots,c_L^\dagger,\ b,\ c_L,\ldots,c_1.
$$
The directed weights are 2 from $`a`$ to $`c_1^\dagger`$, 1 along the creation chain, $`-1`$ from $`c_L^\dagger`$ to $`b`$, 2 from $`b`$ to $`c_L`$, $`-1`$ along the annihilation chain, and 1 from $`c_1`$ to $`a`$. This follows from $`[xy,z]=x\{y,z\}-\{x,z\}y`$. One circuit has weight $`\eta`$, as in the earlier spectral calculation.

Put $`\epsilon=(-1)^{n-1}`$ and $`f_d=\sum_{h\ge0,\,2nh+d\ge0}\eta^h u^{2h}/(2nh+d)!`$. Rescale $`P_{ji}`$ by $`(-1)^{j-i}t^{i-j}`$, which preserves determinants. For $`i,j>0`$ the result is $`f_{j-i}`$. The entries involving 0 follow by inserting $`c_0=(b-a)/2`$ and using the path weights:
$$
 P_{j0}=f_j+2u f_{n+j},\qquad
 P_{0i}=\epsilon(u f_{n-i}+2u^2 f_{2n-i}),\qquad
 P_{00}=f_0+(1+\epsilon)u f_n.
$$
All entries here are after rescaling. The internal determinant is therefore $`\sum_q \mathcal D_q(R_0)u^{2q}`$.

For the odd part of $`\det P`$, regard the ordinary matrix as having row and column indices $`0,\ldots,n-1`$, with entry $`f_{\text{row}-\text{column}}`$. Replace row index 0 by half of row 0 plus $`\epsilon u`$ times row $`n`$, and column index 0 by column 0 plus $`2u`$ times column $`-n`$. The off-diagonal entries involving index 0 agree by $`\eta u^2 f_{d+2n}=f_d-\mathbf1_{d\ge0}/d!`$. At the corner these simultaneous substitutions give $`P_{00}-1/2`$, so the actual determinant adds the even term $`\det P_{\rm int}/2`$. In the substituted determinant only two terms are odd. Row 0 with column $`-n`$ contributes $`u`$ times its determinant. Transposing and reflecting the indices about $`n-1`$, then reversing both index orders, gives row set $`R_2`$ and consecutive column indices starting at 0. Row $`n`$ with column 0 contributes $`\epsilon u`$ times its determinant. Moving the row $`n`$ from first to last cancels $`\epsilon`$ and gives row set $`R_1`$. Thus
$$
 \frac{F(u)^2-F(-u)^2}{2}
 =u\sum_{q\ge0}(\mathcal D_q(R_1)+\mathcal D_q(R_2))u^{2q}.
$$

To see the coefficient of an ordinary determinant with row indices $`r_i`$ and consecutive column indices $`j=0,\ldots,l-1`$, choose the $`u^{2k_i}`$ term in each row. The resulting entries are $`1/(r_i+2nk_i-j)!`$, with a negative factorial interpreted as a zero entry. Multiplying row $`i`$ by $`(r_i+2nk_i)!`$ gives the monic falling factorials of degrees $`j`$. Their determinant is the signed Vandermonde. This proves both coefficient identities and hence the formulas for $`b_{1,n},\ldots,b_{5,n}`$.


## The normalized winding target

Put $`V_R=\prod_{x<y\in R}(y-x)/\prod_{x\in R}x!`$ and $`g_R(x;D)=x!/(x+D)!\prod_{y\ne x}(x+D-y)/(x-y)`$. If two distinct rows $`x,y`$ each move by $`2n`$, their difference in the moved determinant equals their original difference. The individual row factors $`g_R(x;2n)g_R(y;2n)`$ instead multiply that pair's Vandermonde factors as though each moved alone. Compensating for this yields
$$
 \frac{\mathcal D_2(R)}{16 V_R}
  = \sum_{x\in R}g_R(x;4n)+
    \sum_{x<y\in R}g_R(x;2n)g_R(y;2n)
        \frac{(x-y)^2}{(x-y)^2-4n^2}.
$$
All row differences have absolute value below $`2n`$, so the latter denominators are nonzero.

The height-four and height-five identities give
$$
 b_{5,n}
 =\tfrac12\big(\mathcal D_2(R_1)+\mathcal D_2(R_2)-b_{1,n}\mathcal D_2(R_0)\big)
 -(b_{1,n}^2+b_{2,n})b_{3,n}+\tfrac12 b_{1,n}b_{2,n}^2 .
$$
For two rows, discard the compulsory first step in the top row and the compulsory last step in the bottom row. If $`u,v`$ are the row lengths between those steps, validity is exactly $`0\le v\le u-1\le n-1`$, by the down-left comparisons. Thus the remaining two row counters trace a Dyck path of semilength $`n-1`$, giving $`a_{2,n}=\mathop{\mathrm{Cat}}\nolimits _{n-1}`$ and $`(n!)^2 b_{2,n}=1/[2(2n-1)]`$. In particular, with
$$
 S_n=\frac{(n!)^5}{2}
 \left(\mathcal D_2(R_1)+\mathcal D_2(R_2)-\frac{\mathcal D_2(R_0)}{n!}\right),
\quad
 g_n=\frac{a_{3,n}}{M_3(n)},\quad d_n=\frac{4n-1}{4n-2},\quad
 k_n=\frac1{8(2n-1)^2},
$$
we have $`a_{5,n}/M_5(n)=S_n-d_ng_n+k_n`$. Substituting $`t_3(n)g_{n+1}+g_n=J(n)`$ into the mixed relation gives the following target for $`S_n`$.

## The width certificate

The remaining identity for the normalized winding expression $`S_n`$ is
$$
\begin{aligned}
 t_5 S_{n+1}-S_n={}&-\left(d_n+\frac{t_5 d_{n+1}}{t_3}+\frac{u(n)}2\right)g_n\\
 &+\frac{t_5 d_{n+1}}{t_3}J(n)-t_5k_{n+1}+k_n-\frac{27}4u(n)R(n).
\end{aligned} \tag{1}
$$
Here $`u`$ is the original Kauers–Koutschan factor, $`J`$ is Sun's normalized forcing and $`R`$ is the explicit quotient in the three-row reduction. Also $`t_k=M_k(n+1)/M_k(n)`$, $`g_n=a_{3,n}/M_3(n)`$, $`d_n=(4n-1)/(4n-2)`$, and $`k_n=1/[8(2n-1)^2]`$, with $`M_k(n)=(kn)!/(n!)^k`$. The standard-library verifier checks identities in $`\mathbb Q(n)`$ and their denominator conditions.

### A square and its edge corrections

Use
$$
\begin{gathered}
 F_k(x)=(-1)^x\binom{kn-1}{x},\quad
 \langle f\rangle_k=\sum_{x=0}^{n-1} F_k(x)f(x),\quad
 W_k=F_k(n-1),\quad W=W_2,\quad
 \zeta=\frac{n!(2n)!}{(3n)!},\\
 P_2=\frac{8(n!)^4}{(2n)!^2}=\frac{2}{W^2},\quad
 P_4=\frac{8(n!)^4}{(4n)!},\quad \frac{P_4 W_4}{P_2}=\frac{W\zeta}{2},\\
 p_n(x)=1-\frac{2n}{3n-x},\quad q_n(x)=1-\frac{2n}{n+1+x},\quad
 K_n(d)=\frac{d^2}{d^2-4n^2},\quad
 s_n(x)=1-\frac{4n}{5n-x}-\frac{4n}{n+1+x}.
\end{gathered}
$$
The two-winding calculation gives
$$
\begin{aligned}
\frac{S_n}{P_2}={}&
 \frac12\sum_{x,y=0}^{n-1}F_2(x)F_2(y)
 [p_n(x)p_n(y)+q_n(x)q_n(y)-1]K_n(x-y)\\
 &+W\langle K_n(n-1-x)\rangle_2
  +\zeta\left(\left\langle\frac{x+n+1}{x+3n+1}\right\rangle_2-\frac W2\right)\\
 &+\frac{P_4}{P_2}\big(\langle s_n\rangle_4+2W_4\big)
  + \frac8{M_5(n)P_2}.
\end{aligned} \tag{2}
$$
In $`R_0,R_2`$ write $`x=n-2-r`$ for an interval row $`r`$. In $`R_1`$ write $`x=n-r`$. The factors $`V_R`$ are $`1,1/n!,1/n!`$ for $`R_0,R_1,R_2`$, respectively. For a displacement $`D=2n`$ or $`4n`$, the three values $`g_R(r;D)`$ on the intervals have common factor $`(-1)^x\binom{D-1}{x}/D!`$, multiplied by $`1`$, $`1-D/(n+D-x)`$, $`1-D/(n+1+x)`$, respectively. For $`R_0`$, the product above and below $`r`$ gives the unsigned numerator $`(r+D)!/[D(D-x-1)!]`$ and denominator $`r!x!`$, with sign $`(-1)^x`$ in the quotient. For $`R_1`$, with its first index $`1`$, the factor in the quotient is $`r/(r+D)`$ after cancellation. For $`R_2`$ the extra row multiplies the $`R_0`$ quotient by $`(r+D-2n+1)/(r-2n+1)`$. The extra row $`r=2n-1`$ itself has $`g_{R_2}(r;D)=n!/(n+D)!`$.

Extend both shorter intervals to $`x=n-1`$. In the pair sum $`q_n(n-1)=0`$, and subtracting the shorter $`R_0`$ instead of the full square restores $`W\langle K_n(n-1-x)\rangle_2`$. The diagonal contributes zero. Pairing the extra row with an interval row uses
$$
 q_n(x)K_n(n+1+x)=\frac{x+n+1}{x+3n+1}\qquad (0\le x\le n-2).
$$
The extended, simplified sum adds the endpoint $`W/2`$. In the single-row sum, the net correction at that endpoint is $`2W_4`$, since $`4n/(n+1+x)=2`$ there. The extra row at displacement $`4n`$ contributes $`8/M_5(n)`$ to $`S_n`$.

### Transport of the pair pole

With $`h=2n`$, set
$$
\begin{aligned}
 B(x)&=\frac{h(h+1)}{(h-x)(h+1-x)},&
 L&=\frac{(5n+1)^{\overline5}}{4(n+1)^3(2n+1)^2},\\
 r(x)&=\frac{x-h+1}{x+1},&
 r_2(x)&=r(x)r(x+1),&
 r_t(x)&=\frac{x-h+1}{x+h+1}.
\end{aligned}
$$
An overline denotes a rising factorial. On the common square $`0\le x,y\le n-1`$, the ratio of the new to the old weight in one coordinate is $`B`$, and $`L=t_5P_2(n+1)/P_2(n)`$. Let $`T_x f(x,y)=r(x) f(x+1,y)`$ and $`T_y f(x,y)=r(y) f(x,y+1)`$. The weighted sums of $`(T_x^2-1)U`$ and $`(T_xT_y-1)V`$ are finite boundary differences, since $`r(x)=F_2(x+1)/F_2(x)`$.

At width $`n+j`$, $`j=0,1`$, let $`c_0=-1,c_1=L`$, $`h_j=2(n+j)`$, and $`A=B^j f`$ for $`f=p_{n+j},q_{n+j},1`$, with respective signs $`\varepsilon=1,1,-1`$. The kernel splits as
$$
 K_{n+j}(x-y)=1+(n+j)\left(\frac1{x-y-h_j}+\frac1{y-x-h_j}\right).
$$
The half-square factor gives $`c_j\varepsilon\langle A\rangle_2^2/2`$ from the constant term. Symmetry gives one full oriented pole term from the other two terms. For $`A`$ bounded at infinity with simple residues $`A_a`$ at $`x=a`$, use
$$
 \frac{A(x)A(y)}{x-y-h_j}
 =\frac{A(y+h_j)A(y)}{x-y-h_j}
 -\sum_a\frac{A_a}{x-a}\frac{A(y)}{y+h_j-a}. \tag{3}
$$
Consequently the two diagonal terms are
$$
 \frac{-n\mathcal A_n(y)}{x-y-h}+U(x,y),\qquad
 U(x,y)=\frac{\phi(y)}{x-y-h-2},
$$
where
$$
 \mathcal A_m(y)=1-\frac{4m}{3m-y}-\frac{4m}{3m+y+1},\qquad
 \phi(y)=L\cdot(n+1) B(y)B(y+h+2)\mathcal A_{n+1}(y).
$$
Indeed $`p_m(y+2m)p_m(y)+q_m(y+2m)q_m(y)-1=\mathcal A_m(y)`$. Write $`U=T_x^2U-(T_x^2-1)U`$ and apply the divided difference in (3) to $`r_2(x)`$ in $`T_x^2U`$. Together with the old diagonal this leaves
$$
 \frac{\rho(y)}{x-y-h},\qquad
 \rho(y)=-n\mathcal A_n(y)+r_2(y+h)\phi(y).
$$
The corresponding products of one-dimensional moments have negative sign, from (3).

The flat certificate gives the coefficients of a rational function $`Z`$ with polynomial part $`n(x+2n)/(4n-1)`$ and nine simple poles. Each residue is encoded by its numerator and monic denominator in $`\mathbb Q(n)`$. The verifier checks
$$
 r_t(y) Z(y+1)-Z(y)=\rho(y). \tag{4}
$$
One can reconstruct the residues by descending the pole chains $`3n+1,3n+2,3n+3`$, $`-3n-3,-3n-2,-3n-1`$, and $`2n,2n+1`$. At pole $`a`$ where $`r_t`$ is regular, take $`r_t(a)`$ times the residue of $`Z`$ at $`a+1`$, minus the residue of $`\rho`$ at $`a`$. The residue at $`-2n-1`$ is determined by (4) at the shifted pole $`-2n-2`$. The identity check includes the conditions at all ends of these chains.

Since $`r(y+h)r(y)=r_t(y)`$, use $`V_+(x,y)=Z(y)/(x-y-h)`$. Expanding $`(T_xT_y-1)V_+`$ by (3)'s divided difference gives $`\rho(y)/(x-y-h)`$ minus separated terms with $`r`$'s residues and numerator $`r(y)Z(y+1)`$. Replacing the original diagonal by this difference therefore adds those separated terms. Use the symmetric $`V(x,y)=V_+(x,y)+V_+(y,x)`$ to write the boundary with half weight.

Put $`I^{(k)}_a=\langle1/(x-a)\rangle_k`$. If $`(r_2)_a,r_a`$ are the simple residues of $`r_2,r`$, respectively, the part of $`(t_5S_{n+1}-S_n)/P_2`$ from the separated terms on the common square is
$$
\begin{aligned}
 S={}&\sum_{j,f}c_j\varepsilon\left(
 \frac{\langle A\rangle_2^2}{2}
 -(n+j)\sum_a A_a I_a^{(2)}
                  \left\langle\frac{A(x)}{x+h_j-a}\right\rangle_2\right)\\
 &-\sum_a(r_2)_a I_a^{(2)}
                 \left\langle\frac{\phi(x)}{x+h-a}\right\rangle_2
 +\sum_a r_a I_a^{(2)}
                 \left\langle\frac{r(x)Z(x+1)}{x+h-a}\right\rangle_2 .
\end{aligned} \tag{5}
$$

### The width strips and exceptional row

The $`U`$ shift subtracts rows $`n,n+1`$ and adds rows $`0,1`$. Put $`U_i(x)=U(i,x)`$, $`V_i(x)=V(i,x)`$. The two transport boundaries contribute
$$
\begin{aligned}
 E_U={}&W\langle U_n\rangle_2-
 \frac{n-1}{n+1}W\langle U_{n+1}\rangle_2
 +\langle U_0\rangle_2-(2n-1)\langle U_1\rangle_2,\\
 E_V={}&-W\langle V_n\rangle_2+WV(n,0)+\frac{W^2}{2}V(n,n)
        -\langle V_0\rangle_2+\frac12V(0,0).
\end{aligned}
$$
Here $`F_2(n)=-W`$ and $`F_2(n+1)=W(n-1)/(n+1)`$. The second identity sums the symmetric kernel over $`[1,n]^2`$ minus $`[0,n-1]^2`$ with half weight. Common interior entries cancel, and each corner is counted once.

Let $`e=-2(2n+1)W/(n+1)`$ be the new weight at $`x=n`$. The new outside square strip and the old and new $`R_0`$ strips from (2) give
$$
 E_K=L e\left\langle B(x)[p_{n+1}(n)p_{n+1}(x)+q_{n+1}(n)q_{n+1}(x)]
                               K_{n+1}(n-x)\right\rangle_2
     -W\langle K_n(n-1-x)\rangle_2.
$$
In the new square the corner is zero. The added strip from $`R_0`$ cancels the $`-1`$ in the kernel factor. For the exceptional pair put $`z=(n+1)(2n+1)(2n+2)/(3n+1)^{\overline3}=\zeta(n+1)/\zeta(n)`$. With $`f_m(x)=(x+m+1)/(x+3m+1)`$, its difference is
$$
 E_X=\zeta\big(Lz\langle B f_{n+1}\rangle_2-\langle f_n\rangle_2+W/2\big).
$$
At the new endpoint $`f_{n+1}(n)=1/2`$, so the added term cancels its subtraction. The exceptional single $`8/M_5(n)`$ in $`S_n`$ cancels under $`t_5S_{n+1}-S_n`$.

For the ordinary singles put
$$
 L_4=\frac{(5n+1)^{\overline5}}{(n+1)(4n+1)^{\overline4}},\qquad
 B_4(x)=\frac{(4n)^{\overline4}}{(4n-x)^{\overline4}},\qquad
 e_4=-\frac{(4n)^{\overline4}}{n(3n+1)^{\overline3}}W_4.
$$
These are $`t_5P_4(n+1)/P_4(n)`$, the new-to-old weight ratio, and the new endpoint weight. The contribution is
$$
 E_4=\frac{P_4}{P_2}\left(
 \langle L_4B_4s_{n+1}-s_n\rangle_4
            +L_4 e_4[s_{n+1}(n)+2]-2W_4\right).
$$
Thus $`(t_5S_{n+1}-S_n)/P_2=S+E_U+E_V+E_K+E_X+E_4`$.

### Exact evaluation of the moments

Writing $`x^{\underline j}=x(x-1)\cdots(x-j+1)`$, lower the two binomial entries and take an alternating prefix sum to get
$$
 \langle x^{\underline j}\rangle_k
  =\frac{(k-1)n}{kn-1-j}(n-1)^{\underline j}W_k,
 \qquad 0\le j<n.
$$
At each simple pole use
$$
 I^{(k)}_a=\frac{a-kn}{a}I^{(k)}_{a-1}
                     +\frac{(k-1)nW_k}{a(n-a)}. \tag{6}
$$
To obtain (6), sum $`(x+1)F_k(x+1)/(x+1-a)=(x-kn+1)F_k(x)/(x+1-a)`$ for $`0\le x<n`$. Shift the left side and use $`F_k(n)=-(k-1)W_k`$. This applies when both poles lie outside the interval and the displayed divisors are nonzero. Alternating binomial sums give
$$
 I^{(k)}_{-1}=\frac{1+(k-1)W_k}{kn},\qquad I^{(k)}_{kn}=-\frac{W_k}{kn}.
$$
For $`k=2`$, reflection $`x\mapsto 2n-1-x`$ in the second half of the full alternating binomial sum yields
$$
 I^{(2)}_{3n}+I^{(2)}_{-n-1}
 =\int_0^1 t^n(1-t)^{2n-1}\,dt=\frac{\zeta}{2n}.
$$
Also the two one-winding terms in $`2b_{3,n}`$ give
$$
 g_n=\frac{\langle p_n+q_n\rangle_2+\zeta}{W}
         -\frac1{2(2n-1)}
     =d_n+\frac{4n I^{(2)}_{3n}}{W}.
$$
The extra $`\zeta`$ comes from $`g_{R_2}(2n-1;2n)`$, and the endpoint $`q_n(n-1)`$ is zero. For the second equality use the reflection identity and $`\langle1\rangle_2=nW/(2n-1)`$. This gives two more representatives for $`k=2`$.

Split each rational moment input into a polynomial and simple partial fractions over $`\mathbb Q(n)`$. Expand the polynomial in falling factorials and apply (6) along each integer-offset chain of poles. The verifier treats the unused representatives as independent formal variables. In the $`E_4`$ bracket, the $`I^{(4)}_{5n}`$ and $`I^{(4)}_{-n-1}`$ terms cancel, leaving a coefficient times $`W_4`$. Replace $`P_4W_4/P_2`$ by $`W\zeta/2`$. The verifier compares the resulting formal polynomial $`S+E_U+E_V+E_K+E_X+E_4`$ to $`W^2/2`$ times the right side of (1). The coefficient difference is exactly zero. In particular all unused representatives and the $`W\zeta`$ terms cancel.

### Width range and replay

Equation (2) holds for $`n\ge2`$. The transports evaluate $`U`$ only on $`0\le x\le n+1,\ 0\le y\le n-1`$, and $`V`$ only on $`0\le x,y\le n`$. Their diagonal denominators are nonzero throughout. The poles of $`\phi`$ and $`Z`$ are outside these index intervals. All moment poles and every intermediate pole reached by (6) are affine in $`n`$. The verifier checks that each stays below zero or at least $`n`$ on its symbolic range $`n\ge4`$. It checks that every width denominator in its rational operations is nonzero in that range and counts the smaller widths directly.

Together with the winding identities and the mixed first-order reduction, (1) proves the exact OEIS A181199 recurrence and Kauers–Koutschan's Conjecture 19 for every positive width. Run `python3 -I -S verify.py` to verify the arithmetic and initial widths. The replay uses coefficient identities and finite summation formulas. The small-width enumerations also check the derivation against the source's fillings. [Source recurrence](https://oeis.org/A181199/internal) · [Conjecture 19](https://arxiv.org/html/2303.02793#S6.SS4)
