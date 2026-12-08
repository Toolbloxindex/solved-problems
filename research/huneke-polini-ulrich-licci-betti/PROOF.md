# Six-generator bounds for families of Artinian licci ideals of regularity three in three variables

## Theorem 1

Let $S=k[x,y,z]$ over any field, and let $I$ be a homogeneous $(x,y,z)$-primary ideal that is licci in $S_{(x,y,z)}$. Suppose $\operatorname{reg}(S/I)=3$. Then $\mu(I)\le T_3(S/I)=6$ in each of the following cases.

1. $I$ contains a linear form or $\dim_k I_2\ge2$.
2. $I_2$ is spanned by a quadric defining a geometrically smooth plane conic.
3. $\dim_k I_2=1$ and $\dim_k(S/I)_3\in\{1,2,5,6,7\}$.
4. $\dim_k I_2=1$ and over an algebraic closure the projective base locus of $I_3$ is empty or contains a finite subscheme of length $\dim_k(S/I)_3-1$, with $2\le\dim_k(S/I)_3\le4$.

The top Koszul homology in degree $j+3$ is the degree-$j$ socle. The last nonzero degree here is three, so the top shift is six. [Huneke, Polini and Ulrich, Conjecture 1.2, p. 2](https://arxiv.org/pdf/2608.06019v1#page=2)

## Graded tangent dimensions

Write $A=S/I$, $\lambda=\dim_k A$, and $t_d=\dim_k\operatorname{Hom}_S(I,A)_d$. Field extension preserves the graded Betti numbers and the licci hypothesis, by flat extension of a local linkage chain and localization at the extended maximal ideal. In the proof we work over an algebraic closure. Buchweitz's twisted conormal equality for an Artinian licci quotient gives
$$
\sum_d t_d=3\lambda.
$$
Indeed, the $k$-dual of $(I/I^2)\otimes_A\omega_A$ is $\operatorname{Hom}_A(I/I^2,A)$, because $\omega_A\cong\operatorname{Hom}_k(A,k)$. Localization at the support does not change this dimension. [Huneke, Polini and Ulrich, discussion preceding (2), p. 7](https://arxiv.org/pdf/2606.11467v1#page=7)

Let $H(z)=\sum_j h_j z^j$ be the Hilbert series of $A$, with $h_j=0$ outside its support. The exact sequence with kernel $I$ gives $\operatorname{Ext}^1_S(A,A)\cong\operatorname{Hom}_S(I,A)$, since the restriction map $\operatorname{Hom}_S(S,A)\to\operatorname{Hom}_S(I,A)$ vanishes. Graded finite-length duality pairs $\operatorname{Ext}^i_S(A,A)_d$ with $\operatorname{Ext}^{3-i}_S(A,A)_{-d-3}$. One way to see the pairing is to dualize a bounded complex of finite free modules computing $\mathbf R\operatorname{Hom}_S(A,A)$, using $\mathbf R\operatorname{Hom}_S(-,S(-3)[3])$ as the $k$-dual on finite-length cohomology. The perfect-complex tensor-Hom adjunction identifies this dual with $\mathbf R\operatorname{Hom}_S(A,A)(-3)[3]$. This is the singly graded form of the same duality used by Ramkumar and Sammartano. [Lemma 2.2](https://arxiv.org/pdf/1910.07662v3#page=7)

If $F_\bullet$ is a graded free resolution of $A$, its alternating shift polynomial is $H(z)(1-z)^3$. Applying $\operatorname{Hom}_S(-,A)$ inverts the shift polynomial, so the Euler characteristic of the resulting complex is the coefficient of $z^d$ in $H(z)H(z^{-1})(1-z^{-1})^3$. Consequently
$$
D_d:=t_d-t_{-3-d}
 =h_d-h_{-3-d}-[z^d]H(z)H(z^{-1})(1-z^{-1})^3.
$$
The pairs of indices represented by $d\ge-1$ partition the integers. Thus
$$
 \dim_k\operatorname{Hom}_S(I,A)
 =\sum_{d\ge-1}\lvert D_d\rvert+2\sum_{d\ge-1}\min(t_d,t_{-3-d}).
$$
For $h=(1,3,6-q,b)$, the following rows are the evaluations used below. The displayed triples are $(D_{-1},D_0,D_1)$. All $D_d$ for $d\ge2$ vanish. The last column is $3\lambda-\sum\lvert D_d\rvert$.

| $q$ | $b$ | Differences | Last column |
| --- | --- | --- | --- |
| 1 | 1 | $(24,11,1)$ | $-6$ |
| 1 | 5 | $(28,15,5)$ | $-6$ |
| 1 | 6 | $(44,11,6)$ | $-16$ |
| 1 | 7 | $(66,5,7)$ | $-30$ |
| 2 | 0 | $(22,8,0)$ | $-6$ |
| 2 | 5 | $(32,3,10)$ | $-6$ |
| 3 | 1 | $(6,9,3)$ | $6$ |
| 3 | 3 | $(12,3,9)$ | $6$ |
| 3 | 4 | $(24,-3,12)$ | $-6$ |

## A flat family from the cubic base locus

**Lemma 2.** Suppose $I_1=0$, $I_4=S_4$, and the projective zero locus of $I_3$ contains a finite subscheme $Z$ of length $r$. Choose a linear form $\theta$ nonvanishing on $Z$ and suppose evaluation $A_3\to D=H^0(Z,\mathcal O_Z)$, given by division by $\theta^3$, is onto. Then $A$ deforms flatly to the disjoint union of a quotient with Hilbert function $(1,3,h_2,h_3-r)$ supported at the origin and a finite subscheme of length $r$ in an affine plane.

**Proof.** Choose a subspace $L\subset A_3$ on which evaluation is an isomorphism, and set $A'=A/L$. Here $L$ is an ideal because it is in the top degree. In the product $A'[t]\oplus D[t]$, take the image $B$ of $S[t]$ under the two maps consisting of the quotient map to $A'[t]$ and the substitution $u\mapsto t(u/\theta)|_Z$ for $u\in S_1$. The image includes $0\oplus t^3D[t]$ by the choice of $L$. It is finite and free over $k[t]$, as a submodule of a finite free module over a PID. Over $t\ne0$ the two quotients are disjoint, since $\theta$ is nilpotent on the first and equal to $t$ on the second. Hence the rank is $\dim_k A'+r=\lambda$. For a homogeneous $f\in I$ of degree at most three the substitution vanishes on $Z$. In degree two this follows from $\theta I_2\subset I_3$. For $\deg f\ge4$, its image belongs to $0\oplus t^4D[t]\subset tB$. Thus $S/I$ surjects onto $B/tB$. The equal dimensions give an isomorphism. $\square$

If $r\le4$, evaluation is always onto. After dehomogenizing with $\theta$, the subspaces of $D$ spanned by polynomials of degree at most $j$ grow strictly until they equal $D$, since consecutive equality gives stability under multiplication by the affine coordinates. They start in dimension one, so degree $r-1$ suffices. Every finite scheme of length at least $r$ over an algebraically closed field contains a subscheme of length $r$: take a composition series of its coordinate ring as a module over itself, with one-dimensional factors. A positive-dimensional projective base locus contains arbitrarily many distinct closed points.

A length-$r$ subscheme of a plane has tangent dimension $3r$ in affine three-space. In the plane the dimension is $2r$: finite-length duality in two variables gives $\dim\operatorname{Ext}^2(D,D)=\dim\operatorname{Ext}^0(D,D)=r$, and the alternating sum from any finite free resolution is zero because its alternating rank is zero. The plane equation adds an independent copy of $D$ to the normal tangent space, since the conormal module of the ideal $(\theta-t,J)$ over the quotient splits as the conormal module of the plane ideal $J$ plus the free class of $\theta-t$. Tangent dimensions add on a disjoint union. Upper semicontinuity of tangent dimension in the finite flat family of Lemma 2 therefore gives an excess over $3\lambda$ at $I$ whenever the origin summand has an excess over three times its length.

## Cases with several quadrics

If $I$ contains a linear form, its image in a two-variable polynomial ring has the same quotient regularity. Over an infinite field, after an initial-ideal degeneration its minimal generators in degree at most four number at most five: in two variables a monomial ideal with maximum minimal-generator degree at most four has at most five minimal generators, because the exponents of either variable in an antichain are all distinct. The quotient has no degree-four part, so the initial ideal also has maximum generator degree at most four. The initial monomials of a Gröbner basis with one lift per minimal generator generate the original ideal by division. Adding the linear form gives at most six generators.

If $I_2$ contains a regular pair, quotient by those quadrics. The one-dimensional graded complete intersection is free of rank four over a polynomial subring generated by a homogeneous linear nonzerodivisor, as is seen by lifting a homogeneous basis modulo that nonzerodivisor. The image of $I$ is a submodule of a free module over a PID of rank at most four. Four generators of that submodule and the two quadrics suffice.

Assume now $I_1=0$ and no regular quadric pair exists. All quadrics have a common linear factor $\ell$ if $q=\dim_k I_2\ge2$: each quadric must share a factor with a fixed quadric and a vector space over an infinite field cannot be the union of finitely many proper subspaces. A common factor of degree two would force $q=1$. In particular $q\le3$.

Suppose $q=2$. Write $I_2=\ell\langle a_1,a_2\rangle$ and set $Q=(\ell a_1,\ell a_2)$. In degrees three and four $S/Q$ has dimensions five and six, respectively, since $Q=\ell(a_1,a_2)$. Let $g_4=\dim_k S_4/(S_1I_3)$. Then the cubic generator count is $5-b$ and $\mu(I)=7-b+g_4$. If $\mu(I)\ge7$, then $g_4\ge b$. We have $1\le b\le5$ and the tangent bound excludes $b=5$.

For $b\le3$, the ideal generated by $I_2$ and $I_3$ has quotient Hilbert function $b,g_4$ in degrees three and four. The degree-three Macaulay increase of each of $1,2,3$ is itself, so $g_4=b$. Gotzmann persistence makes the quotient Hilbert polynomial equal to $b$, and hence its projective scheme has length $b$. [Gotzmann, persistence theorem](https://doi.org/10.1007/BF01214566), [Gotzmann, original article, p. 61](https://gdz.sub.uni-goettingen.de/download/pdf/PPN266833020_0158/PPN266833020_0158.pdf#page=68)

For $b=4$, write $(I_2,I_3)=(Q,f)$ where $f$ is a cubic. If $\ell\mid f$, the base locus contains the line $\ell=0$. Otherwise the image of $S_1 f$ modulo $Q$ has dimension at least two by restriction to that line. Its dimension is at most two because $g_4\ge4$. It follows that $\ell f$ vanishes modulo $Q$, since the two independent multiples on the line span the entire image. Thus $f\in(a_1,a_2)$. Also $(Q,f):\ell=(a_1,a_2)$, since in an expression $\ell h=\ell p+fu$ divisibility forces $\ell\mid u$, and $p,f\in(a_1,a_2)$. The exact sequence for multiplication by $\ell$ now shows that the projective scheme of $(Q,f)$ has length four: its Hilbert polynomial is the sum of those of $S/(a_1,a_2)$ and $S/(\ell,f)$, of lengths one and three. In all cases a subscheme of length $b$ is available. Lemma 2 leaves Hilbert function $(1,3,4)$ at the origin, and the $(q,b)=(2,0)$ row contradicts the tangent equality.

Suppose $q=3$. Then $I_2=\ell S_1$ and $\ell$ is a linear socle element. All cubics surviving in $A$ come from two variables, so $b\le4$. The table excludes $b=4$. If $b=1$ or $3$ and $\mu(I)\ge7$, the at least four cubic and quartic generators can be mapped independently to $k\ell$ via $I/\mathfrak m I$. These give $t_{-2}+t_{-3}\ge4$. In those rows $D_{-1},D_0$ are positive, so the formula adds at least eight to $\sum\lvert D_d\rvert$, exceeding the allowance of six.

For $b=2$, choose the other variables $u,v$. The ideal is $\ell\mathfrak m + (W)+(u,v)^4$ with $W\subset k[u,v]_3$ of dimension two. If $\mu(I)\ge7$, the quartic generator count must be at least two, so $\dim k[u,v]_1W\le3$. Therefore the two cubics span $g\langle u,v\rangle$ for a quadratic $g$. In fact a linear syzygy between the two independent cubics has independent coefficients and forces that factorization. Over the algebraic closure $g$ is equivalent by a linear change to $u^2$ or $uv$. The resulting ideal is monomial, where the bound follows from Huneke, Polini and Ulrich. [Theorem 2.3](https://arxiv.org/abs/2606.11467v1)

## A single quadric

Write $I_2=kQ$. The cubic generator count is $7-b$ and $\mu(I)=8-b+g_4$, where $g_4=\dim_k S_4/(S_1I_3)$. The permitted values of $b$ are initially one through seven. The tangent bound rules out $1,5,6,7$ for every licci ideal in this case.

If the cubic base locus is empty, choose a complete intersection $C=(Q,f,g)\subset I$ of degrees $(2,3,3)$ with $f,g\in I_3$. Existence follows by choosing $f$ away from the factors of $Q$, then $g$ away from the finitely many points of $Q=f=0$. For $J=C:I$, perfect pairing in $S/C$ gives $h_{S/J}=(1,3,5-b)$ by subtracting the reflection of $h_A$ in socle degree five. Also $\mu(I)\le3+\dim_k\operatorname{Soc}(S/J)$, since $I/C$ is the shifted canonical module of $S/J$. If $h_2(S/J)=1$ or $2$, there is at most one linear socle dimension when $h_2=2$, and at most two if $h_2=1$. Indeed multiplication factors through the symmetric square of degree one modulo its socle. If $h_2(S/J)=3$, a linear socle element $u$ would force $J_2=uS_1$ and $\mu(J)=3+10-6=7$, since $J_3=S_3$. This contradicts the low-Loewy-length theorem for the licci residual $J$. In each case its type is at most three. [Huneke, Polini and Ulrich, Theorem 3.1](https://arxiv.org/abs/2606.11467v1)

If instead the base locus contains a subscheme of length $b-1$, Lemma 2 leaves Hilbert function $(1,3,5,1)$ at the origin. Its tangent lower bound is 36 and its length is ten. The resulting excess contradicts the tangent equality for $I$. This handles $b=2$ whenever the base locus is nonempty.

Finally suppose $Q$ defines a smooth conic and $\mu(I)\ge7$. Over the algebraic closure, restriction identifies $(S/(Q))_d$ with the binary forms of degree $2d$, with multiplication compatible. Thus the image $W$ of $I_3$ is a subspace of the binary sextics of dimension $w=7-b$. Multiplication by binary quadrics gives a space of dimension $9-g_4\le w+3$. For a nonzero homogeneous binary subspace, multiplication by the linear forms grows dimension by at least one, as seen by taking leading monomials in the two ordered variables. If the growth is exactly one, the subspace is a fixed factor times a full space of binary forms. To prove this, let $U$ be the subspace and $U^-$ the forms one degree lower whose two variable multiples lie in $U$. The intersection of the two variable multiples of $U$ identifies with $U^-$, so $\dim U^-=\dim U-1$. Its variable multiples span $U$ by the lower bound on growth. Apply induction on $\dim U$ with the one-dimensional case immediate.

The two successive growths from $W$ sum to at most three. If the first is one, the fixed factor of $W$ has degree $6-w+1=b$. If the first is two, the second is one, and the first product space has a fixed factor of degree $7-(w+2)+1=b-1$. The gcd of the first product space equals the gcd of $W$, because both variable multiples occur. In both cases the common zero subscheme on the smooth conic contains a divisor of length $b-1$. The preceding flat-family argument gives the contradiction. This proves Theorem 1.


## Verification

The written proof received independent AI mathematical review and the arithmetic was replayed with separate exact programs. Human specialist review and Lean formalization remain pending. [Replay instructions](REPLAY.md)
