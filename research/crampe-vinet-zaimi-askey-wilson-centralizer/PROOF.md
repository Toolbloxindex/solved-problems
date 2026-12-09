# Three-spin centralizers: generic Askey–Wilson presentations, a Casimir repair, and counterexamples to the quantum block and classical Racah conjectures

Tomás Correia · Independent researcher · Version 1.0

## Abstract

For three finite-dimensional irreducible representations of quantum sl(2), we prove that both Askey–Wilson quotient presentations proposed by Crampé, Vinet and Zaimi give the diagonal centralizer at a generic deformation parameter. The classification of finite-dimensional simple modules and the splitting of self-extensions give the generic result. We construct infinitely many equal-spin examples in which their block presentation fails at positive real parameters greater than one. Adding the Askey–Wilson Casimir relation repairs the block presentation at every nonzero complex parameter that is not a root of unity. We also disprove the classical Racah-algebra presentation conjectured by Crampé, Poulain d’Andecy and Vinet, using a Pell family whose first member has three spin-six factors. The proofs use algebraic arguments and an exact rational computation to separate the two quantum presentations. The written proofs have independent machine review.

## Introduction

Intermediate and total Casimirs generate the commutant of the diagonal quantum $\mathfrak{sl}_2$ action on a tensor product of three simple modules. Crampé, Vinet and Zaimi asked whether explicit Askey–Wilson relations and annihilating polynomials present this commutant. They proved the presentation in several small-spin cases, including triples with two spin-one-half factors. A later presentation for arbitrary identical spins uses braid generators and extra relations. The original block presentation uses the spectral polynomials for a prescribed total spin. The joint-difference presentation instead constrains differences of Casimir eigenvalues and includes a Casimir relation. The classical analogue asks for a Racah-algebra presentation of the corresponding $\mathfrak{su}(2)$ centralizer. [Crampé–Vinet–Zaimi, Proposition 4.2, Conjectures 4.1 and 4.2, Theorems 6.1, 7.1, 8.1 and 9.1](https://arxiv.org/abs/2008.04905v1) · [Crampé–Poulain d’Andecy–Vinet–Zaimi, Theorem 2.2](https://arxiv.org/abs/2206.11150v1) · [Crampé–Poulain d’Andecy–Vinet, Conjecture 2.1](https://arxiv.org/abs/1905.06346v1)

**Theorem 1.** For any nonnegative integer or half-integer spins $j_1,j_2,j_3$ and indeterminate $q$, the map of Conjecture 4.1 is an isomorphism over $\mathbb C(q)$. The direct sum in Conjecture 4.2 is isomorphic by the Casimir maps to the same centralizer. Both assertions also hold for each fixed triple at every nonzero complex non-root of unity outside a finite set.

**Theorem 2.** For each integer $m\ge 3$, there exists a positive real $q>1$ at which Conjecture 4.2 fails for $j_1=j_2=j_3=m+\tfrac12$. In the block of that total spin the quotient has a character, although the centralizer block is a full matrix algebra of size $2m+2$.

**Theorem 3.** Conjecture 2.1 of Crampé, Poulain d’Andecy and Vinet fails for three equal spins $s$ whenever
$$
  (4s+2)+(2x+1)\sqrt3=(2+\sqrt3)^n,\qquad
  n\ge 3\ \text{odd},\qquad x\in\mathbb Z_{\ge 0}.
$$
Each such $n$ gives positive integers $s,x$. The first pair is $(s,x)=(6,7)$. In total spin $s$, the Racah quotient has a character above a centralizer block of size $2s+1$.

**Theorem 4.** For every complex $q\ne0$ that is not a root of unity and every choice of spins, adjoining the Casimir relation (4.17) to each block of Definition 4.2 gives the centralizer presentation. At some positive real parameter for three spin-seven-halves factors, Conjecture 4.1 holds while Conjecture 4.2 fails. In (4.17), $K$ is the prescribed total-spin scalar of that block.

To prove Theorem 1, we use Huang’s classification of simple Askey–Wilson modules. The exponents in the structure constants fix their spectra, and the tridiagonal equations split their self-extensions. Theorems 2 and 3 use scalar representations of the stated quotients. The quantum counterexamples use the block presentation of Definition 4.2. The fourth theorem uses the Casimir relation to separate the two backtracking products at each vertex. Theorem 4 proves the original joint-difference presentation at the parameter where we separate the two conjectures. The behavior of that presentation across the full exceptional set is outside the results of this paper.

## The generic presentations

Write $J(a,b)=\{|a-b|,|a-b|+1,\ldots,a+b\}$ and $J(a,b,c)=\bigcup_{r\in J(a,b)}J(r,c)$. For $k\in J(j_1,j_2,j_3)$, the admissible intermediate spins for the first two factors form the interval of step one
$$
 S_A=S^k(j_1,j_2,j_3)=[L_A,H_A],\qquad
 L_A=\max(|j_1-j_2|,|j_3-k|),\qquad
 H_A=\min(j_1+j_2,j_3+k).
$$
Here and below intervals of spins have step one. The intervals $S_B,S_D$ come from the pairs $23,13$, respectively. All three have size $d_k$, the multiplicity of $V_k$.

Put $\chi_j=q^{2j+1}+q^{-2j-1}$, $T=\chi_0$, and $\Delta=q^2-q^{-2}$. The centralizer is $\bigoplus_k\operatorname{Mat}_{d_k}$ by the Clebsch–Gordan rule ([Crampé–Vinet–Zaimi, §3.1](https://arxiv.org/abs/2008.04905v1)). In Definition 4.1 the central element $K$ has squarefree annihilator $\prod_k(K-\chi_k)$. Lagrange interpolation gives central idempotents and splits that quotient into blocks with $K=\chi_k$. Definition 4.2 already fixes this scalar. Work in a single block of either presentation over an algebraic closure of $\mathbb C(q)$.

With $\alpha_i=\chi_{j_i}$, let
$$
 a_0=\alpha_1\alpha_2+\alpha_3\chi_k,\quad
 b_0=\alpha_2\alpha_3+\alpha_1\chi_k,\quad
 c_0=\alpha_1\alpha_3+\alpha_2\chi_k.
$$
The three defining relations of the Askey–Wilson algebra ([Crampé–Vinet–Zaimi, equations (2.16)–(2.18)](https://arxiv.org/abs/2008.04905v1)) have the cyclic form $A+[B,D]_q/\Delta=a_0/T$ and its rotations, where $[X,Y]_q=qXY-q^{-1}YX$. Also $D'=c_0/T-[B,A]_q/\Delta$. The three relations reorder any inverted pair in the order $A<B<D$ at the cost of terms of smaller degree. Together with the monic spectral polynomials for $A,B,D$, this gives a finite spanning set of ordered monomials with the three exponents bounded by the respective degrees. The Casimir maps from both blocks to $\operatorname{Mat}_{d_k}$ are surjective by [Crampé–Vinet–Zaimi, Proposition 4.2 and equations (4.25)–(4.30)](https://arxiv.org/abs/2008.04905v1).

### Spectra of the simple modules

Each simple module for a block is simple over the universal Askey–Wilson algebra, since the block is generated by $A,B,D$, with prescribed values for the three central parameters. Huang’s Theorem 4.7 describes a simple of dimension $n+1$ as $V_n(u,v,w)$, with $u,v,w$ determined up to independent inversions. The spectrum of $A$ is $q^{2i-n}u+q^{n-2i}u^{-1}$, $0\le i\le n$, with the corresponding formulas for $B,D$ using $v,w$. These eigenvalues are pairwise distinct for each generator because its annihilator is squarefree and Huang’s Lemma 5.1 applies. The central value $a_0$ is
$$
 a_0=(q^{n+1}+q^{-n-1})(u+u^{-1})+(v+v^{-1})(w+w^{-1}),
 \tag{1}
$$
and there are cyclic formulas for $b_0,c_0$. [Huang, Lemma 4.3, Theorem 4.7, Lemma 5.1 and the central-character formula](https://arxiv.org/abs/1210.1740v2) · [Crampé–Vinet–Zaimi, equations (5.1)–(5.6)](https://arxiv.org/abs/2008.04905v1)

For $A$, each $q^{2i-n}u$ is $q^{2j+1}$ or $q^{-2j-1}$ for an allowed spin $j$, since $z+z^{-1}=\chi_j$ has precisely those solutions for $z$. Its exponents progress by two. They cannot change sign. Crossing zero would require a zero exponent, which is forbidden, or successive exponents $-1,1$, which would repeat the eigenvalue. Invert $u$ if needed and write $u=q^{2x+n+1}$. The spin indices in the spectrum then run from $x$ to $x+n$ in steps of one. Use $y,z$ for the corresponding starts for $B,D$.

All coefficients in (1), written as a Laurent polynomial, are positive before collecting terms. The two exponents $2x$ and $2(x+n+1)$ occur on its right. Since its left side is $\chi_{j_1}\chi_{j_2}+\chi_{j_3}\chi_k$, the two half-exponents $x,x+n+1$ must belong to
$$
 \bigl\{|j_1-j_2|,\ |j_3-k|,\ j_1+j_2+1,\ j_3+k+1\bigr\}.
 \tag{2}
$$
The analogous condition holds for the other channels. If $[x,x+n]\subseteq S_A$, the only two members of (2) in $[L_A,H_A+1]$ are its endpoints. This forces $x=L_A$ and $x+n=H_A$. For Definition 4.2 this applies in every channel. In particular $n+1=d_k$.

In Definition 4.1 the difference polynomial for $K-A$ can leave one additional allowed spin. Indeed, a nonzero Laurent difference $\chi_k-\chi_j$ determines the ordered pair $(k,j)$. Only a zero difference can come from another ordered pair. Thus any allowed spin outside $S_A$ must be $j=k$, and then $k$ is in $J(j_1,j_2)$. Because $H_A\ge k$, this implies $L_A>k$ and $j_3>2k$. If the simple spectrum uses this extra point, it starts at $x=k$, and (2) gives $k=|j_1-j_2|$. If $L_A>k+1$, the spectrum would consist only of $k$, but $k+1$ is absent from (2). Therefore $L_A=k+1$, so $j_3=2k+1$. Condition (2) now allows only $n=0$ or $n=H_A-k$, the latter giving $n+1=d_k+1$.

If all three channels use extra points, all three pairwise differences of the $j_i$ equal $k$. Thus $k=0$ and the equal spins must all be $1$, since each third spin equals $2k+1$. In this case the genuine index in each channel is $1$, and the only possible indices are $0,1$. A dimension-two simple would have all three index sets equal to $\{0,1\}$. Then (1) has largest exponent four on the right, whereas $a_0=\chi_1^2+\chi_1\chi_0$ has largest exponent six. In dimension one, exponent six in (1) forces both $B,D$ to use spin $1$, and the equation for $b_0$ also forces $A$ to do so.

Otherwise at least one channel is genuine, and it fixes $n+1=d_k$. If another channel uses an extra point, the previous alternatives force $d_k=1$. For an extra point in $A$ we have $H_A=L_A=k+1$, $j_3=2k+1$, and $|j_1-j_2|=k$. For $k>0$, the formula for $H_A$ gives $j_1+j_2=k+1$; hence both $j_1,j_2$ are less than $2k+1$ and their channels cannot use extra points. For $k=0$, we have $j_3=1$ and $j_1=j_2$. The two other channels can use extra points only if $j_1=j_2=1$, which was already handled. With $B,D$ genuine and $n=0$, comparison of (1) with the actual centralizer module forces $A$ to have its genuine value too. The coefficient of the scalar $A$ in (1) is then $T\ne 0$. The argument applies with the channels permuted.

Thus for both definitions every simple has the spectra of the $\operatorname{Mat}_{d_k}$ module. Since the three spectra determine $u,v,w$ up to inversions, there is only one simple module $S$ up to isomorphism. This comparison uses the Casimir map to ensure existence of $S$.

### Splitting the self-extensions

Let $0\to S\xrightarrow{\iota} E\xrightarrow{\pi}S\to0$ be an extension over the algebraically closed field $F$ being used. Give $E$ the structure of a free module over $R=F[\epsilon]/(\epsilon^2)$, with $\epsilon$ acting by $\iota\pi$. Lifts of a basis of $S$ form an $R$-basis. All algebra generators commute with $\epsilon$. Since $A$ satisfies a squarefree polynomial, its spectral idempotents split $E$ into free lines with $A=\chi_j$ for $j\in S_A$. Idempotents at every other allowed root vanish, since an idempotent over $R$ that reduces to zero is zero.

Eliminate $D$ in the two remaining Askey–Wilson relations as in [Crampé–Vinet–Zaimi, equations (2.23)–(2.24)](https://arxiv.org/abs/2008.04905v1). With $t_q=q-q^{-1}$, the two resulting equations are
$$
\begin{aligned}
 (q^2+q^{-2})ABA-BA^2-A^2B
   &=t_q^2(T^2 B+c_0 A-Tb_0),\\
 (q^2+q^{-2})BAB-B^2A-AB^2
   &=t_q^2(T^2 A+c_0 B-Ta_0).
\end{aligned}
\tag{3}
$$
The first makes $B$ tridiagonal in the $A$-eigenbasis. For $i\ne j$ its coefficient on $B_{ij}$, after moving the $T^2B$ term to the left, factors as
$$
 -\bigl(\chi_j-(q^{2i+3}+q^{-2i-3})\bigr)
  \bigl(\chi_j-(q^{2i-1}+q^{-(2i-1)})\bigr).
$$
It is nonzero for $|i-j|>1$. Indeed, equality of two traces forces equality or inversion of the corresponding powers of $q$, and $q$ is not a root of unity. At $j>0$ the same equation gives
$$
 (\chi_j^2-T^2) B_{jj}=c_0\chi_j-Tb_0.
 \tag{4}
$$
Thus all diagonal entries except possibly the one at spin zero are scalars. On $S$, each entry across an adjacent pair is nonzero in both directions. Otherwise the span of one of the two consecutive intervals cut by that edge is invariant under both $A$ and $B$, contrary to simplicity. On $E$, the entries in one direction along these edges are therefore units of $R$. Scale the $A$-eigenbasis recursively along the chain so that these entries equal their reductions.

Write $P_{j,j-1}=B_{j,j-1}B_{j-1,j}$ and $P_{j,j+1}=B_{j,j+1}B_{j+1,j}$, omitting absent neighbors. The $j$-diagonal component of the second equation of (3) is a scalar expression in $B_{jj}$ plus the two products with coefficients
$$
 (q^2+q^{-2})\chi_{j-1}-2\chi_j
    =-\Delta(q^{2j-1}-q^{-(2j-1)}),\qquad
 (q^2+q^{-2})\chi_{j+1}-2\chi_j
    =\Delta(q^{2j+3}-q^{-(2j+3)}).
$$
The coefficient of the lower product is nonzero whenever a lower neighbor is present. Start at the highest spin and work down to the last edge. Equation (4) makes each diagonal term at a source of a downward step scalar. Each product equals the same product viewed from the other endpoint, because its factors lie in the commutative ring $R$. This forces every product to equal its reduction. The already normalized entries are units, so the entries in the other direction are scalars too.

Finally, $B$ satisfies its squarefree spectral polynomial on $E$. Its Lagrange projectors over $R$ have images free over the local ring $R$, of ranks equal to those of the reductions. Hence its trace is the sum of its spectral roots counted with those ranks, and is scalar. If the spin-zero diagonal entry exists, it is the only one not yet known to be scalar, so the trace makes it scalar. Thus every entry of $A,B$, and consequently of $D$, equals its reduction. The representation on $E$ splits as $S\oplus S$.

A finite-dimensional algebra with one simple module and $\operatorname{Ext}^1(S,S)=0$ is semisimple. Induct on composition length, using additivity of $\operatorname{Ext}^1$ for finite direct sums, to see that its regular module is semisimple. Hence every block is the matrix algebra given by its Casimir map. Isomorphism descends from the algebraic closure to $\mathbb C(q)$. For a fixed spin triple the allowed spectral indices and simple-module dimensions are bounded. The proof over complex non-roots of unity only uses excluding zeros of finitely many nonzero Laurent polynomials when identifying the difference roots and comparing central characters. At all remaining non-roots the same argument applies. This proves Theorem 1.

A uniform basis for either block is $e_i B^{|i-j|}e_j$ for $i,j\in S_A$, where $e_i$ denotes the Lagrange projector for $A=\chi_i$. Tridiagonality means that the indicated matrix entry is the product along the unique shortest path, so it is nonzero. These are $d_k^2$ nonzero scalar multiples of matrix units. The path construction is related to the identical-spin braid presentation, which uses $e_i g_2^{|i-j|}e_j$ multiplied by powers of a central parameter. [Crampé–Poulain d’Andecy–Vinet–Zaimi, equations (4.13) and (4.36)](https://arxiv.org/abs/2206.11150v1)

## Characters at exceptional positive quantum parameters

Set $s=m+\tfrac12$, $k=s$, and $x=m+1$. The allowed intermediate spins in all three channels are $0,1,\ldots,2s$. The assignments
$$
 K=\alpha_1=\alpha_2=\alpha_3=\chi_s,\qquad
 A=B=D=D'=\chi_x
$$
satisfy all four spectral relations of Definition 4.2. They satisfy (2.16)–(2.19) exactly when
$$
 F(q):=\chi_x^2+T\chi_x-2\chi_s^2=0.
 \tag{5}
$$
Indeed the $q$-commutator of two scalar copies of $\chi_x$, divided by $\Delta$, is $\chi_x^2/T$, and each prescribed structure constant is $2\chi_s^2$.

With $q=e^h$, one has $\chi_r=2+(2r+1)^2 h^2+O(h^4)$. The coefficient of $h^2$ in $F(e^h)$ is
$$
 8\bigl(3x(x+1)-4s(s+1)\bigr)=8(-m^2+m+3)<0.
$$
As $q$ tends to positive infinity, the largest exponent of $F$ is $4x+2$, with coefficient $1$ because $x>s$. Continuity supplies a real root $q>1$, so these are non-roots of unity. By the Clebsch–Gordan rule, $d_s=2s+1>1$. If the direct sum in Conjecture 4.2 were isomorphic to the centralizer, the surjection of its $s$-block onto $\operatorname{Mat}_{d_s}$ and equality of the total dimensions would force an isomorphism in that block. The character contradicts this. This proves Theorem 2.

For this scalar assignment the Casimir relation (4.17) would impose an additional condition. In fact, with $X=\chi_x$ and under (5), four times the difference between the assigned value of $\Omega$ and its prescribed value in (4.17) is $-(X-T)^2(X^2-4)$. This follows by substituting the scalars into (2.20) and using $2\chi_s^2=X^2+TX$. It is nonzero for the roots $q>1$ above. Definition 4.2 includes (4.28)–(4.30) and leaves (4.17) out. This difference is essential to the counterexamples.

## Characters of the classical Racah quotient

Let $s,x$ be positive integers satisfying $3x(x+1)=4s(s+1)$. Put $u=s(s+1)$ and $v=x(x+1)$. In the notation of the classical source assign
$$
 \alpha_1=\alpha_2=\alpha_3=C=u,\qquad A=B=v.
$$
Each defining commutator is zero and each right side of (19)–(20) is $-6v^2+8uv=0$. The third intermediate element in (24) is $4u-2v=v$. Since $v=\tfrac43u<(2s)(2s+1)$, we have $x\in J(s,s)$, and $s\in J(x,s)$. The pair and total spectral conditions (23)–(24) hold. Each difference in (25)–(26) is $u-v$, a root witnessed by the admissible edge $(x,s)$ in (5) of that paper. Hence the assignment is a character of the exact quotient in Conjecture 2.1. [Crampé–Poulain d’Andecy–Vinet, equations (5), (19)–(20), and (22)–(26)](https://arxiv.org/abs/1905.06346v1)

The character is supported at $C=u$. The centralizer block there is $\operatorname{Mat}_{2s+1}(\mathbb C)$, since all $2s+1$ pair spins can couple to total spin $s$. A full matrix algebra of size greater than one has no unital character. Thus the stipulated Casimir map cannot be an isomorphism.

The scalar equation is equivalent to $X^2-3Y^2=1$ for $X=4s+2$, $Y=2x+1$. Starting at $X+Y\sqrt3=2+\sqrt3$, multiplication by $7+4\sqrt3$ preserves the congruences $X\equiv2\pmod4$ and $Y\equiv1\pmod2$. The positive coordinates increase strictly, and the next values are $X=26,Y=15$, giving $s=6,x=7$. This proves Theorem 3 for the full infinite family. It also shows why the generic theorem does not settle the classical conjecture by specializing $q$ to $1$.

## The block presentation with its Casimir fixed

Work at any complex $q\ne0$ that is not a root of unity. Fix $k$ and impose (4.17) in the block of Definition 4.2. The block maps onto $\operatorname{Mat}_{d_k}$. For $d_k=1$ the spectral relations already make $A,B,D$ scalars, so assume $d_k>1$.

Let $e_i$ be the spectral idempotents of $A$ in the abstract algebra. Write $B_{ij}=e_iBe_j$. Equations (3) give tridiagonality and (4) makes $B_{ii}$ scalar on $e_i$ for $i>0$. At such a vertex put $u=q^{2i+1}$ and let $E_-,E_+$ be the lower and upper coefficients displayed after (4). The second equation of (3) gives a linear equation for the backtracking products with coefficients $E_-,E_+$. The $i$-corner of the formula (2.20) for $\Omega$ gives another equation for the same products, with coefficients
$$
 W_-=q^2u^{-2}-q^{-2}=u^{-1}E_-/\Delta,\qquad
 W_+=q^2u^2-q^{-2}=uE_+/\Delta.
 \tag{6}
$$
To see this, use $D_{ij}=-(q\chi_i-q^{-1}\chi_j)B_{ij}/\Delta$ off the diagonal. For $j=i+1$ the two multipliers for $D_{ij}$ and $D_{ji}$ are $-q^{-1}u^{-1}$ and $-qu$. Their product is $1$, and the terms $-q^{-2}B^2-q^2D^2-qABD$ in (2.20) contribute $-q^{-2}-q^2+q^2\chi_i u=W_+$. For $j=i-1$, replace $u$ by $u^{-1}$. The diagonal terms are scalars by (4). Equation (4.17) fixes the value of $\Omega$. The two equations have independent coefficients when both neighbors exist, since $u-u^{-1}$, $E_\pm$ and $\Delta$ are nonzero. At a boundary with one neighbor, its coefficient in (3) is nonzero. Consequently, every backtracking product based at a positive vertex is the same scalar multiple of its idempotent as in the actual $\operatorname{Mat}_{d_k}$ module. These scalar multiples are nonzero by the tridiagonality and simplicity of that module.

If vertex zero occurs, then $j_1=j_2$ and $k=j_3$. Put $v=\chi_{j_1}\chi_{j_3}/T$, the zero-vertex diagonal entry in the actual module. Let $N=B_{00}-ve_0$, $U=B_{01}B_{10}$, and let $\rho$ be the scalar for $U$ in that module. We have $b_0=c_0=2Tv$ and $D_{00}=ve_0-N$. Subtracting the actual scalar equations from the zero corners of (3) and (2.20), respectively, gives
$$
 \begin{aligned}
 E_+(U-\rho e_0)&=-t_q^2T N^2,\\
 W_+(U-\rho e_0)&=-(1-q^{-2})N^2 .
 \end{aligned}
$$
For the second identity, the coefficient linear in $N$ cancels since $(q^{-1}-q)2Tv+2(q^2-q^{-2})v=0$, and its quadratic coefficient is $1-q^{-2}$. In (6) at $i=0$, $u=q$. Elimination therefore gives $(2-q^2-q^{-2})N^2=0$. Thus $N^2=0$ and $U=\rho e_0$. The other backtracking product on this edge was already fixed at vertex one. [Crampé–Vinet–Zaimi, equation (2.20) and the zero-vertex calculation following (4.11)](https://arxiv.org/abs/2008.04905v1)

We now have both orientations of every backtracking product, with nonzero scalars. The scalars agree across each edge because they agree in the actual matrix representation. Rescale one arrow on each edge by the inverse of that edge scalar. The rescaled arrows are mutual inverses between their vertex corners. Their monotone products, together with the vertex idempotents, are full matrix units: multiply composable paths and cancel consecutive reverse steps. With no zero vertex these units span the algebra, since they generate $A,B$. If the zero vertex occurs, the algebra is generated by the units and $N$ in the zero corner. The matrix units identify the whole algebra with the matrix algebra over its zero corner. The latter is spanned by $e_0,N$: in a corner product, transport between vertices cancels, and $N^2=0$. This corner is a commutative local algebra with residue field $\mathbb C$. Over it, $B$ has every diagonal entry equal to its actual scalar entry except for the additional $N$ at vertex zero. Since $B$ satisfies a squarefree polynomial, its spectral projectors have free images over the corner and preserve their ranks on reduction. As in the extension proof, its trace is scalar, so $N=0$. This proves the assertion about the repaired presentation.

For the comparison between Conjectures 4.1 and 4.2, take $s=7/2$ and $x=4$ in (5). Write $l=6531/5000$ and $h=130621/100000$. The polynomial
$$
 q^{18}F(q)=q^{36}-2q^{34}+q^{28}+q^{26}-2q^{18}+q^{10}+q^8-2q^2+1
$$
is negative at $l$ and positive at $h$ by exact rational evaluation. For the 88 pairs with $j=0,1,\ldots,7$ and $k=\tfrac12,\tfrac32,\ldots,\tfrac{21}2$, form the intervals
$$
 I_{k,j}=[\chi_k(l)-\chi_j(h),\,\chi_k(h)-\chi_j(l)].
$$
The algorithm in the verification appendix gives a gap greater than $3/50$ between every two consecutive intervals ordered by lower endpoint. This check uses just the 22 powers $q^n$ and their inverses at each endpoint, for $1\le n\le22$. Since $\chi_j$ is increasing on $q>1$, every difference $\chi_k(q)-\chi_j(q)$ lies in its own interval for $l\le q\le h$. Consequently, in every total-spin block of Definition 4.1 at such a $q$, the joint difference and spectral polynomials force exactly the true intermediate spectra. The block is therefore the repaired presentation just proved. At a root of $F$ in $(l,h)$, the unrepaired block presentation fails by Theorem 2.

## Verification

The proofs are algebraic. Exact rational arithmetic checks the endpoint signs and the 88 interval gaps used to separate the two quantum presentations. The companion archive also checks Pell witnesses and records modular rank and spectral checks. See [replay instructions](REPLAY.md).

Written proofs with independent machine review. Human expert review and Lean kernel verification are pending.

OpenAI Codex (GPT-6, 9 December 2026) assisted with the mathematical search, derivations, computations, drafting and release preparation. Gemini 4 Neon independently reviewed the proofs and repeated symbolic, finite-field and exact-arithmetic checks. The author takes responsibility for the content as published.

## References

- Nicolas Crampé, Luc Vinet and Meri Zaimi. *Temperley–Lieb, Birman–Murakami–Wenzl and Askey–Wilson Algebras and Other Centralizers of $U_q(\mathfrak{sl}_2)$.* Annales Henri Poincaré 22 (2021), 3499–3528. [Journal DOI](https://doi.org/10.1007/s00023-021-01064-x) · [arXiv:2008.04905](https://arxiv.org/abs/2008.04905v1)
- Nicolas Crampé, Loïc Poulain d’Andecy, Luc Vinet and Meri Zaimi. *Askey–Wilson Braid Algebra and Centralizer of $U_q(\mathfrak{sl}_2)$.* Annales Henri Poincaré 24 (2023), 1897–1922. [Journal DOI](https://doi.org/10.1007/s00023-023-01275-4) · [arXiv:2206.11150](https://arxiv.org/abs/2206.11150v1)
- Nicolas Crampé, Loïc Poulain d’Andecy and Luc Vinet. *Temperley–Lieb, Brauer and Racah Algebras and Other Centralizers of $\mathfrak{su}(2)$.* Transactions of the American Mathematical Society 373 (2020), 4907–4932. [Journal DOI](https://doi.org/10.1090/tran/8055) · [arXiv:1905.06346](https://arxiv.org/abs/1905.06346v1)
- Hau-Wen Huang. *Finite-Dimensional Irreducible Modules of the Universal Askey–Wilson Algebra.* Communications in Mathematical Physics 340 (2015), 959–984. [arXiv:1210.1740](https://arxiv.org/abs/1210.1740v2)

## Credits and license

Text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Code [Apache-2.0](LICENSE-APACHE-2.0.txt).
