# Gog and Magog pentagon counts agree for every parameter triple in Gangl's Conjecture 6.6

We prove that Gog and Magog pentagons, two families of triangular arrays with cutoffs, have equal counts for every admissible order, width and cutoff in Gangl's unweighted formulation of Behrend's conjecture. Reflecting an alternating sign matrix turns the Gog corner into bounds on terminal entries, and the Magog cutoff shifts the sources of nonintersecting lattice paths. We express both counts as residues and reduce their equality to a polynomial identity. Zeilberger's reciprocal specialization expresses the correction from the second cutoff as a linear combination of rows of the Magog determinant, proving the identity at every width. The written proof has independent AI review and exact finite checks, with human expert review and Lean 4 verification pending.

## 1. Introduction

Zeilberger proved that ordinary Gog and Magog trapezoids of the same order and width are equinumerous. Fischer recorded Roger E. Behrend's conjecture on joint statistics of alternating sign matrices and triangles. Gangl identified the triangle restriction with Magog pentagons, counted them by a Pfaffian and stated the unweighted comparison with Gog pentagons as Conjecture 6.6. Version 1 of this paper, published on 9 December 2026, proved the cases with left cutoff two and right cutoff two or three by boundary deletions and moment identities. [Zeilberger, Lemma 1][zei] · [Fischer, §8][fis] · [Gangl, Theorems 2.8 and 2.10 and Conjecture 6.6][gangl] · [Correia, Theorem 1][earlier]

**Theorem 1.** Let $n\in\mathbb N$ and let $l,r$ be integers with
$$
 1\le l\le n-2<r\le2n-3,\qquad l+r<2n-2,\qquad r-l>n-3.
$$
The numbers of $(n,r+2-n,r-l)$-Magog pentagons and $(n,r+2-n,l+1)$-Gog pentagons are equal, with pentagons as in Gangl's Definitions 2.6 and 6.5. This proves Conjecture 6.6 in full. [Gangl, Conjecture 6.6][gangl]

Set $k=r+2-n$. The inequality $r-l>n-3$ becomes $l\le k$, and $l+r<2n-2$ becomes $n\ge k+l+1$. Together with $l\ge1$, these imply the remaining original bounds. In these coordinates the pentagons have common width $k$. We use left-aligned columns. A Gog trapezoid has positions $(i,j)$ with $1\le i\le n$ and $1\le j\le\min(k,n+1-i)$. Its entries are positive and strictly increasing along rows, obey $g_{i,j}\le g_{i+1,j}\le g_{i,j+1}$ wherever the corresponding pairs exist, and satisfy $g_{i,k}\le i+k-1$ wherever column $k$ exists. The Gog pentagon fixes $g_{i,j}=j$ for $i+j\le l+2$. A Magog trapezoid has positions $(i,c)$ with $1\le i\le k$ and $1\le c\le n+1-i$. It has positive weakly increasing rows, weakly decreasing columns and top bound $m_{1,c}\le c$. The Magog pentagon keeps columns $c\ge\max(1,n-(r-l)+i)$ in row $i$. [Gangl, Definitions 2.5–2.6, 6.1 and 6.5][gangl]

Reflection across the anti-diagonal of an alternating sign matrix gives a terminal-entry bound for the Gog arrays. On the Magog side we delete the fixed steps of a lattice path and use a reflection-principle determinant for the new sources. Section 3 extends Zeilberger's signed residue averaging to the factors introduced by these two cutoffs. The resulting comparison uses the following polynomial identity, with the polynomials defined in Section 2.

**Theorem 2.** For integers $k\ge1$ and $0\le l\le k$, the polynomial identity $\Delta H_f=D_f H_0$ holds for the cutoff vector in (1).

Section 4 proves the identity by expanding the signed sum at its last variable. Zeilberger's reciprocal specialization writes every summand as a determinant cofactor times an evaluation of a common polynomial. Its constant term gives the required determinant and its higher terms give linear combinations of earlier rows. Appendix A gives the boundary identities of the earlier paper, including the closed count for equal cuts. [Zeilberger, Sublemmas 1.3–1.5][zei] · [Correia, Theorem 1 and Proposition 2][earlier]

## 2. Constant terms for the two pentagons

Write $\bar x=1-x$, $z_i=x_i\bar x_i$, and let $\mathcal A$ be the sum over variable permutations and independent replacements $x_i\mapsto\bar x_i$, with the ordinary permutation sign times $(-1)$ per replacement. Let
$$
 f_i=\begin{cases}0&i\le k-l,\\ i+l-k+1&i>k-l,\end{cases}\qquad
 U=\prod_{i=1}^k x_i^k\bar x_i^{k-i}\prod_{i<j}(1-x_i\bar x_j)(1-\bar x_i\bar x_j),
 \quad H_f=\mathcal A\left(U\prod_i x_i^{f_i}\right).
 \tag{1}
$$
The subscript $0$ denotes the zero vector. Put
$$
 \Delta=\prod_i(1-2x_i)\prod_{i<j}(z_i-z_j),\qquad
 D_f=\det_{i,j}\big[x_j^{k-i}\bar x_j^{k+i+f_i-1}-\bar x_j^{k-i}x_j^{k+i+f_i-1}\big].
 \tag{2}
$$
The determinant $D_0$ equals $\Delta$. After taking $1-2x_j$ from column $j$, row $i$ is the polynomial $z^{k-i}(\bar x^{2i-1}-x^{2i-1})/(\bar x-x)$ in $z=x\bar x$. It has degree at most $k-1$ and lowest term $z^{k-i}$. Triangular row operations leave the monomial determinant with rows of degrees $k-1,\ldots,0$.

**Gog pentagons.** An alternating sign matrix is a square matrix with entries in $\{0,1,-1\}$, alternating nonzero entries and sum $1$ in every row and column. Form its full Gog triangle by listing, at row $i$, the columns with suffix sum 1 in matrix rows $i,\ldots,n$. Consecutive lists interlace because the difference of their counts through any given column is the corresponding row prefix sum, which is 0 or 1. The matrix entries are recovered by taking successive differences of the two lists' membership indicators. The zeros $a_{i,j}=0$ for $j-i>k$ force the list beyond position $k$ to have values $g_{i,j}=i+j-1$, since each column $c\ge i+k$ has suffix sum 1 in rows $i,\ldots,n$. Conversely those fixed entries give the matrix zeros. Any width-$k$ Gog trapezoid has this completion because the rightmost cap gives the row and diagonal inequalities at the join. The additional zeros $a_{i,j}=0$ for $i+j\le l+1$ are equivalent to $g_{i,j}=j$ for $i+j\le l+2$. In one direction the suffix indicators on all those initial columns are 1 by the prefix zeros. When $l=k$ the first row's position $k+1$ is also fixed by completion. In the other direction the fixed initial positions give identical indicators in the two suffixes defining each such matrix entry. [Gangl, §6][gangl]

Anti-diagonal reflection sends $(i,j)$ to $(n+1-j,n+1-i)$. It preserves the first set of zeros and sends the second to $i+j\ge 2n+1-l$. This lower-right condition holds exactly when $g_{n+1-j,j}\le n-l+j-1$ for $1\le j\le l$. A suffix of length $j$ has exactly $j$ ones and the bound is on its largest position. The forbidden columns have zero entries throughout that suffix when the matrix zeros hold. Conversely, both suffixes used to obtain a forbidden cell's entry have indicator zero there. These positions lie within the width since $l\le k$.

In Zeilberger's Act II, $M_k(n;a_1,\dots,a_k)$ counts trapezoids with terminal entries $a_i=g_{n-k+i,k-i+1}$. His cumulative count $\widetilde M_k(n+1;\alpha_1,\ldots,\alpha_k)$ sums these over $a_i\le\alpha_i$. Take $\alpha_i=n+1-f_i$. This weakly decreasing vector has each $\alpha_i\ge k-i+1$ and $\alpha_1\le n+1$, so Subsublemma 1.2.1 applies. The unrestricted entries are already at most $n$, so the bound $n+1$ imposes no extra restriction. With his $\Phi_k=(-1)^kH_0$, the Gog count is
$$
 \operatorname{CT}\frac{\Phi_k\prod_i x_i^{f_i}}
 {\prod_i x_i^{n}\bar x_i^{n+i+1}\prod_{i<j}(1-x_ix_j)(1-\bar x_ix_j)}.
 \tag{3}
$$
Here $\operatorname{CT}$ takes the coefficient with all exponents zero, and all factors with constant term 1 have their Taylor expansions. [Zeilberger, Sublemma 1.2 and Subsublemma 1.2.1][zei]

**Magog pentagons.** In left-aligned physical columns, fill the omitted left prefixes of the width-$k$ Magog trapezoid with ones. At row $i$ the cutoff omits columns through $i+l-k+1$, when that number is positive. Positivity and column monotonicity force the first column to be all ones. It therefore suffices to impose the first $f_i$ ones in row $i$, with $f_i$ given by (1). The filled trapezoid represents the pentagon bijectively.

Encode entry $m_{i,c}$ by the east step beginning at $(c+i-1,m_{i,c}-i+1)$. Join consecutive east steps by north steps, and start the path at height $2-i$ before the first north segment. Delete the final east step so that the last entry is recorded by the endpoint height. Delete the $f_i$ initial east steps for the frozen ones. The path starts at $(i+f_i,2-i)$ and ends at $(n,a_i-i+1)$, where $a_i$ is the last entry. The wall $v\le u$ in coordinates $(u,v)$ gives the bound $m_{1,c}\le c$ on the first row. The remaining rows obey that bound through the column inequalities. At abscissa $c+i$ the upper path begins its north segment at height $m_{i,c}-i+1$, and the lower path ends its north segment at height $m_{i+1,c}-i$. This gives vertex-disjointness exactly when $m_{i+1,c}\le m_{i,c}$ at each shared column. Removing and restoring the frozen prefixes preserves disjointness: successive sources move right and down, and each restored prefix stays at the starting height of its row. The same source order ensures that disjoint paths reach endpoints in descending height order. A path from an earlier source is above each later source at its abscissa, and can never fall below a disjoint path from that source.

At endpoint height $v\le n$, the count for a single path from source $i$ is the coefficient of $x^v$ in
$$
 \frac{x^{2-i}}{\bar x^{n-i-f_i+1}}-\frac{x^{i+f_i+1}}{\bar x^{n+i}}.
$$
The first term counts unrestricted paths by the binomial theorem. Reflecting the portion before the first hit of $v=u+1$ replaces the source $(i+f_i,2-i)$ by $(1-i,i+f_i+1)$, giving the second term. The assumption $n\ge k+l+1$ gives $i+f_i\le n$.

The Lindström–Gessel–Viennot lemma gives the determinant of the path counts as the signed sum of disjoint path families over endpoint permutations. The source order just proved leaves only the identity permutation. The determinant therefore counts families with the prescribed descending sequence of endpoint heights. [Lindström, Lemma 1][lindstrom] · [Gessel and Viennot, Section 1][gv]

Factor $x_j^{2-k}\bar x_j^{-n-k}$ per column and sum over endpoints $n\ge v_1>\cdots>v_k$. Terms with a height below $2-k$ vanish. The endpoint generating function is $\prod_i x_i^{-n+i-1}/\prod_i(1-x_i\cdots x_k)$, by writing $v_i=n-i+1-b_i$ with $0\le b_1\le\cdots\le b_k$. Expanding $\prod_i(1-x_i\cdots x_k)^{-1}$ gives the monomials with exponents $b_i$. The signed sum of each such monomial times $\prod_i x_i^{i-1}$ is the Vandermonde times the Schur polynomial for the partition $(b_k,\ldots,b_1)$. Summing over the partitions gives the ordinary antisymmetrization $\prod_{i<j}(x_j-x_i)/[\prod_i(1-x_i)\prod_{i<j}(1-x_ix_j)]$ by the Schur alternant formula and the classical Littlewood identity. Since $D_f$ is alternating, the constant term is unchanged by replacing its other factor with the signed permutation average of that factor. Equivalently, we can replace the endpoint denominator by $\prod_i(1-x_i)\prod_{i<j}(1-x_ix_j)$ before taking the constant term. This gives the Magog count
$$
 \operatorname{CT}\frac{D_f}{\prod_i x_i^{n+k-i-1}\bar x_i^{n+k+1}\prod_{i<j}(1-x_ix_j)}.
 \tag{4}
$$
[Gangl, Definition 2.6 and §4 for the path method][gangl] · [Fischer and Höngesberg, equation (1) for the Littlewood identity][littlewood]

## 3. Averaging the residues

Convert (3) and (4) to iterated residues by dividing the integrands by $\prod_i x_i$. In the unmodified trapezoid formulas, Zeilberger proved that signed permutations preserve these residues. The following extension allows a polynomial multiplier of individual degree at most $D$ on either integrand when $n\ge k+D$. We use $D=l+1$, with multipliers $\prod_i x_i^{f_i}$ in (3) and $D_f/\Delta$ in (4).

**Residue lemma.** Let $F(u,v)=P(u,v)/[u^a\bar u^b v^c\bar v^d(1-uv)]$, with positive integers $a,b,c,d$ and $P$ polynomial. Suppose
$$
 \deg_u P\le a+b-c-1,\qquad \deg_v P\le c+d-a-1.
 \tag{5}
$$
An iterated residue at the origin is unchanged by replacing $u$ by $\bar u$, for either order of the residues and either choice of $v$ or $\bar v$ in the formula. The analogous one-variable statement for $P(u)/(u^a\bar u^b)$ holds if $\deg P\le a+b-2$.

For fixed generic $v$, the residue at the pole $u=1/v$ is
$$
 J(v)=-\frac{v^{a+b-c-1}P(1/v,v)}{(v-1)^b\bar v^d}.
$$
By (5), $J$ is regular at 0 and is $O(v^{-2})$ at infinity. Its only possible residue at a finite point is thus zero by the univariate residue theorem. The sum of the residues of $F$ at $u=0,1$ is $-J(v)$, since (5) also gives decay at infinity in $u$. This proves the claimed replacement after taking the residue in $v$ at either 0 or 1. The minus sign in the change of variable compensates for adding the two residues. For the other order, use small nested circles about the chosen centers. If one center is 0, the pair pole is absent locally and the integrations commute. If both centers are 1, reversing the nesting changes the integral by the residue of $J(v)$ at 1, which is zero. Indeed when the $u$ circle is larger than the $v$ circle it encloses $1/v$ for $v$ on the latter, and when it is sufficiently smaller it excludes that pole. The one-variable assertion follows directly from decay at infinity. The contours give the iterated Taylor residues for rational functions by taking each inner radius sufficiently small relative to the outer radii.

Apply the lemma using Zeilberger's partial-fraction decompositions in the variable to be flipped, indexed by $R$. In the polynomial parts, his Subsubsublemmas 1.3.1.2 and 1.4.1.2 give respective individual degrees $k$ and $2k-1$ in $x_R$ before the extra multiplier. The added degree $D$ leaves the numerator degree at most $a+b-2$ in each case. Each remaining term has the form in (5), times coefficients rational in the variables other than the two indicated. After expanding the polynomial numerator, residues in other variables can be taken in any position in the order, as each summand factors into those coefficients and a rational function of the indicated pair. The table lists exponents in (5). The named terms are those of Zeilberger's partial fractions after cancellation of the factors involving the second variable $i$. Other variables may already have been reflected. [Zeilberger, Acts III–IV, Subsubsublemmas 1.3.1.1–2 and 1.4.1.1–2][zei]

| Term | Choice of $(u,v)$ | $a$ | $b$ | $c$ | $d$ | Degree in $v$ before the multiplier |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Magog $\widetilde B_i$ | $(x_R,y_i)$ | $n+k-R$ | $n+k+1$ | $n+2k-i+1$ | $n+k+1$ | $\le 2k+2$ |
| Gog $\widetilde A_i,\ i<R$ | $(x_R,y_i)$ | $n+1$ | $n+R+1$ | $n+k+1$ | $n+i+1$ | $\le 2k+1$ |
| Gog $\widetilde A_i,\ i>R$ | $(x_R,y_i)$ | $n+1$ | $n+R+1$ | $n+k+2$ | $n+i+1$ | $\le 2k+1$ |
| Gog $\widetilde B_i,\ i<R$ | $(x_R,\bar y_i)$ | $n+1$ | $n+R+1$ | $n+i+k+1$ | $n+1$ | $\le 2k+1$ |
| Gog $\widetilde B_i,\ i>R$ | $(\bar x_R,y_i)$ | $n+R+1$ | $n+1$ | $n+k+2$ | $n+i+1$ | $\le 2k+1$ |

Here $y_i$ denotes $x_i$ or $\bar x_i$ according to its current reflection. The Magog degree in the table comes from the four factors of total degree six and the two linear factors for each of the $k-2$ remaining variables in the displayed $B_i$ of Subsubsublemma 1.3.1.1 after cancellation. The Gog degree is the bound in Subsubsublemma 1.4.1.2. The numerators of these terms have degree zero in $u$ before the multiplier. In each row $a+b-c-1\ge n-k$, while $c+d-a-1\ge n+k+2$ for Magog and $\ge n+k+1$ for Gog. Thus (5) holds after multiplication by a polynomial of individual degree at most $D$. The unreflected residues commute because all pair denominators are units at the origin. Taking one reflection at a time proves the weighted averaging for every signed permutation and residue order.

For either $H_f$ or $D_f$, signed antisymmetry gives divisibility by $\Delta$. Each factor follows by vanishing at $x_i=1/2$, $x_i=x_j$, or $x_i=1-x_j$, and these linear factors are pairwise nonassociate. The quotient is invariant under the independent reflections and under permutations. In a single variable the invariant polynomials under $x\mapsto 1-x$ are polynomials in $(x-1/2)^2=1/4-z$. Thus the quotient is symmetric in the $z_i$. In particular $D_f$ has individual degree at most $2k-1+\max_i f_i$ in the $x_i$, so $D_f/\Delta$ satisfies the required individual degree bound $D=l+1$.

Use the common signed-permutation-invariant kernel
$$
 T=\left[\prod_i z_i^{n+k+1}\prod_{i<j}
 (1-x_ix_j)(1-\bar x_ix_j)(1-x_i\bar x_j)(1-\bar x_i\bar x_j)\right]^{-1}.
$$
The Gog integrand in residue form is $T\Phi_k U\prod_i x_i^{f_i}$. Its signed-permutation average is $T\Phi_k H_f/(2^k k!)$. The Magog integrand in residue form is $TD_f V$, where $V=\prod_i x_i^{i+1}\prod_{i<j}(1-\bar x_ix_j)(1-x_i\bar x_j)(1-\bar x_i\bar x_j)$. Its average is $TD_f\mathcal A(V)/(2^k k!)$. Zeilberger's Sublemma 1.5 gives
$$
 \Delta\,\mathcal A(V)=(-1)^k H_0^2.
 \tag{6}
$$
Equation (6) shows that the two averaged residues agree if $\Delta H_f=D_f H_0$.

## 4. The determinant identity

Write $F_{k,l}=(-1)^kH_f$. At zero cutoff put
$\Omega_k=F_{k,0}/\Delta$. For clarity write $\Omega_k[Z]$ when its variables are the list $Z=(z_1,\ldots,z_k)$. Zeilberger's Subsublemma 1.5.2 gives the identities
$$
\begin{aligned}
\Omega_{k+1}[Z,0]&=\Omega_k[Z],\\
\Omega_{k+1}[Z,z(1/x_j)]&=\Omega_{k-1}[Z_{\hat j}]
       \prod_{i\ne j}\left(1+z_i\bar x_j^2/x_j\right),\\
\Omega_{k+1}[Z,z(1/\bar x_j)]&=\Omega_{k-1}[Z_{\hat j}]
       \prod_{i\ne j}\left(1+z_i x_j^2/\bar x_j\right),
\end{aligned}
\tag{7}
$$
where $z(x)=x(1-x)$ and $Z_{\hat j}$ omits $z_j$. For instance,
$(1-\bar x_j x_i)(1-\bar x_j\bar x_i)=x_j+z_i\bar x_j^2$, which gives the second line from Zeilberger's first reciprocal specialization. The degree of $\Omega_{k+1}[Z,t]$ in $t$ is at most $\lfloor k/2\rfloor$. Indeed, (6) writes its square as the signed alternant of $V$ divided by $\Delta$ at width $k+1$, up to sign. At width $h$ the numerator has individual $x$-degree at most $(h+1)+3(h-1)=4h-2$, and the divisor has individual degree $2h-1$. The quotient is a polynomial in $z$ of individual degree at most $h-1$. Taking $h=k+1$ gives the bound on $\Omega_{k+1}$. [Zeilberger, Sublemma 1.5 and Subsublemma 1.5.2][zei]

**Proof of Theorem 2.** At zero cutoff $D_0=\Delta$, so $F_{k,0}=\Omega_kD_0$. We prove $F_{k,l}=\Omega_kD_f$ by induction on $k$, taking empty determinants and $\Omega_0$ equal to $1$. For $l>0$ put $s=k-l$ and $m=2k+l$. The first $k-1$ components of $f$ form the cutoff vector at width $k-1$ and cutoff $l-1$. Denote this prefix by $f^-$.

In the signed sum defining $F_{k,l}$, group the terms according to the variable $x_j$ in the last position. For each of the other variables, the width increment contributes $z_i$ to its one-variable factor. The pair factors with the last variable multiply to $\prod_{i\ne j}(x_j+z_i\bar x_j^2)$ when the last variable is $x_j$. Factoring $x_j$ from each pair term leaves exponent $k+f_k+k-1=m$ in the one-variable factor. The reflection gives the other product. Combining the two signs and applying the induction hypothesis yields
$$
 F_{k,l}=\sum_{j=1}^k C_j\,\Omega_{k-1}[Z_{\hat j}]
 \left[
   \bar x_j^{m}\prod_{i\ne j}(1+z_i x_j^2/\bar x_j)
   -x_j^{m}\prod_{i\ne j}(1+z_i\bar x_j^2/x_j)
 \right],
\tag{8}
$$
where $C_j=(-1)^{k+j}D_{f^-}(X_{\hat j})\prod_{i\ne j}z_i$. Here $D_{f^-}$ uses width $k-1$ and $X_{\hat j}$ omits $x_j$. The sign $(-1)^{k+j}$ places $x_j$ last in the permutation. The extra minus sign from $(-1)^k$ relative to $(-1)^{k-1}$ accounts for the order of the two terms in brackets. Each $C_j$ is the cofactor of the last row of $D_f$ at column $j$: the first $k-1$ rows have a factor $z_h$ in each retained column $h$ relative to the width-$k-1$ determinant.

By (7), the products multiplied by $\Omega_{k-1}$ in (8) are values of the same polynomial $\Omega_{k+1}[Z,t]$ at $z(1/\bar x_j)$ and $z(1/x_j)$, respectively. Write this polynomial as $\Omega_k[Z]+\sum_{d=1}^{\lfloor k/2\rfloor}c_d(Z)t^d$. The term independent of $t$ gives $\Omega_k[Z]D_f$ by cofactor expansion. For $d\ge1$ the corresponding last-row correction is $c_d(Z)(-1)^d$ times the vector with entries
$$
 z_j^d(\bar x_j^{m-3d}-x_j^{m-3d}).
\tag{9}
$$
Indeed, $z(1/\bar x_j)=-x_j/\bar x_j^2$ and $z(1/x_j)=-\bar x_j/x_j^2$. The coefficients $c_d(Z)$ are common across the columns.

If $d<l$, set $i=k-d$. Then $i>s$ and $2i+f_i-1=3i-s=m-3d$, so (9) is row $i$ of $D_f$. For $d\ge l$, we show that (9) is a combination of rows $1,\ldots,s$. For a positive integer $r$ define
$$
 Q_r(z(x))=\frac{(1-x)^r-x^r}{1-2x}.
$$
The recurrence $Q_{r+2}=Q_{r+1}-zQ_r$ with $Q_1=Q_2=1$ gives degree at most $\lfloor(r-1)/2\rfloor$ and constant term $1$. The polynomials $z^{k-i}Q_{2i-1}(z)$ for $1\le i\le s$ form a basis for the span of $z^l,\ldots,z^{k-1}$, since they have distinct lowest powers $z^{k-i}$ with coefficient $1$ and degree at most $k-1$. For (9), $r=m-3d$ is positive since $d\le\lfloor k/2\rfloor$. Its polynomial after removing the column factor $1-2x_j$ is $z^dQ_r(z)$, of lowest degree at least $l$ and degree at most
$$
 d+\left\lfloor\frac{m-3d-1}{2}\right\rfloor
 = k+\left\lfloor\frac{l-d-1}{2}\right\rfloor
 \le k-1 .
$$
This proves the claimed row-span inclusion. Every correction thus gives a determinant with dependent rows. Equation (8) reduces to $F_{k,l}=\Omega_k[Z]D_f$, completing the induction. All identities were derived with indeterminate variables, so the resulting polynomial identity holds at every specialization. $\square$

The weighted residue comparison in Section 3 now gives Theorem 1 at each admissible order and width. Gangl's Theorem 2.8 also gives the equality with the alternating sign pentagon count in the same parameter range. The result concerns the unweighted cardinalities. The stronger joint-statistic conjecture in Fischer's Section 8 remains outside its scope. [Gangl, Theorem 2.8 and Conjecture 6.6][gangl] · [Fischer, §8][fis]

## Appendix A. Boundary counts for a left cutoff of two

The following theorem and proposition also give a deletion proof for two families and a closed formula for equal cutoffs. The arguments are reproduced from the earlier version with the notation of this paper. [Correia, Theorem 1 and Proposition 2][earlier]

**Theorem 3.** Let $n\ge5$ and $k\ge2$ with $k=n-3$ or $k=n-4$. The $(n,k,3)$-Gog pentagons and $(n,k,n+k-4)$-Magog pentagons have equal cardinalities. When $k=n-3$, their common cardinality is
$$
 A_n-2nA_{n-1}+(2n-1)A_{n-2},\qquad
 A_j=\prod_{i=0}^{j-1}\frac{(3i+1)!}{(j+i)!},
$$
where $A_j$ counts alternating sign matrices of order $j$.

### A.1. Arrays and boundary positions

An alternating sign matrix (ASM) of order $m$ has entries in $\{0,1,-1\}$, with alternating nonzero entries and sum $1$ in each row and column. An alternating sign triangle (AST) of order $m$ has row $i$ in physical columns $i,\ldots,2m-i$, with entries in $\{0,1,-1\}$, alternating nonzero entries in rows and columns, row sums $1$, and first nonzero entry $1$ in each nonzero column. Each has a unique $1$ in the top row. An ASM also has a unique $1$ in the first column. Use one-based physical columns throughout.

Let $\mathcal A_{m,k}$ be the ASMs of order $m$ with $a_{i,j}=0$ whenever $j-i>k$. Let $\mathcal T_{m,k}$ be the ASTs of order $m$ with columns $j>m+k$ zero. For $B\in\mathcal A_{m,k}$, write $p(B)$ for its top-row position and $s(B)$ for the row of its first-column $1$. For $C\in\mathcal T_{m,k}$, write $q(C)$ for its top-row position. Write $A_m$ for the common unrestricted count, as evaluated by the ASM theorem and the AST enumeration theorem. [Zeilberger, Alternating Sign Matrix Theorem](https://doi.org/10.37236/1271) · [Ayyer, Behrend and Fischer, Theorem 1.2 and §5.5](https://arxiv.org/pdf/1611.03823v2)

An order-$n$ Gog trapezoid of width $k$ retains the first $k$ columns of a left-aligned triangular array whose row $i$ has length $n+1-i$. Its positive entries increase strictly along rows and weakly down columns and along diagonals from lower left to upper right. The rightmost retained column satisfies $a_{i,k}\le i+k-1$. A size-three Gog pentagon fixes every retained position with $i+j\le4$ to $a_{i,j}=j$. [Gangl, Definitions 6.1 and 6.5](https://arxiv.org/pdf/2309.15043v2)

Take $2\le k\le n-3$ and put $r=n+k-2$. The right cutoff on the supporting arrays is $n-1-k$. The $(n,k,3)$-Gog pentagons correspond to $\mathcal A_{n,k}$ with $a_{1,1}=a_{1,2}=a_{2,1}=0$. To see this, list the columns with suffix sum $1$ in rows $i,\ldots,n$, for each $i$, in increasing order. The lists interlace because the difference of the counts up to any column in two successive lists is a row prefix sum, hence $0$ or $1$. Conversely, these inequalities on the counts recover an ASM by taking successive differences of the column indicators. In row $i$, the matrix condition forces every column $c\ge i+k$ to have suffix sum $1$, so the entries beyond position $k$ are $i+j-1$ at position $j$. Conversely, these fixed entries in rows $i$ and $i+1$ give $a_{i,c}=0$ for $c>i+k$. They complete any width-$k$ Gog trapezoid uniquely: the cap on column $k$ ensures both the strict row inequality and the diagonal interlacing across the join. The three left zero entries fix the first two positions of row $2$ and the first position of row $3$ to their column indices. These entries and the automatic first row are exactly the size-three corner. [Gangl, Definitions 6.1 and 6.5 and the correspondence in §6](https://arxiv.org/pdf/2309.15043v2)

In a Magog triangle, the cell in row $i$ and column $c$ has index $1\le i\le n$, $i\le c\le n$. The entries are positive, weakly increasing to the right and weakly decreasing down columns, with top entries bounded by $a_{1,c}\le c$. An $(n,k,d)$-Magog pentagon keeps the top $k$ rows and the first $d$ northwest-to-southeast diagonals counted from top right. [Gangl, Definitions 2.5–2.6](https://arxiv.org/pdf/2309.15043v2)

The $(n,k,r-2)$-Magog pentagons are equinumerous with the members of $\mathcal T_{n,k}$ with their first two columns zero. Indeed, Gangl labels the noncentral AST columns starting at zero. The first two physical columns have labels $0,1$, and physical column $n+k$ has label $r$. The hypotheses of Theorem 2.8 hold since $2\le k\le n-3$. Summing that theorem over its statistic gives the stated equality of counts. The same comparison with no left cut identifies $\mathcal T_{n,k}$ with ordinary $(n,k)$-Magog trapezoids in cardinality. Zeilberger's Lemma 1 then gives $|\mathcal A_{n,k}|=|\mathcal T_{n,k}|$. It gives the same equality at order $n-1$ and width $k$. [Gangl, Definition 2.3, Theorem 2.8 and Corollaries 6.2–6.3](https://arxiv.org/pdf/2309.15043v2) · [Zeilberger, Lemma 1](https://doi.org/10.37236/1271)

### A.2. First moments after boundary deletion

**Proposition 4.** For $2\le k\le n-3$, the number of arrays in $\mathcal A_{n,k}$ with $a_{1,1}=0$ and at least one of $a_{1,2},a_{2,1}$ nonzero is
$$
 \sum_{B\in\mathcal A_{n-1,k}}
     \bigl(s(B)+p(B)-1-\mathbf 1_{\{p(B)=k+1\}}\bigr).
 \tag{A1}
$$
The number in $\mathcal T_{n,k}$ with the first column zero and the second nonzero is
$$
 \sum_{\substack{C\in\mathcal T_{n-1,k}\\q(C)>1}} q(C).
 \tag{A2}
$$
Thus equality in Conjecture 6.6 at $l=2$ and width $k$ is equivalent to equality of (A1) and (A2).

**Proof.** We use the transpose of Behrend's matrix deletion in §2.1, recording the surviving right cutoff and the inverse multiplicity. Consider first an ASM with a $1$ at $(1,2)$. [Behrend, §2.1](https://arxiv.org/pdf/1203.3187v3) Delete the first row and add columns $1$ and $2$ into one column. The first two entries of each remaining row can have the forms $(0,0),(1,0),(0,1),(1,-1)$. Their sums give one $1$ in the merged column, and shortening each row preserves its alternating nonzero entries. The result is an ASM. All entries in columns $j\ge2$ of the smaller matrix came from $(i+1,j+1)$, so the upper-right condition is preserved. The restored first two columns and the new top-row $1$ also respect this condition for $k\ge2$.

For each smaller ASM $B$, the inverse has $s(B)$ choices. If the $1$ in the merged column is split into $(1,0)$, all other pairs are $(0,0)$. Otherwise it splits into $(0,1)$ and exactly one earlier row splits into $(1,-1)$, to keep the second column alternating after the restored first-row $1$. Each earlier row works because the inserted pair precedes the remaining nonzero entries of a row that starts with $1$. Equivalently, the unique $1$ of the restored first column can be in row $t+1$ for any $1\le t\le s(B)$.

For matrices with $a_{2,1}=1$ and $a_{1,2}=0$, use the transposed operation: delete column $1$ and add rows $1$ and $2$. Without the upper-right restriction the inverse chooses the first-row $1$ in column $t+1$, for $1\le t\le p(B)$. The restored second row has its first $1$ in column $1$. When $t=p(B)$ it has no other nonzero entries. When $t<p(B)$ it also has $-1$ in column $t+1$ and $1$ in column $p(B)+1$. In the latter case these entries are allowed because $p(B)\le k+1$, and the top-row position is allowed since $t\le k$. In the former case the top-row bound excludes $t=p(B)=k+1$. The condition $a_{1,2}=0$ excludes $t=1$, which is always allowed by the right cutoff. Every other entry shifts both indices by one. This proves (A1).

In an AST with its first column zero, a nonzero second column has a single $1$ in the first or the second row: column $2$ has only these two cells, and the second-row cell is that row's leftmost. If the $1$ is in the first row, delete that row and discard the two outer physical columns. The resulting triangle has $q(C)>1$, since the second-row cell in the original column $2$ was zero. Inserting a first row with a $1$ at physical column $2$ gives the unique inverse for every such $C$.

If the $1$ is in the second row, merge the first two rows by adding them and omit the entry in physical column $2$. Retain physical columns $2,\ldots,2n-2$, with a zero in the first of them, and relabel by subtracting one. The old outermost columns were both zero. Before omitting the $1$ in column $2$, the sums of the first two rows have exactly two $1$'s: their entries are column prefix sums in $\{0,1\}$ and their total is $2$. The other $1$ is at column $q(C)+1$, where $q(C)>1$. Lower rows shift one row up and one column left. The result is an AST since the merged top row has one $1$, and column alternation follows from the same column prefix sums, with the old column $2$ now identically zero. The right bound becomes $(n-1)+k$. Conversely, choose the original top-row position $u$ anywhere in $3,\ldots,q(C)+1$. If $u=q(C)+1$, the second row has just its $1$ in column $2$. If $3\le u<q(C)+1$, it has entries $1,-1,1$ at $2,u,q(C)+1$. These are all possibilities by the second row's alternation, and each restores the column prefix sums and respects the right cutoff. This gives $q(C)-1$ preimages, for a total of $q(C)$ over the two types. This proves (A2).

Finally, an ASM with $a_{1,1}=1$ gives a member of $\mathcal A_{n-1,k}$ by deletion of row and column $1$. An AST with a nonzero first column gives a member of $\mathcal T_{n-1,k}$ by deletion of its first row and the two outer columns. Both maps invert by inserting a $1$ at the old top-left position. Since the unrestricted-left counts agree in both orders by Section A.1, the required equality is exactly (A1) equal to (A2). $\square$

### A.3. The balanced count

Put $N=n-1$ and $k=n-3=N-2$. In (A2), the summation is over ASTs of order $N$ with both outermost columns zero. Reflection sends $q$ to $2N-q$, so the sum is $N$ times the cardinality of this set. A $1$ in either outermost column uses the first row and leaves an unrestricted order-$(N-1)$ AST after deletion. The two events are disjoint. Thus (A2) is
$$
 N(A_N-2A_{N-1}). \tag{A3}
$$

In (A1), the smaller matrices are all ASMs of order $N$ with zero at $(1,N)$. Over all unrestricted ASMs of order $N$, row and column reflections show that the sum of $s+p-1$ is $NA_N$. Removing those with a $1$ at $(1,N)$ subtracts $\tfrac32 N A_{N-1}$: delete the first row and last column to get any ASM of order $N-1$, whose first-column $1$ has mean row $N/2$. In the removed matrices $s+p-1$ equals the smaller row index plus $N$.

The indicator in (A1) contributes the number of ASMs with $p=N-1$. This is $\tfrac N2 A_{N-1}$: reflect horizontally to make $p=2$, and use the unrestricted first-row deletion in Proposition 4. The smaller first-column row index has mean $N/2$. All matrices with $p=N-1$ already have zero at $(1,N)$. Hence (A1) is also (A3).

For the common count before the left cut, $|\mathcal A_{n,n-3}|$ counts the ASMs with the first two upper-right diagonals zero. Horizontal reflection turns these into the same zero conditions at the left. From the unrestricted order-$n$ matrices, the loss from the upper-left entry is $A_N$. The loss from the next diagonal with $a_{1,1}=0$ is $NA_N$: the two unrestricted ASM reconstructions in Proposition 4 give $s+p-1$ preimages per smaller matrix, and reflection gives its mean $N$. Therefore $|\mathcal A_{n,n-3}|=A_n-nA_N$.

Imposing the left cut loses $A_N-A_{N-1}$ from the upper-left entry, since $\mathcal A_{N,N-2}$ excludes just the upper-right corner $1$, and (A3) from the next diagonal. Subtracting gives
$$
 (A_n-nA_N)-(A_N-A_{N-1})-N(A_N-2A_{N-1})
 =A_n-2nA_{n-1}+(2n-1)A_{n-2}.
$$
This proves Theorem 3 when $k=n-3$.

### A.4. The right cutoff of size three

Take $n\ge6$, set $N=n-1$, $m=N-1$, and put $k=n-4=N-3$. In this section let $F=A_m$ and $J=A_{m-1}$. Write $A(j,i)$ for the number of unrestricted ASMs of order $j$ with their top $1$ in column $i$, and put $H=A(N,3)$. In unrestricted ASMs of order $m$, let $p,s,h$ be the positions of the top, left and right $1$'s respectively, with $s,h$ measured by row. Set
$$
 U=\sum p^2,\qquad V=\sum ps,\qquad W=\sum sh .
$$
Each of $\sum p,\sum s,\sum h$ equals $NF/2$ by reflection. Also $\sum ph=N^2F/2-V$, by left-right reflection. Let $S=N(A_N-2F)$, the common value of (A1) and (A2) for width $N-2$.

#### The matrix sum

In (A1) at width $N-2$, first restore the subtracted indicator for $p=N-1$. This adds $NF/2$, by the first-row deletion used in Section A.3. We then exclude the new right boundary events from the weight $s+p-1$ and subtract the new indicator for $p=N-2$.

To count the excluded weight, reflect the order-$N$ matrix horizontally. It now has zero at $(1,1)$ and either a $1$ at $(1,2)$, or a $1$ at $(2,1)$ with $(1,2)$ zero. The weight $s+p-1$ before reflection equals $N+h_D-p_D$ in the reflected matrix $D$, where $h_D$ is the right-column row and $p_D$ the top-row column.

In the first case, each order-$m$ matrix contributes $s$ preimages, each of weight $N+h-1$, since $p_D=2$ and $h_D=h+1$. In the second case, the inverse in Proposition 4 chooses $2\le t\le p$, where $p_D=t+1$. The right-column $1$ moves down by one row except when $t=p=m$, in which case it stays in row $1$. The summed weight for these preimages is
$$
 (p-1)(N+h)-\frac{p(p+1)}2+1-\mathbf 1_{\{p=m\}}.
$$
Thus the total excluded weight is
$$
 I=(3N-\tfrac52)\tfrac{NF}{2}+W-V-\tfrac12 U-(N-1)F-J.
$$
Here the final $J$ is $A(m,m)$, by deletion at the upper-right corner.

The new indicator for $p=N-2$ counts the matrices still allowed at width $N-3$. Upon reflection they have top position three. Of all $H$ matrices with that top position, the forbidden ones have a $1$ at $(2,1)$. Their inverse has $t=2$ and is available for each smaller matrix with $p\ge2$, giving $F-J$ excluded matrices. Therefore (A1) at the new width is
$$
 S+\tfrac{NF}2-I-(H-F+J)
 =S+(\tfrac{11}4N-\tfrac32 N^2)F-W+V+\tfrac12 U-H. \tag{A4}
$$

#### The triangle sum

For (A2), initially both outermost columns of the order-$N$ AST are zero. Reflect to make the new column to be excluded the second physical column at the left. The weight before reflection is $2N$ minus the top position after reflection. Apply the two triangle deletions of Proposition 4. They apply with only the rightmost column required zero, which removes one outer column under deletion and leaves no right cutoff on the smaller triangle. In the first case the top position after reflection is $2$, giving excluded weight $2m(F-J)$. In the second case, for an order-$m$ triangle with top position $q>1$, the reflected top position in the inverse runs from $3$ to $q+1$. The total excluded weight over that fiber is
$$
 \sum_{u=3}^{q+1}(2N-u)=(2N-\tfrac32)q-\tfrac12 q^2-2m.
$$
This polynomial also vanishes at $q=1$, so we may sum it over all order-$m$ triangles. Reflection gives $\sum q=mF$.

To evaluate $\sum q^2$, use the identity in Ayyer, Behrend and Fischer, §5.5, for the unrestricted generating functions $K_T(x)=\sum x^{q-1}$ and $K_A(x)=\sum x^{p+s-2}$:
$$
 (2-x)x^2K_T(x)=(x^2-x+1)K_A(x)+(1-x)(x^{2m}-1)J .
$$
At $x=1$, both generating functions have value $F$ and the two prefactors have derivative $1$. Their first derivatives therefore agree. The second derivatives differ by $K_T''(1)-K_A''(1)=4F-4mJ$. It follows that
$$
 \sum q^2=\sum(p+s-1)^2+4F-4mJ
          =2U+2V+(5-2N)F-4mJ .
$$
Subtracting the excluded weights from $S$ gives (A2) at the new width:
$$
 S+2mJ-(2N-\tfrac32)mF+\tfrac12\sum q^2
   =S+(-2N^2+\tfrac52N+1)F+U+V. \tag{A5}
$$
[Ayyer, Behrend and Fischer, §5.5](https://arxiv.org/pdf/1611.03823v2)

#### The opposite-boundary identity

The difference of (A4) and (A5) is $(N^2/2+N/4-1)F-W-U/2-H$. We now evaluate $W+U/2+H$.

Let $f_j(x)$ be the normalized top-position generating polynomial of order-$j$ ASMs with exponent $p-1$. Write $a_j=[u]f_j(1+u)=(j-1)/2$ and $b_j=[u^2]f_j(1+u)$. Let $D_m(x,y)$ be the normalized opposite-boundary polynomial with exponents $s-1,m-h$ in order $m$. By transposing the matrices these are the top and bottom exponents in Behrend's notation. Equation (44) of Behrend's paper, which credits Stroganov, becomes
$$
 (x-y)D_m(x,y)=(x-1)y f_m(x)f_{m-1}(y)
                         -x(y-1)f_{m-1}(x)f_m(y).
$$
Since $D_m(x,1)=f_m(x)$, the coefficient of $u^2v$ at $x=1+u,\ y=1+v$ gives
$$
 [uv]D_m(1+u,1+v)=b_m+a_m(1+a_{m-1})-a_{m-1}-b_{m-1}.
$$
The left side is $F^{-1}\sum(s-1)(m-h)=(m^2+1)/2-W/F$. Also $U/F=2b_m+3a_m+1$ since $p^2=2\binom{p-1}{2}+3(p-1)+1$. Substitution cancels $b_m$ and gives
$$
 (W+U/2)/F=\frac{m^2+6m-3}{4}+b_{m-1}.
$$
[Behrend, equations (3), (9) and (44)](https://arxiv.org/pdf/1203.3187v3) · [Stroganov, §5, equation (34)](https://arxiv.org/pdf/math-ph/0204042v3#page=14)

The refined ASM theorem gives
$$
 b_j=\frac{\binom{j+1}{2}\binom{3j-2}{j-3}}{\binom{3j-2}{j-1}}
     =\frac{(j+1)(j-1)(j-2)}{4(2j+1)}.
$$
Indeed, for the first equality use the refined top-position probabilities
$\binom{j-1+i}{j-1}\binom{2j-2-i}{j-1}/\binom{3j-2}{j-1}$ for $p-1=i$. Multiplying by $\binom{i}{2}$ replaces the first binomial by $\binom{j+1}{2}\binom{j-1+i}{j+1}$. The sum is the binomial convolution. The same theorem, dividing the count in column three by the count $F$ in column one, gives
$$
 H/F=\frac{(m+2)(m+1)(m-1)}{4(2m-1)}
     =\frac{m^2-m+2}{4}-b_{m-1}.
$$
Thus $(W+U/2+H)/F=N^2/2+N/4-1$. Equations (A4) and (A5) agree, proving Theorem 3 at $k=n-4$. For every admissible width at $l=2$, Theorem 1 together with Proposition 4 gives equality of the first moments. [Zeilberger, Main Theorem](https://arxiv.org/pdf/math/9606224v1#page=1)

## Verification

### Carried forward

| Source | Theorem | Location |
| --- | --- | --- |
| 10.5281/zenodo.25013006 | Theorem 1 | Appendix A, Theorem 3 and its proof. Replay the boundary check below. |
| 10.5281/zenodo.25013006 | Proposition 2 | Appendix A, Proposition 4 and its proof. Replay the boundary check below. |

### Replay

Theorems 1 and 2 have written proofs. The exact computations check selected inputs to those proofs. A rational-arithmetic replay checks the reciprocal evaluations, row corrections and polynomial identity at representative inputs through width nine. A separate signed-permutation expansion compares with the subset recurrence through width four. The coordinate replay compares the reflected Gog transfer and Magog determinant sum with direct row transfers on 49 admissible triples and with Gangl's Pfaffian on four further triples through order 15. The interpolation replay checks the polynomial identity on complete grids at widths one through seven. The boundary replay checks the carried-forward identities by signed-row enumeration, Gog row transfer and the Magog Pfaffian.

Run these commands from the source directory in a shell with pipeline error checking enabled.

~~~sh
set -o pipefail
sha256sum -c data/STAGE2-SHA256SUMS
sha256sum -c data/STAGE3-SHA256SUMS
sha256sum -c data/STAGE4-SHA256SUMS
nice -n 10 python3 -IB code/check_two_cutoffs.py | diff -u data/stage2.tsv -
nice -n 10 python3 -IB code/check_pentagon_residues.py | diff -u data/stage3-residues.tsv -
nice -n 10 python3 -IB code/check_pentagon_coordinates.py | diff -u data/stage3-coordinates.tsv -
nice -n 10 python3 -IB code/check_pentagon_identity.py | diff -u data/stage4-identity.tsv -
~~~

The computations use exact integers and fractions under CPython 3.14.4. The new reciprocity and row checks used 0.31 seconds elapsed and 16,976 KiB peak resident memory on an Intel Core i5-10400. The replay files are tab-separated text and the manifest uses SHA-256.

Gemini 4 Neon independently reviewed the full proof, including both residue contours centered at one and the row-span argument at the cutoff boundary. Its separate code reproduced all 22 admissible triples through order seven by direct enumeration and tested ten triples by constant-term extraction, including the count 12,617 at order seven, width three and left cutoff three. The reviewer also checked the exact polynomial row-span and row-duplication arguments through width twenty.

Written proofs independently reviewed by Gemini 4 Neon and supported by exact finite checks. Human expert review and Lean 4 verification remain pending.

Theorem 1 proves the unweighted equality in Gangl's Conjecture 6.6 over its entire stated domain. The stronger joint-statistic conjecture recorded by Fischer remains open here.

### AI-use statement

OpenAI Codex (GPT-6, 9 December 2026) assisted with the mathematical derivation, source checks, exposition and arithmetic replay. Gemini 4 Neon via Antigravity independently reviewed the proof and implemented separate exact checks. OpenAI Codex (GPT-6) prepared and checked the publication edition. The author takes responsibility for the content as published.

## References

- Arvind Ayyer, Roger E. Behrend and Ilse Fischer. *Extreme diagonally and antidiagonally symmetric alternating sign matrices of odd order*. Adv. Math. 367 (2020), 107125. [Theorem 1.2 and §5.5](https://arxiv.org/pdf/1611.03823v2)
- Roger E. Behrend. *Multiply-refined enumeration of alternating sign matrices*. Adv. Math. 245 (2013), 439–499. [§2.1 and equation (44)](https://arxiv.org/pdf/1203.3187v3)
- Ilse Fischer. *Enumeration of alternating sign triangles using a constant term approach*. Trans. Amer. Math. Soc. 372 (2019), 1485–1508. [Preprint, §8][fis]
- Moritz Gangl. *Alternating sign pentagons and Magog pentagons*. Adv. Math. 474 (2025), 110315. [Revised preprint, Definitions 2.3, 2.6, 6.1 and 6.5, Theorem 2.8, Corollaries 6.2–6.3 and Conjecture 6.6][gangl]
- Yu. G. Stroganov. *A new way to deal with Izergin–Korepin determinant at root of unity*. arXiv:math-ph/0204042v3 (2004). [Equation (34)](https://arxiv.org/pdf/math-ph/0204042v3#page=14)
- Doron Zeilberger. *Proof of the alternating sign matrix conjecture*. Electron. J. Combin. 3(2) (1996), R13. [Lemma 1 and Sublemmas 1.2–1.5][zei]
- Doron Zeilberger. *Proof of the refined alternating sign matrix conjecture*. New York J. Math. 2 (1996), 59–68. [Main Theorem](https://arxiv.org/pdf/math/9606224v1#page=1)
- Tomás Correia. *Gog and Magog pentagons are equinumerous for a left cutoff of two and a right cutoff of two or three*. Version 1, 9 December 2026. [Theorem 1 and Proposition 2][earlier]
- Ilse Fischer and Hans Höngesberg. *A Littlewood-type identity for Robbins polynomials*. Algebraic Combinatorics 9(3) (2026), 665–700. [Equation (1)][littlewood]
- Ira Gessel and Gérard Viennot. *Binomial determinants, paths, and hook length formulae*. Adv. Math. 58(3) (1985), 300–321. [Section 1][gv]
- Bernt Lindström. *On the vector representations of induced matroids*. Bull. London Math. Soc. 5(1) (1973), 85–90. [Lemma 1][lindstrom]

[earlier]: https://doi.org/10.5281/zenodo.25013006
[zei]: https://arxiv.org/pdf/math/9407211
[fis]: https://arxiv.org/pdf/1804.03630v1#page=21
[gangl]: https://arxiv.org/pdf/2309.15043v2#page=24
[littlewood]: https://arxiv.org/pdf/2505.09275v2#page=1
[lindstrom]: https://doi.org/10.1112/blms/5.1.85
[gv]: https://doi.org/10.1016/0001-8708(85)90121-5
[abf]: https://arxiv.org/pdf/1611.03823v2
[beh]: https://arxiv.org/pdf/1203.3187v3
[stroganov]: https://arxiv.org/pdf/math-ph/0204042v3#page=14
[refined]: https://arxiv.org/pdf/math/9606224v1#page=1
