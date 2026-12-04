# A three-open counterexample to degree-two Čech vanishing on an affine scheme

## Source and exact scope

MathOverflow problem 512323 asks whether the positive-degree Čech cohomology of a quasi-coherent sheaf on an affine scheme vanishes for every open cover. The problem notes vanishing in degree one for arbitrary covers and in all positive degrees for covers by quasi-compact opens. The catalogue credits the source problem to naahiv. [MathOverflow problem 512323](https://mathoverflow.net/questions/512323)

The formalization uses the statement from LeftToSolve's open-math-agents repository (commit 7f5e0bbdd1037c502ba75c1568f45719830447b6). In degree $p$, the Čech cochain group for the specified cover is the product of the additive groups of sections over intersections indexed by ordered $(p+1)$-tuples, with repetitions allowed. The differential is the alternating sum of the restrictions obtained by deleting one index.

On the affine scheme constructed below, the structure sheaf has a nonzero degree-two Čech class for a cover by three opens. A single such cover gives a full negative answer to the problem.

**Counterexample.** There exist an affine scheme $S$, a quasi-coherent $\mathcal O_S$-module $\mathcal F$, a family $(U_i)_{i\in I}$ of open subsets of $S$ with $\bigcup_{i\in I} U_i=S$, and a positive natural number $p$ such that $\check H^p((U_i)_{i\in I},\mathcal F)\ne 0$ in the ordered-tuple complex. Here $I=\{0,1,2\}$, $\mathcal F=\mathcal O_S$, and $p=2$.

## Proof

### The ring and the cover

Let $B=\{\mathrm{false},\mathrm{true}\}$ and put $p_{\mathrm{false}}=2$ and $p_{\mathrm{true}}=3$. For $b\in B$, let $q_b$ be the other member of $\{2,3\}$. Use $t$ as the polynomial variable and define

$$
R=\left\{(P,(a_{b,n})_{b\in B,\,n\in\mathbb N})\in
\mathbb Z[t]\times\prod_{(b,n)\in B\times\mathbb N}\mathbb Z
\;\middle|\;
\exists N\in\mathbb N\ \forall b\in B\ \forall n\ge N,\quad a_{b,n}=P(p_b^n)
\right\}.
$$

This is a subring with componentwise operations. Evaluation at $p_b^n$ is a ring homomorphism, so addition and multiplication preserve the defining equality beyond the larger of the two bounds, and negation preserves the same bound. The zero and unit satisfy the equality for all $n$. Write $c:R\to\mathbb Z[t]$ for the polynomial projection and $\pi_i:R\to\mathbb Z$ for the projection at $i=(b,n)$.

Let $x=(t,(p_b^n)_{b,n})$. For each $i=(b,n)$ let $e_i$ have polynomial component zero, integer component $1$ at $i$, and zero at all other indices. It belongs to $R$ with bound $n+1$ and is an idempotent. Componentwise multiplication gives $e_i x=p_b^n e_i$.

Take $S=\operatorname{Spec}R$, which is affine, and $\mathcal F=\mathcal O_S$. In Lean the coefficient sheaf is the unit module sheaf. It is isomorphic to the free module sheaf on one generator, which is quasi-coherent. The map to the free sheaf selects its generator and the map back sends that generator to the unit section. Their composite on the unit module fixes the unit section, which determines a map out of that module. The other composite fixes the sole free generator, hence is the identity by the free sheaf's universal property. Quasi-coherence is preserved by this isomorphism.

Write $D(a)=\{\mathfrak p\in S:a\notin\mathfrak p\}$ and define

$$
W=D(x)\cup\bigcup_{i\in B\times\mathbb N}D(e_i),
\qquad (U_0,U_1,U_2)=(D(2),D(3),W).
$$

A prime ideal cannot contain both $2$ and $3$, since their difference is $1$. Thus $D(2)$ and $D(3)$ already cover $S$. The principal-open identity $D(ab)=D(a)\cap D(b)$ follows from primality, so $U_0\cap U_1=D(6)$. On $D(6)\cap D(e_i)$ with $i=(b,n)$, a prime ideal avoids both $p_b^n$ and $e_i$. For $n=0$, the first element is $1$, and for $n>0$, avoidance follows from $p_b\notin\mathfrak p$. It therefore avoids $p_b^n e_i=e_i x$ and hence avoids $x$. Intersecting the definition of $W$ with $D(6)$ now gives

$$
T:=U_0\cap U_1\cap U_2=D(6)\cap W=D(6x).
$$

The open $W$ is non-quasi-compact. For every $i=(b,n)$ with $n\ge1$, the inverse image $\pi_i^{-1}((p_b))$ is a prime ideal of $R$. It contains $x$ and all $e_j$ with $j\ne i$, and it avoids $e_i$. Thus any subcover of $W$ from the displayed union must include $D(e_i)$ for every such $i$.

### Restrictions from pairwise intersections

The affine structure-sheaf localization theorem identifies $\Gamma(D(d),\mathcal O_S)$ with $R[1/d]$. In particular, each section has a representation $a/d^k$ for $a\in R$, $k\in\mathbb N$, and restrictions preserve the images of elements of $R$. Restrictions compose along chains of open inclusions.

Let $K=\operatorname{Frac}(\mathbb Z[t])$. The projection $c$ induces a ring map $\rho:\Gamma(T,\mathcal O_S)\to K$ since $c(6x)=6t\ne 0$ is invertible in $K$. Write

$$
A=\{P/h\in K:P\in\mathbb Z[t],\ h\in\mathbb Z\setminus\{0\}\}.
$$

This is an additive subgroup of $K$. Fractions with denominators $h$ and $h'$ can be added over the nonzero integer $hh'$, and negation changes the sign of the numerator. The image under $\rho$ of a restriction from $D(6)$ lies in $A$, since a section $a/6^k$ has image $c(a)/6^k$.

For the other two pairwise intersections, fix $b\in B$ and a section $u$ on $D(q_b)\cap W$. The principal open $D(d)$ for $d=q_bx$ lies in this intersection and contains $T$. Write $u|_{D(d)}=a/d^k$. For each $i=(b,n)$, the open $D(e)$ for $e=q_b e_i$ also lies in $D(q_b)\cap W$. Write $u|_{D(e)}=z/e^m$, allowing $z$ and $m$ to depend on $i$.

On $D(de)$ these two restrictions agree because both come from $u$. Multiplying the equal fractions by the denominators gives equality of the images of $ae^m$ and $zd^k$ in $R[1/(de)]$. The equality criterion for localization says that some power of $de$ annihilates their difference in $R$. Under $\pi_i$, that power maps to a nonzero integer because $\pi_i(de)=q_b^2p_b^n$. Cancelling in $\mathbb Z$ gives

$$
\pi_i(a)q_b^m=\pi_i(z)(q_b p_b^n)^k.
$$

The coprime integers $p_b$ and $q_b$ have coprime powers, so $p_b^{nk}$ divides $\pi_i(a)$ by Euclid's lemma. The integer tests used here and below were machine-checked for both values of $b$. They give $|p_b|>1$, $p_b\ne0$, $q_b\ne0$, and the Bézout identity with coefficients $(-1,1)$ for $(p_b,q_b)=(2,3)$ and $(1,-1)$ for $(p_b,q_b)=(3,2)$. By the defining property of $a\in R$, there is $N$ such that $\pi_{(b,n)}(a)=c(a)(p_b^n)$ for all $n\ge N$. Consequently $(p_b^n)^k$ divides $c(a)(p_b^n)$ for every $n\ge N$.

To pass from this divisibility to the polynomial, suppose $P\in\mathbb Z[t]$ and $(p_b^n)^k\mid P(p_b^n)$ for all $n\ge N$. We prove $t^k\mid P$ by induction on $k$, with the case $k=0$ immediate. At exponent $k+1$, assume $P(0)\ne 0$ and choose $n=\max(N,|P(0)|)$. Since $t$ divides $P(t)-P(0)$, we have $p_b^n\mid P(p_b^n)-P(0)$. The hypothesis gives $p_b^n\mid P(p_b^n)$, so $p_b^n\mid P(0)$. This contradicts $p_b^n>n\ge |P(0)|$. The strict inequality holds for all $n\ge0$ since $p_b\ge2$ and $2^n\ge n+1$ by induction. Thus $P(0)=0$ and $P=tQ$ for some $Q\in\mathbb Z[t]$. Evaluating at each $p_b^n$ and cancelling the nonzero factor $p_b^n$ gives $(p_b^n)^k\mid Q(p_b^n)$ for every $n\ge N$. Induction gives $t^k\mid Q$, as required.

Apply this to $P=c(a)$ to write $c(a)=t^k Q$. In $K$, the image of $u|_T$ is then

$$
\rho(u|_T)=\frac{c(a)}{(q_b t)^k}=\frac{Q}{q_b^k}\in A.
$$

This handles $D(3)\cap W$ when $b=\mathrm{false}$ and $D(2)\cap W$ when $b=\mathrm{true}$. The closed arithmetic facts $2\cdot3=6$ in $R$ and $6\ne0$ in $\mathbb Z[t]$ and in $\mathbb Z$ were also machine-checked.

### A nonzero degree-two class

In $R[1/(6x)]$, the element $x$ is invertible since $6x$ is invertible. Let $s=6/(6x)$ be its inverse, a section on $T$. Then $\rho(s)=1/t$. If $1/t=P/h$ with $P\in\mathbb Z[t]$ and $h\in\mathbb Z\setminus\{0\}$, cross multiplication gives $h=tP$ in $\mathbb Z[t]$, using the injective embedding in $K$. Evaluating at $t=0$ gives $h=0$. Hence $\rho(s)\notin A$.

For a tuple $a=(a_0,\ldots,a_m)$ of cover indices, write $U_a=\bigcap_{r=0}^m U_{a_r}$ and let $a^{\widehat j}$ denote the tuple with position $j$ deleted. The Čech complex has these intersections as its factors in degree $m$. In Lean the faces act by projection to the factor for the deleted tuple followed by restriction to $U_a$, and the differential is their alternating sum. Thus for an $(m+2)$-tuple $a$, the differential of an $m$-cochain $v$ has component

$$
(\delta v)_a=\sum_{j=0}^{m+1}(-1)^j\, v_{a^{\widehat j}}|_{U_a}.
$$

For a triple $a$, let $\epsilon(a)=0$ if any index repeats. Otherwise let $\epsilon(a)$ be the sign of the permutation $a$ of $(0,1,2)$, equivalently $(-1)$ raised to the number of inversions of $a$. Define the degree-two cochain $z$ to have component $\epsilon(a)s$ when $a$ has all three indices and $0$ otherwise. In the first case $U_a=T$. For a quadruple that omits an index, every face also omits that index and contributes zero. If the quadruple contains all three indices, its intersection is $T$ and the coefficient of $s$ in its differential component is

$$
\sum_{j=0}^{3}(-1)^j\epsilon(a^{\widehat j})=0.
$$

Indeed, the repeated index occurs at two positions $r<u$. Only deletion at $r$ or $u$ leaves three distinct indices. The two remaining permutations differ by moving the repeated index across $u-r-1$ entries, so their signs differ by a factor $(-1)^{u-r-1}$. The deletion signs make the two terms opposite. Lean checked that the sum is zero for each of the $3^4=81$ ordered quadruples of indices from $\{0,1,2\}$. It also checked, for all $3^3=27$ ordered triples from the same set, that omission of an index implies $\epsilon(a)=0$, and verified $\epsilon(0,1,2)=1$. The product projections determine the cochain, so vanishing in every component gives $\delta z=0$.

If $z=\delta v$ for a degree-one cochain $v$, the component at $(0,1,2)$ would give

$$
s=v_{(1,2)}|_T-v_{(0,2)}|_T+v_{(0,1)}|_T.
$$

Lean splits the deletion index into $0,1,2$, giving the faces $(1,2),(0,2),(0,1)$ respectively. In each face its two positions give the two open inclusions needed to identify the intersection. The images of all three terms under $\rho$ lie in $A$ by the pairwise restriction argument. Since $A$ is an additive subgroup, this would give $\rho(s)\in A$, a contradiction.

Degree-two cohomology is the kernel of the differential from degree two to degree three modulo the image from degree one. In Lean, zero homology implies exactness at degree two, and exactness of this sequence of abelian groups would make every cocycle a boundary. The cochain $z$ therefore gives a nonzero class. The degree is positive, as machine-checked by the test $0<2$, so this class refutes the universal vanishing assertion.

## Lean statements

- `OMA.S_mo_512323.main` states universal vanishing for affine schemes, quasi-coherent module sheaves, indexed open covers, and positive degrees. `OMA.disproof` proves its negation by applying that assertion to the explicit cover and the structure sheaf in degree two. [Lean statement](statement.lean) · [Lean proof](proof.lean)
- In the namespace `OMA.Mo512323`, `ringBase` defines $R$, `cover` defines the three opens, `cover_sup` proves that they cover $S$, and `six_wide` together with `D_six` identifies the triple intersection with $D(6x)$. The lemma `unit_quasicoherent` proves quasi-coherence of the coefficient sheaf. [Lean proof](proof.lean)
- In the same namespace, `eventual_X_power_dvd` deduces polynomial divisibility from eventual divisibility at the evaluation points, and `pole_bound` applies this to the numerator of a section. The map `centerSection` induces the fraction-field map $\rho$ on $T$. The lemmas `side_regular` and `affine_pair_regular` put the images of pairwise restrictions in the subgroup `regular`, while `obstruction_exists` produces a section whose image lies outside it. [Lean proof](proof.lean)
- The definition `coverCech` gives the complex for the three-open cover, and `cocycle` builds the degree-two cochain from a section on $T$. The lemma `cover_d_apply` gives the component formula for the differential, and `orient_cancel` gives the alternating sign identity. The lemmas `cocycle_closed` and `obstruction_not_boundary` show that the constructed cochain is closed and cannot be a boundary. [Lean proof](proof.lean)
