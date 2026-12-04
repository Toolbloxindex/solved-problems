# Counterexamples to a uniform $C\in\mathbb N$ for split $x^{2p}+gx^p+h$ over odd prime fields with $3\operatorname{natdeg}(g)<p+3C$ and $3\operatorname{natdeg}(h)<2p+3C$, excluding $(x^p-x)^2$, $(x-t)^p(x-s)^p$, and $(x^p-x)(x-t)^p$ for $t,s\in\mathbb F_p$

## Source and exact scope

Luca Ghidelli's MathOverflow problem asks whether a single additive allowance in the two degree bounds works over every odd prime field. For each proposed nonnegative integer allowance, the proof finds an odd prime where every split polynomial of the prescribed shape within the bounds belongs to one of the three excluded families. This answers the existence question in the negative. The problem had no answers or comments as of 4 December 2026. [MathOverflow problem 302181](https://mathoverflow.net/questions/302181)

The Lean statement comes from upstream repository commit `64ac41e570e1bd2b504c06b02c1f314cff7ab6cc` (statement credited to @lightsmite).

Write $\delta(f)=\operatorname{natdeg}(f)$ for the natural degree, which is the usual degree for $f\ne0$ and $0$ for the zero polynomial. Increasing any proposed source allowance to a natural number $C$ preserves both strict degree bounds. Clearing denominators then gives the inequalities below, which also hold for a zero coefficient polynomial under the natural-degree convention.

Lean treats a constant times a product of monic linear factors as split, including the zero polynomial. For example, at an odd prime $p$, taking $C=p$, $g=-x^p$, and $h=0$ gives $3p<4p$ and $0<5p$. The resulting $F=0$ differs from every excluded form, since each is monic. At the obstructing primes chosen in the proof, the degree bounds force $F$ to be monic of degree $2p$. Splitting there is precisely factorization as a product of monic linear factors over $\mathbb F_p$, so the negative result applies under the source convention.

**Counterexample.** For every $C\in\mathbb N$, there is an odd prime $p$ for which no pair $g,h\in\mathbb F_p[x]$ satisfies the following conditions simultaneously with $F=x^{2p}+gx^p+h$.
$$
\begin{gathered}
3\delta(g)<p+3C,\qquad 3\delta(h)<2p+3C,\qquad F\text{ splits over }\mathbb F_p,\\
F\ne (x^p-x)^2,\\
F\ne (x-t)^p(x-s)^p\quad\text{for all }t,s\in\mathbb F_p,\\
F\ne (x^p-x)(x-t)^p\quad\text{for all }t\in\mathbb F_p.
\end{gathered}
$$

## Proof

### The prime and the degree bounds

Every positive integer $n\equiv2\pmod 3$ has a prime divisor congruent to $2$ modulo $3$. Since $n\ge2$, take a prime divisor $q$ and write $n=qj$. If $q\equiv2\pmod3$, use $q$. If $q\equiv0\pmod3$, the product would have residue $0$. The remaining case is $q\equiv1\pmod3$, which forces $j\equiv2\pmod3$. Here $0<j<n$, so induction gives the desired divisor of $j$, hence of $n$. Apply this to $n=3N!-1$ for any natural bound $N$. A prime divisor $p\le N$ would divide $N!$ and $3N!-1$, hence would divide $1$.

Given $C$, put $k=C+5$ and take any prime divisor $p\equiv2\pmod3$ of $3(10000k)!-1$. Then $p>10000k$, so $p$ is odd. Set $d=\lfloor p/3\rfloor+k$. Writing $p=3r+2$, the strict bounds in the claim give $\delta(g)\le r+C$ and $\delta(h)\le 2r+C+1$. Thus
$$
\delta(g)\le d,\qquad \delta(h)\le2d,\qquad 3d\le p+3k.
$$
In particular $2d<p$, $3d<2p$, and $d\ge1$. Work over $\mathbb F_p$ for the rest of the proof. Write $Y=x^p$ and $D=Y-x$. Fermat's little theorem gives $Y(t)=t$ for all $t\in\mathbb F_p$ and $t^{p-1}=1$ for $t\ne0$. Also $D'=-1$ and $\delta(D)=p$. We will show that splitting forces one of the excluded forms.

### A differential identity for split polynomials

For any split $F$, we have $F\mid DF'$. The factor theorem gives $x-t\mid D$ for every $t\in\mathbb F_p$. If $L=x-t$ and $DP'=Pq$, then writing $D=Lr$ gives $D(LP)'=LP(r+q)$. This proves divisibility by induction through the linear factors, starting with $P=1$. A constant factor scales both sides equally.

The terms $gY$ and $h$ have natural degrees at most $p+d$ and $2d$, both less than $2p$. Thus $F=Y^2+gY+h$ is monic of degree $2p$. Since $Y'=0$, we have $F'=g'Y+h'$. If $DF'=qF$, then $\delta(q)\le d$ by $\delta(DF')\le2p+d$ and additivity of degree for nonzero products. For upper bounds on natural degrees of sums and products we use the maximum and sum of the individual bounds, respectively. Rearranging $DF'=qF$ gives
$$
(g'-q)Y^2=(xg'+qg-h')Y+xh'+qh.
$$
The terms on the right have degree at most $p+2d$ and $\max(2d+1,3d)$, respectively, both less than $2p$. If $g'-q$ were nonzero the left side would have degree at least $2p$. Hence $DF'=g'F$.

Define
$$
 A=2x+g,\qquad G=g',\qquad H=x^2+xg+h,\qquad U=h'-(x+g)G .
$$
Expanding $F$ in powers of $D$ gives $F=D^2+AD+H$. Substituting $F'=GY+h'$ in $DF'=GF$ gives $HG=DU$. Differentiating $A,H$ gives the other two relations
$$
 A'=G+2,\qquad H'=A(G+1)+U .
$$
The degree bounds give $\delta(A),\delta(G)\le d$ and $\delta(H)\le2d$.

### A low-degree differential relation for $A$

Suppose $U\ne0$. Then $H,G\ne0$ by $HG=DU$, and taking degrees gives
$$
 p+\delta(U)=\delta(H)+\delta(G)\le 3d .
$$
Consequently $\delta(U)\le3k$ and $\delta(G)\ge p-2d\ge d-3k$. Also $p\le3d$ and $p>10000k$ give $d\ge3k+3$. Since $G=A'-2$, we have $\delta(G)\le\delta(A)$, so $A\ne0$ and $\delta(A)\ge d-3k$.

We use two coefficient facts in characteristic $p$. If $\delta(P)<2p$, the coefficient of $x^p$ in $P$ is zero and $\delta(P')\le n$, then $\delta(P)\le n+1$. For any exponent $j>n+1$ up to $\delta(P)$, the coefficient of $x^{j-1}$ in $P'$ is $j$ times the coefficient of $x^j$ in $P$. The only possible multiple of $p$ in that range is $p$, whose coefficient was assumed zero. Also, if $\delta(P)+1<p$, termwise integration gives a primitive of degree at most $\delta(P)+1$, since each exponent $i$ of $P$ has $1\le i+1<p$.

Put $W=2H-A^2$. The differential relations give $W'=2(U-A)$, so $\delta(W')\le d$. Since $\delta(W)\le2d<p$, the first coefficient fact yields $\delta(W)\le d+1$.

Take a primitive $v$ of $U$, with $\delta(v)\le3k+1\le4k$. Fix its constant term by requiring the coefficient of $x^p$ in $T=A^3-6vY$ to be zero. Adding a constant $b$ to $v$ changes that coefficient by $-6b$, and $6$ is invertible since $p>10000k$. We have
$$
 T'=3A^2(G+2)-6UY=6A^2-3WG-6xU,
$$
where $HG=(Y-x)U$ was used in the last equality. The bounds give $\delta(T)\le\max(3d,p+4k)<2p$ and $\delta(T')\le2d+1$. Thus $\delta(T)\le2d+2$ by the first coefficient fact. Define $E=3vA'-UA$. The $Y$-terms cancel in
$$
 EA^2=vT'-UT .
$$
The right side has degree at most $2d+3k+2$. If $E\ne0$, subtracting $2\delta(A)\ge2d-6k$ gives $\delta(E)\le9k+2\le10k$. The same bound holds for $E=0$. In particular, with $a=3v$ and $R=6v-E$, we have
$$
 aA'=UA+E,\qquad aG=UA-R,\qquad \delta(R)\le10k .
$$
Since $v'=U\ne0$, both $v$ and $a$ are nonzero.

### A cubic relation for $A$

Set $S=U'R+2U^2-UR'$. Differentiate $aG=UA-R$, multiply by $U$, and subtract $U'$ times the original equation. Using $a'=3U$ and $A'=G+2$ gives the first identity below. The same operations on $HG=DU$, using $D'=-1$, give the second.
$$
\begin{aligned}
 aUG'&=S+G(aU'-2U^2),\\
 UHG'+U^2&=G(HU'-UH').
\end{aligned}
$$
Multiplying the second identity by $a$ and subtracting $H$ times the first gives $SH+aU^2=GK$, where
$$
 K=a(HU'-UH')-H(aU'-2U^2).
$$
We have $\delta(S)\le13k$. If $S=0$, then $G$ divides the nonzero polynomial $aU^2$ of degree at most $10k$. This is impossible since $\delta(G)\ge p-2d\ge p/3-2k>10k$.

Define
$$
 L=U^2S,\qquad N=-6vU^4-SR^2,\qquad J=2U^2K-aS(UA+R).
$$
Then $L\ne0$, $\delta(L)\le19k$, and $\delta(N)\le33k$. Multiplying $SH+aU^2=GK$ by $2U^2$ and using $(UA)^2-R^2=aG(UA+R)$ gives
$$
 LW=N+GJ .
$$
If $J\ne0$, then
$$
 \delta(J)\le\max(19k+d+1,33k)-\delta(G)\le37k,
$$
by $\delta(G)\ge d-3k$ and $\delta(G)\ge0$. This bound also holds when $J=0$.

Now
$$
 (UA-R)\bigl(aLA^2+(UA-R)J+aN\bigr)=2a^2LU D.
$$
Indeed, the second factor is $aL(A^2+W)=2aLH$, by the relation for $LW$, and the first factor is $aG$. Expanding gives $q_3A^3+q_2A^2+q_1A+q_0=wD$, with
$$
\begin{aligned}
 q_3&=aLU,& q_2&=U^2J-aLR,\\
 q_1&=U(aN-RJ)-RUJ,& q_0&=-R(aN-RJ),\
 w&=2a^2LU .
\end{aligned}
$$
All these coefficients have natural degree at most $m=100k$. In order, the product and sum bounds give $26k,43k,50k,57k,30k$. Both $q_3$ and $w$ are nonzero because $a,L,U$ are nonzero and $p>3$. We also have $\delta(a),\delta(U),\delta(E)\le m$ and $\delta(A)\ge p/3-2k>3m$.

### Differentiation and root counting

Differentiate the cubic identity, multiply by $aw$, and subtract $aw'$ times the original cubic identity. This cancels the terms involving $D$, leaving $-aw^2$ on the right since $D'=-1$. Using $aA'=UA+E$ and moving $-aw^2$ to the left gives $i_3A^3+i_2A^2+i_1A+i_0=0$, where
$$
\begin{aligned}
 i_3&=awq_3'+(3wU-aw')q_3,\\
 i_2&=awq_2'+(2wU-aw')q_2+3wEq_3,\\
 i_1&=awq_1'+(wU-aw')q_1+2wEq_2,\\
 i_0&=awq_0'-aw'q_0+wEq_1+aw^2 .
\end{aligned}
$$
Each summand in $i_0,i_1,i_2$ has degree at most $3m<\delta(A)$. The equation implies $A\mid i_0$, hence $i_0=0$. Cancel $A$ and repeat for $i_1$ and $i_2$. The remaining term gives $i_3=0$. Taking $q_3i_2-q_2i_3=0$ and cancelling $w$ gives
$$
 a q_3 q_2'+3Eq_3^2=(Uq_3+aq_3')q_2 .
$$
With $B=3q_3A+q_2$, the product rule and $aA'=UA+E$ therefore give
$$
 aq_3B'=(Uq_3+aq_3')B.
$$

Put $Z=vq_3^3$. It is nonzero and $\delta(Z)\le4m$, while $\delta(B)\le d+m$. Multiplying the last differential equation by $q_3^2B^2$ and using $a=3v$, $v'=U$ gives $Z(B^3)'=Z'B^3$. Thus
$$
 (B^3Z^{p-1})'=Z^{p-2}\bigl(Z(B^3)'-Z'B^3\bigr)=0 .
$$
A polynomial with derivative zero in characteristic $p$ has nonzero coefficients only at exponents divisible by $p$, since differentiation multiplies each coefficient by its exponent. It follows that $B^3Z^{p-1}=Q(x^p)$ for some polynomial $Q$. Comparing degrees and using $3(d+m)\le p+303k<2p$ gives
$$
 p\delta(Q)\le 3\delta(B)+(p-1)\delta(Z)\le p(\delta(Z)+2).
$$
For each $t\in\mathbb F_p$ with $Z(t)\ne0$, evaluation gives $B(t)^3=Q(t)$ by Fermat's little theorem.

Let $M=3q_3R+q_2U$ and $V=QU^3-M^3$. The relation $aG=UA-R$ gives $BU-M=3q_3aG$. We have $\delta(M)\le m+10k$ and
$$
 \delta(V)\le\max(4m+2+9k,3m+30k)\le5m.
$$
At any $t\in\mathbb F_p$ with $H(t)Z(t)\ne0$, the relation $HG=DU$ gives $G(t)=0$, since $D(t)=0$. Hence $B(t)U(t)=M(t)$ and $V(t)=0$. Thus $HZV$ vanishes at all $p$ field elements. A nonzero polynomial over a field has at most its degree many distinct roots, by factoring out the corresponding linear factors. Here $\delta(HZV)\le2d+9m\le2p/3+902k<p$, so $HZV=0$. Since $H,Z\ne0$, this gives $V=0$.

The cube map on $\mathbb F_p$ is injective. For two nonzero elements with equal cubes, their ratio has both third power and $(p-1)$st power equal to $1$. As $p\equiv2\pmod3$, the exponents are coprime, so Bézout's identity gives that the ratio is $1$. A cube equals zero only for the zero element. Now for every $t$ with $Z(t)\ne0$, the identity $V=0$ says $(B(t)U(t))^3=M(t)^3$, so $B(t)U(t)=M(t)$. In $BU-M=3q_3aG$, the factor $3q_3(t)a(t)$ is nonzero by $Z(t)=v(t)q_3(t)^3\ne0$ and $p>3$. Thus $G(t)=0$ and $ZG$ vanishes at all $p$ elements. This contradicts $ZG\ne0$ and $\delta(ZG)\le4m+d\le p/3+401k<p$. We conclude that $U=0$.

### The three forms and the contradiction

If $G=0$, the identity $DF'=GF$ and $F'=GY+h'$ give $h'=0$. Both $g$ and $h$ have degree less than $p$. The description of polynomials with zero derivative shows that they are constants, say $g=b$ and $h=c$. Since $F$ splits and has positive degree, it has a root $t\in\mathbb F_p$. By $t^p=t$, this gives $t^2+bt+c=0$. Put $s=-b-t$, so $t+s=-b$ and $ts=c$. Consequently $F=(Y-t)(Y-s)=(x-t)^p(x-s)^p$, using the characteristic-$p$ power identity and $t^p=t$, $s^p=s$.

If $G\ne0$, then $HG=DU$ gives $H=0$, and $H'=A(G+1)+U$ gives $A(G+1)=0$. If $A=0$, the expansion in $D$ gives $F=D^2$. Otherwise $G+1=0$ and $(g+x)'=0$. Since $\delta(g+x)<p$, we have $g+x=-t$ for some $t\in\mathbb F_p$. Hence
$$
 F=D(D+A)=D(Y-t)=D(x-t)^p .
$$
Each form contradicts one of the exclusions. The prime chosen for $C$ therefore admits no pair $g,h$ as required.

Lean checks the three possible residues $q\bmod3\in\{0,1,2\}$ in the branch $q\bmod3\ne2$. Residue $0$ contradicts the product residue $2$, residue $1$ is the only remaining case and yields $j\bmod3=2$, and residue $2$ contradicts the branch hypothesis. Lean also verifies the closed arithmetic propositions $0<2$, $0<3$, $0<6$, $2-1=1$, and $3-1=2$.

## Lean statements

- `OMA.S_mo_302181.main` is the proposition that a natural $C$ works at every odd prime, with scaled strict inequalities on natural degrees, splitting, and the three exclusions. [Lean statement](statement.lean)
- `OMA.disproof` proves the negation of the proposition stated by `OMA.S_mo_302181.main`. [Lean proof](proof.lean)
- `Lacunary.prime_two_mod_three` supplies primes of residue $2$ above any natural bound. `Lacunary.mo_classify` proves that split $x^{2p}+gx^p+h$ over $\mathbb F_p$ belongs to one of the three excluded families when $p$ is prime, $k\ge5$, $p>10000k$, $p\equiv2\pmod3$, $3d\le p+3k$, $\delta(g)\le d$, and $\delta(h)\le2d$, for natural numbers $d$ and $k$.
- `Lacunary.mo_dvd_derivative` and `Lacunary.mo_log_identity` establish divisibility and identify the quotient. `Lacunary.mo_linear` constructs the primitive and the bounded-degree remainder in the differential relation for $A$. `Lacunary.mo_nonzero_impossible` constructs the cubic under $U\ne0$. It uses `Lacunary.mo_homogeneous` to obtain the equation for $B$, and `Lacunary.mo_cubic_impossible` uses `Lacunary.mo_frob_ratio` and the root bound to reach the contradiction. `Lacunary.mo_constant_case` gives the two-factor form when both coefficient derivatives vanish.
