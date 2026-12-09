# The exact stationary denominator of the disordered asymmetric Glauber chain

Tomás Correia · Independent researcher · Version 1.0

## Result

Let $L\ge 1$. On $\{0,1\}^L$, fix $\eta_0=0$ and flip $\eta_i$ at rate $\alpha_i$ when $\eta_i\ne\eta_{i-1}$, and at rate $\beta_i$ when $\eta_i=\eta_{i-1}$. Write $v_L(\eta)$ for the normalized stationary probability, as a rational function of the independent rate variables. With $s_i=\alpha_i+\beta_i$, the least common denominator in $\mathbb Z[\alpha_1,\beta_1,\ldots,\alpha_L,\beta_L]$, with positive sign on positive rates, is
$$
Z=\prod_{i=1}^{L}s_i\prod_{1\le i<j\le L}(s_i+s_j).
$$
In particular, the polynomials $Zv_L(\eta)$ have greatest common divisor $1$ up to sign.

## Source and scope

Arvind Ayyer determined the spectrum and stationary one-site densities, and proved the normalization product for two specializations. Conjecture 1 proposes the exact polynomial denominator for independent site rates. [Ayyer, Theorem 1, Lemma 6, Section 6, Eq. (26), preprint p. 10, and Section 7](https://arxiv.org/pdf/1012.0875v1#page=10).

Adjacent-collision arguments for Pfaffian spin-pair evolution appear in [Garrod, Poplavskyi, Tribe and Zaboronski, Lemma 7](https://arxiv.org/pdf/1507.01843v3#page=14).

Strehl found a related product for an asymmetric exclusion process with rightward hops and annihilation. [Strehl (2020), Theorem 7, pp. 28–29](https://www.mat.univie.ac.at/~slc/wpapers/s81strehl.pdf#page=28).

## Proof

### Spin moments and Pfaffians

Let $R=\mathbb Z[\alpha_1,\beta_1,\ldots,\alpha_L,\beta_L]$, $K=\operatorname{Frac}(R)$, and $d_i=\alpha_i-\beta_i$. Write $[L]=\{1,\ldots,L\}$ and first take positive real rates. Every single-site flip then has positive rate, so the finite chain is irreducible. Put $\sigma_i=(-1)^{\eta_i}$, so $\sigma_0=1$, and set $W(S)=\mathbb E[\prod_{i\in S}\sigma_i]$. A flip at $i\in S$ multiplies the product by $-1$. Also, twice the rate of that flip is $s_i-d_i\sigma_{i-1}\sigma_i$. Thus stationarity gives
$$
 \left(\sum_{i\in S}s_i\right)W(S)
 =\sum_{i\in S}d_i\,\mathbb E\!\left[\sigma_{i-1}\!\!\prod_{j\in S\setminus\{i\}}\sigma_j\right],
 \qquad W(\varnothing)=1. \tag{1}
$$
On the right delete site $0$ and erase repeated sites in pairs. Each resulting subset has strictly smaller sum of site indices. The equations determine $W$ uniquely over $K$ and show it represents the real moments for positive rates. Character inversion gives the rational functions representing the stationary probabilities:
$$
2^L v_L(\eta)=\sum_{S\subseteq [L]}(-1)^{\sum_{i\in S}\eta_i}W(S). \tag{2}
$$
Indeed, the sum of character products at two configurations is $2^L$ if they agree and zero otherwise.

Use $s_0=d_0=0$. Define a skew matrix $\Omega$, with indices $0,\ldots,L$, by the upper-triangular equations
$$
(s_i+s_j)\Omega_{ij}
 =d_i\Omega_{i-1,j}+d_j U_{i,j-1}\quad (0\le i<j\le L), \tag{3}
$$
where the first term is omitted for $i=0$, $U_{ii}=1$, and $U_{ij}=\Omega_{ij}$ for $i<j$. In particular $\Omega_{0j}=\prod_{r=1}^j d_r/s_r$. Equation (3) is triangular in $i+j$.

For an even ordered list $T$ of distinct sites in $\{0,\ldots,L\}$ write $F(T)=\operatorname{Pf}(\Omega_T)$ and $F(\varnothing)=1$. The list for $S$ is its increasing list, padded on the left by $0$ if $|S|$ is odd. Then $W(S)=F(T)$. To prove this, use the matching expansion of the Pfaffian. Multiplying a matching term by $\sum_{i\in T}s_i$ sums the factors $s_i+s_j$ over its edges. Apply (3) to each edge. For a fixed lowered site $i>0$, this changes exactly the corresponding endpoint label to $i-1$. If the predecessor is absent, the new list is still ordered and distinct. If the predecessor is present, the two positions at the collision are adjacent. For matchings that do not pair these positions, interchanging their two partners preserves the product and reverses the sign. The transposition reverses the matching sign, and both partners lie outside the adjacent pair, so the order of the endpoints on each edge is preserved. The matchings that pair the two positions use the diagonal boundary value $1$ from (3). Their signs agree with the signs of the matchings on the remaining list, since the edge joins adjacent positions. The resulting list has both positions deleted. In both cases the new list is exactly the padded list prescribed by (1), including when the predecessor is $0$. The empty Pfaffian and uniqueness in (1) prove the identity.

### Simple poles and their residues

We work over $\mathbb Q$ in the independent coordinates $s_i,d_i$. With $s_0=0$, the possible denominator factors in (3) are $t_{pq}=s_p+s_q$ for $0\le p<q\le L$. All are distinct irreducible linear forms. Expanding (3) gives a sum over decreasing paths of pairs, with $i+j$ strictly decreasing at each step. Each factor occurs at most once in each path denominator. Thus every entry has at most a simple pole at each factor, and $Z\Omega_{ij}$ is a polynomial over $\mathbb Q$.

For a fixed factor $t=t_{pq}$, use the field $E=\operatorname{Frac}(\mathbb Q[s,d]/(t))$. Let $B_{ij}$ be the image of $t\Omega_{ij}$ in $E$. This is well-defined by the simple-pole bound. Extend $B$ by skew symmetry. The diagonal boundary value $1$ in (3) contributes zero after multiplication by $t$ and reduction. Hence
$$
 (s_i+s_j) B_{ij}=d_i B_{i-1,j}+d_j B_{i,j-1}\qquad(i<j), \tag{4}
$$
interpreting $B_{ii}=0$ and omitting the $i=0$ term. Here and below the coefficients in (4) are their images in $E$. Except at $(p,q)$, the coefficient $s_i+s_j$ is nonzero. Any two solutions of (4) with the same entry at $(p,q)$ agree by induction on $i+j$.

Let $A$ act on vectors with coordinates $0,\ldots,L$ by $(Af)_0=0$, $(Af)_i=d_i f_{i-1}-s_i f_i$ for $i>0$. For two vectors let $(f\wedge g)_{ij}=f_i g_j-g_i f_j$. The difference of the two sides of (4), with right minus left, is the upper-triangular entry of $Af\wedge g+f\wedge Ag$ for the matrix $f\wedge g$.

**Pair factor ($1\le p<q$).** For $r=p,q$, take $f^{(r)}_i=0$ for $i<r$, $f^{(r)}_r=1$, and $f^{(r)}_i=d_i f^{(r)}_{i-1}/(s_i-s_r)$ for $i>r$. The denominators are nonzero in $E$, since none of these differences is a multiple of $s_p+s_q$ over $\mathbb Q$. We have $Af^{(r)}=-s_r f^{(r)}$, so $f^{(p)}\wedge f^{(q)}$ solves (4) and has entry $1$ at $(p,q)$. It follows that $B=B_{pq}(f^{(p)}\wedge f^{(q)})$.

To show $B_{pq}\ne 0$, evaluate the numerator on the right of (3) at $(p,q)$ after specializing $d_p=0$. This specialization is valid since entry denominators depend only on $s$ and predecessor entries in (3) have no $t_{pq}$ in their path denominators. With $d_p=0$, (3) gives $\Omega_{p,j}=\prod_{r=p+1}^{j}d_r/(s_p+s_r)$ for $p<j<q$, and the starting boundary value is $1$. After reduction the numerator is therefore
$$
d_q\,\prod_{r=p+1}^{q-1}\frac{d_r}{s_p+s_r}\ne 0 .
$$

**Singleton factor ($p=0,q=k$).** We have
$$
 c:=B_{0k}=\frac{\prod_{i=1}^k d_i}{\prod_{i=1}^{k-1} s_i}\ne 0 .
$$
Define $f_i=0$ for $i<k$, $f_k=1$, and $f_i=d_i f_{i-1}/s_i$ for $i>k$. Then $Af=0$ since $s_k=0$ in $E$. Take $g_0=1$, $g_i=d_i g_{i-1}/s_i$ for $0<i<k$, $g_k=0$, and $g_i=(d_i g_{i-1}-c f_i)/s_i$ for $i>k$. These equations give $Ag=c f$, including at $i=k$ by the formula for $c$. Thus $g\wedge f$ solves (4) and has entry $1$ at $(0,k)$. Uniqueness gives $B=c(g\wedge f)$.

In both cases $B$ has rank exactly two. Its image is contained in the span of the two wedge vectors, and its nonzero skew entry gives a nonsingular $2\times2$ principal submatrix.

### Minimality and integer coefficients

Fix a factor $t$ and work in the localization of $\mathbb Q[s,d]$ at $(t)$. Lift the wedge representation $B=u\wedge v$ from the residue field to this localization by lifting each coordinate. Then $\Omega=t^{-1}(\widetilde u\wedge\widetilde v)+D$, with $D$ regular at $t$. Over the fraction field, associate to a skew matrix the two-form $\sum_{i<j}\Omega_{ij}e_i\wedge e_j$. On a principal sublist of size $2m$, the $m$-th exterior power of this two-form divided by $m!$ has top coefficient the Pfaffian, by the matching expansion. The two-form from $\widetilde u\wedge\widetilde v$ is decomposable and its square is zero. In the exterior power there are only terms with zero or one copy of this pole part. Every Pfaffian thus has at most a simple pole at $t$. By (3) and the matching expansion no other factors can occur. Equations (1) and (2) give $ZW(S),Zv_L(\eta)\in\mathbb Q[\alpha,\beta]$, using the invertible rational change from $(s,d)$.

To obtain coefficients in $\mathbb Z$, write $P(S)=\mathbb E[\prod_{i\in S}\eta_i]$, with $P(\varnothing)=1$, and let $D_0$ be the multiplicative set generated by $s(S)=\sum_{i\in S}s_i$ for all nonempty $S\subseteq[L]$. The generator acting on the single coordinate $\eta_i$ gives $\beta_i+d_i\eta_{i-1}-s_i\eta_i$, as inspection of the four possible adjacent states shows. In the product for $P(S)$, only the $i$-th factor changes when $i$ flips. For nonempty $S$ stationarity gives
$$
s(S)P(S)=\sum_{i\in S}\beta_i P(S\setminus\{i\})+
  \sum_{\substack{i\in S\\i>1}}d_i P((S\setminus\{i\})\cup\{i-1\}).
$$
Here repeated factors collapse by $\eta_j^2=\eta_j$. The smaller-index-sum property again holds. Thus all $P(S)$ lie in $D_0^{-1}R$. Each $v_L(\eta)$ is also in this localization by expanding the configuration indicator $\prod_{i:\eta_i=1}X_i\prod_{i:\eta_i=0}(1-X_i)$, where $X$ denotes the random configuration.

Each $s(S)$ is primitive in $R$, so every element of $D_0$ is primitive by Gauss’s lemma. If $P\in\mathbb Q[\alpha,\beta]$ has least positive clearing integer $n$, then for every prime $\ell\mid n$ the reduction of $nP$ modulo $\ell$ is nonzero. If $HP\in R$ for $H\in D_0$, then $H(nP)\equiv 0\pmod\ell$. This contradicts the fact that both factors are nonzero in the polynomial domain over $\mathbb F_\ell$. Consequently $D_0^{-1}R\cap\mathbb Q[\alpha,\beta]=R$. Apply this to $Zv_L(\eta)$. In particular (2) gives coefficientwise divisibility of $Z$ times the inverse character sum by $2^L$ in $R$.

Finally, the moment $\Omega_{0k}=W(\{k\})$ has a pole at $s_k$, and $\Omega_{pq}=W(\{p,q\})$ for $p>0$ has a pole at $s_p+s_q$ by the nonzero residues in Section 3. A spin moment is an integral signed sum of the $v_L(\eta)$, so a pole requires that some probability have that factor in its denominator. All factors of $Z$ are therefore required. The sum of the integral weights $Zv_L(\eta)$ equals $Z$. Each common prime divisor of the weights would divide $Z$, and no factor of $Z$ divides all weights. The tuple is primitive. This proves Theorem 1.

## Verification

Machine-reviewed only. Two independent mathematical audits include a cross-family review by Gemini 4 Neon and exact rational generator comparisons through length 6. The supplied symbolic replay checks all integer weights through length 5 and all 15 residues at length 5. Lean 4.33.1 checks seven lemmas on residue recurrences and exterior algebra. Human specialist review and full formalization of stationarity, localization and primitivity remain pending.

Mathlib: [leanprover-community/mathlib4](https://github.com/leanprover-community/mathlib4), Apache-2.0.

## Credits and license

OpenAI Codex (GPT-6) developed the derivation, implementation, Lean lemmas and exposition. A separate Codex session audited the written proof and recomputed exact checks. Gemini 4 Neon performed an independent cross-family mathematical audit and clean-room exact checks. The author takes responsibility for the content as published.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); code [Apache-2.0](LICENSE-APACHE-2.0.txt).
