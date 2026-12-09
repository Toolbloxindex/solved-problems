# Proof

Two parties observe independent repetitions of a pair $(S,Y)$ from a finite source. A passive eavesdropper sees the corresponding observations $Z$ and the authenticated public transcript. The two-way secret-key rate $S_\leftrightarrow(S;Y\Vert Z)$ is the supremum of achievable secret bits per sample. Parties may use arbitrarily many interactive rounds. [Gohari, Günlü and Kramer, Section I, equations (1)–(3)](https://arxiv.org/pdf/1709.05174v7#page=1)
 
Bertschinger, Rauh, Olbrich, Jost and Ay define the unique information $UI(S;Y\setminus Z)$ as the minimum of $I_Q(S;Y\mid Z)$ over laws $Q$ with the original $SY$ and $SZ$ marginals. Rauh, Banerjee, Olbrich and Jost bounded this quantity by several converses and conjectured that it lower bounds the two-way rate. Banerjee restated the conjecture in 2025. All information quantities use base-two logarithms. [Bertschinger et al., Section 2](https://www.mdpi.com/1099-4300/16/4/2161) [Rauh et al., Definition 1, equations (6)–(7), Theorem 7, and Conjecture 8, p. 5](https://arxiv.org/pdf/1901.08007#page=5) [Banerjee, Section 5.5, Conjecture 1](https://www.mdpi.com/1099-4300/27/1/29)

Pauwels, Gisin and Renner used the less-noisy order to construct a source with zero secret-key rate and positive intrinsic information. For their Table 1, the honest/Eve marginal rows in units of $1/36$ are $(7,2,9)$ and $(2,7,9)$. The channel that outputs one with probabilities $(3/10,7/10,1/2)$ gives the honest/honest column $(8,10)$ in the same units. The marginal simulation criterion and symmetry therefore give zero unique information in both directions for that source. We use the less-noisy rate comparison with new sources and certify a strictly positive lower bound on fixed-marginal unique information. [Pauwels, Gisin and Renner, Theorem 1, Table 1 and Appendix C](https://arxiv.org/html/2607.25838v2) [Bertschinger et al., Lemma 6](https://www.mdpi.com/1099-4300/16/4/2161)

**Theorem 1.** There is a strictly positive rational law of $S,Y,Z$ on $\{0,1,2\}^3$ for which
$$
S_\leftrightarrow(S;Y\Vert Z)=0,\qquad
\min_{Q:Q_{SY}=P_{SY},\,Q_{SZ}=P_{SZ}} I_Q(S;Y\mid Z)>\frac{80}{10^8}\quad\text{bits per sample}.
$$
Moreover, if $Z_t$ equals $Z$ with probability $1-t$ and is replaced by an independent uniform trit with probability $t$, the same two bounds hold for each real $0\le t\le 1/1000$ with $Z_t$ in place of $Z$. The laws have full support throughout the interval, and distinct rational values of $t$ give distinct rational counterexamples. This refutes Conjecture 8.

**Theorem 2.** A strictly positive rational law of three ternary observations with zero two-way key rate and positive unique information can also be realized by two ternary-output observation channels from a common ternary latent variable, one for Eve and one for the conditionally separating auxiliary observation.

**Corollary 3.** There is a rational source on six symbols per observer with zero two-way key rate for which both directional unique informations exceed $40/10^8$ bits per sample. In particular, replacing the directional unique information by the minimum of the two directions still gives a false lower bound on the two-way rate.

The proof specifies the law as a product mixture and a signed matrix acting on the auxiliary channel. The output law is positive. We verify a sign condition on two-variable Hessians over a polygon, then apply the less-noisy rate comparison. We certify the lower bound on unique information by a linear payoff and a feasible entropy dual.

## The source and its zero key rate

Let $J$ be a trit. The prior $P_J$ is $p/100$, and the row-stochastic channels $P_{S|J}$ and $P_{Y|J}$ are respectively $A/100$ and $B/100$, where
$$
\begin{gathered}
p=(56,32,12),\qquad A=\begin{pmatrix}65&26&9\\50&31&19\\66&24&10\end{pmatrix},\qquad
B=\begin{pmatrix}71&5&24\\20&70&10\\68&8&24\end{pmatrix},\\
M=\begin{pmatrix}119&-7&-12\\-5&105&0\\8&26&66\end{pmatrix}.
\end{gathered}
$$
Choose $S,Y$ independently conditional on $J$. For $a,b\in\{0,1,2\}$ put $c_{3a+b,j}=p_j A_{ja} B_{jb}$ and $r_i=c_i M$. Use
$$
 P(S=a,Y=b,Z=k)=\frac{r_{3a+b,k}}{100^4}.
$$
Each of the 27 entries is positive and the numerators sum to $100^4$. To see the normalization, the rows of $M$ sum to 100 and $\sum_{i,j} c_{i,j}=100^3$. For positivity, one can directly multiply the nine rows $c_i$ by $M$. The conditional row of $J$ at $i=(a,b)$ is $q_i=c_i/\sum_j c_{i,j}$, and the conditional row of $Z$ is $q_i M/100$. Only the two channels from the pair to the two observers are needed, so they can be coupled independently given the pair.

Let $N=2997M+100\mathbf{1}\mathbf{1}^{\mathsf T}$, where $\mathbf{1}$ is the three-entry column of ones. The actual observation after uniform replacement at $t=1/1000$ has conditional row $q_i N/300000$. We show that this channel from the honest pair is less noisy than the channel to $J$. The inequality then holds for all the $Z_t$ in the theorem. Indeed, applying independent uniform replacement with probability $(1/1000-t)/(1-t)$ to $Z_t$ produces $Z_{1/1000}$, and data processing gives the inequality in the required direction.

Write $W=N/300000$ and let $H$ be Shannon entropy in bits. Under any input law on $(S,Y)$, the output law of $J$ is some $q$ in the polygon $D=\operatorname{conv}\{q_0,\dots,q_8\}$. The output law of $Z_{1/1000}$ is $qW$. For a finite selector $U$, let $q_u$ be the conditional output law of $J$ given $U=u$, with mean $q$. Thus
$$
 I(U;J)-I(U;Z_{1/1000})
 = f(q)-\sum_u P(U=u) f(q_u),
 \qquad f(q)=H(q)-H(qW).
$$
Convexity of $f$ on $D$ proves the desired comparison. In the tangent coordinates $(q_0,q_1)$, with $q_2=1-q_0-q_1$ for a generic row $q$, write $d_k=(W_{0k}-W_{2k},W_{1k}-W_{2k})$. The Hessian times $\ln 2$ is
$$
 \sum_{k=0}^2\frac{d_k^{\mathsf T}d_k}{(qW)_k}
 -
 \frac{(1,0)^{\mathsf T}(1,0)}{q_0}
 -
 \frac{(0,1)^{\mathsf T}(0,1)}{q_1}
 -
 \frac{(1,1)^{\mathsf T}(1,1)}{q_2}.
$$
All denominators are positive on $D$. The exact computation in Appendix A certifies that this matrix is positive definite on $D$.

By the less-noisy rate comparison of Gohari, Günlü and Kramer, Proposition 1, replacing such an eavesdropper by $J$ can only increase the two-way key rate. The proposition applies to the two channels with the joint honest observation as input and compares them over every input law, as established above. It covers arbitrarily many rounds of authenticated public discussion. For the auxiliary source, the conditional mutual information converse gives $S_\leftrightarrow(S;Y\Vert J)\le I(S;Y\mid J)=0$, since the honest observations are independent conditional on $J$. The rate is nonnegative, so $S_\leftrightarrow(S;Y\Vert Z_t)=0$. [Gohari, Günlü and Kramer, Appendix A, Proposition 1, equations (193)–(198)](https://arxiv.org/pdf/1709.05174v7#page=33) [Rauh et al., equation (10)](https://arxiv.org/pdf/1901.08007#page=3)

## A positive lower bound on unique information

Write $P_{SZ}$ and $P_{SY}$ as joint mass matrices with the first observation indexing the rows. For the integer row vector $w=(3865711,-14005564,12460661)$, multiplication of the source counts gives
$$
 w P_{SZ}=(0,0,35028),\qquad w (P_{SY})_{:1}=-\frac{263907}{50}.
$$
Here column 1 is the middle column under zero-based indexing. For any row-stochastic matrix $K$, $w(P_{SZ}K)_{:1}\ge0$. This yields an entrywise $L^1$ lower bound on $P_{SY}-P_{SZ}K$. Indeed, the sum of absolute values of its middle column is at least $\delta=263907/700278200$, by the bound $\lvert wu\rvert\le \|w\|_\infty\sum_s|u_s|$. Each row of the difference sums to zero, so its entrywise $L^1$ norm is at least $2\delta$.

Fix $t$ in the theorem and any coupling $Q$ with the required $SY,SZ_t$ marginals. Let $Q^0(s,y,z_t)=P_{SZ_t}(s,z_t)Q(y\mid z_t)$, and let $G_t$ be the stochastic channel from $Z$ to $Z_t$. The $SY$ marginal of $Q^0$ is $P_{SZ}G_tQ_{Y|Z_t}$. The product $G_tQ_{Y|Z_t}$ is row-stochastic, so marginalization and the payoff bound give $\|Q-Q^0\|_1\ge 2\delta$. Consequently
$$
 I_Q(S;Y\mid Z_t)=D_2(Q\Vert Q^0)
 \ge \frac{\|Q-Q^0\|_1^2}{2\ln 2}
 \ge \frac{2\delta^2}{\ln 2}
 > \frac{28}{10^8}.
$$
The bound in Theorem 1 follows from the following feasible entropy dual. Put $D=\max_s|w_s|$ and set $r_{s,1}=1-w_s/(300D)$ and $r_{s,y}=1$ for $y\ne1$. These numbers are positive. For every $Q^0$ of the form above, the payoff calculation gives
$$
 E_{Q^0} r(S,Y)=1-\frac{w(P_{SZ}G_tQ_{Y|Z_t})_{:1}}{300D}\le1.
$$
Compare $Q$ to the probability measure with density $r/E_{Q^0}r$ relative to $Q^0$. Nonnegativity of relative entropy gives
$$
 D_2(Q\Vert Q^0)\ge E_Q\log_2 r-\log_2 E_{Q^0}r
 \ge \sum_s P_{SY}(s,1)\log_2\bigl(1-w_s/(300D)\bigr).
$$
The last expression exceeds $80/10^8$ by the directed rational evaluation in Appendix A. The bound is uniform in $Q$. The marginal law of $Z$ is $(33/50,41/125,3/250)$, so the marginal of $Z_t$ varies injectively with $t$.

## A ternary latent source and two positive directions

For Theorem 2, replace the prior and the three matrices in §2 by the following, all with scale 1000. The fourth matrix specifies the Eve channel $D/1000$ from the common latent trit $T$.
$$
\begin{gathered}
p=(567,318,115),\qquad A=\begin{pmatrix}594&311&95\\454&406&140\\568&324&108\end{pmatrix},
\quad B=\begin{pmatrix}746&71&183\\232&657&111\\760&75&165\end{pmatrix},\\
M=\begin{pmatrix}1177&-66&-111\\-87&1085&2\\136&177&687\end{pmatrix},
\qquad
D=\begin{pmatrix}991&6&3\\2&993&5\\718&216&66\end{pmatrix}.
\end{gathered}
$$
Keep the same product-mixture definition and use denominator $1000^4$ for the source law. The auxiliary channel from $T$ is the row-stochastic matrix $D M^{-1}$. Express each of the nine auxiliary conditional rows of the source as a barycentric combination of the three rows of $D M^{-1}$. The coefficients, whose minimum is $359547715/15557163573$, form the conditional channel from $(S,Y)$ to $T$. Multiplication by $D M^{-1}$ and $D/1000$ reproduces the auxiliary and Eve channels, respectively. All coefficients and output entries are strictly positive. Conditional independence given $J$ is built into the product mixture.

The integer checker verifies positive coefficients of both diagonal entries and the determinant of the denominator-cleared Fisher difference on the single triangle of the rows of $D M^{-1}$. It uses the uniform Eve perturbation at $t=1/1000$, so the comparison also holds before perturbation. Thus the channel to Eve is less noisy than the channel to $J$ on the entire latent input simplex, and therefore on the source pair. The key rate is zero by Proposition 1 as before. The unique solution of $P_{SZ}K=P_{SY}$ has entry $K_{2,1}=-58991749/891039000$. It follows that the marginal simulation does not exist. The fixed-marginal feasible set is compact and conditional mutual information is continuous. [Bertschinger et al., Lemma 6](https://www.mdpi.com/1099-4300/16/4/2161) A zero minimum would give a Markov coupling and hence a simulator. Therefore the minimum is strictly positive.

For Corollary 3, choose a fair independent public bit $F$. For $F=0$ use the three observations $(S,Y,Z)$ from Theorem 1 and for $F=1$ use $(Y,S,Z)$. Include the flag in every observation, so each party's alphabet consists of six ordered pairs. Define the auxiliary observation as $(F,J)$. Conditional on a flag, the less-noisy input comparison of §2 applies, since switching the honest party labels only permutes the input rows. The chain rule adds an identical $I(U;F)$ term to both sides, so the comparison holds for all input laws, including laws with arbitrary flag probabilities. The honest observations are independent given $(F,J)$, and the same converse proves a zero two-way key rate.

The two fixed marginals in the definition of unique information force all three flag coordinates to agree almost surely. The two fixed marginals in each flag block are exactly the original two marginals restricted to that block. Conversely, any two feasible within-block couplings combine with flag weights $1/2$ to give a feasible overall coupling. Conditional mutual information splits into the mean of the two within-block conditional mutual informations, because Eve's observation includes the flag. Thus the unique information in either direction is
$$
\frac12\bigl[UI(S;Y\setminus Z)+UI(Y;S\setminus Z)\bigr] > \frac{40}{10^8}.
$$
The inequality uses Theorem 1 and nonnegativity in the reverse direction. This proves Corollary 3.

## Verification

The following computation uses integer polynomial products. For $M$ set $d=100$, and for $N$ set $d=300000$. Denote the selected integer matrix by $L$. The six linear forms, evaluated at an unnormalized trit vector $v$, are
$$
 \ell(v)=(v_0,v_1,v_2,\,d(vL)_0,d(vL)_1,d(vL)_2).
$$
Use the first three directions $g_i=(1,0),(0,1),(-1,-1)$, followed by $g_{3+k}=(L_{0k}-L_{2k},L_{1k}-L_{2k})$. Signs $\sigma_i$ are minus for the first three terms and plus for the last three. The Hessian at $v/\sum_j v_j$, apart from a positive scalar, is $\sum_i \sigma_i g_i^{\mathsf T}g_i/\ell_i(v)$.

For the first source, order the extreme rows of $D$ by their indices $7,1,8,6,2,0,3$ around the boundary. All other rows are on the inward side of every directed edge. Triangulate by the diagonals from 7. On a triangle with row indices $(i,j,k)$, set $v=x c_i+y c_j+z c_k$ for $x,y,z\ge0$, at least one positive. Normalizing $v$ covers that triangle. For each of its six forms write $\ell_i=\alpha_i x+\beta_i y+\gamma_i z$. Multiply the Hessian by $\prod_i\ell_i$. Its three distinct entries are computed from
$$
 h_{ab}=\sum_i \sigma_i g_{i,a}g_{i,b}\prod_{m\ne i}\ell_m.
$$
Compute $h_{00}h_{11}-h_{01}^2$ by polynomial multiplication. The checker verifies the strictly positive coefficients in the table for each of the two integer matrices $M,N$.

| Indices | Positive terms of $h_{00}$ | Positive terms of $h_{11}$ | Positive terms of determinant |
| --- | ---: | ---: | ---: |
| $7,1,8$ | 21 | 21 | 66 |
| $7,8,6$ | 21 | 21 | 66 |
| $7,6,2$ | 21 | 21 | 66 |
| $7,2,0$ | 21 | 21 | 66 |
| $7,0,3$ | 21 | 21 | 66 |

The table includes every degree-5 monomial in each diagonal polynomial and every degree-10 monomial in the determinant. Thus every diagonal entry and the determinant are positive throughout each triangle, including its boundary. On the second witness it verifies the same counts $(21,21,66)$ on the single triangle, checking barycentric coordinates and non-simulation by Cramer's rule. The rational checker verifies these identities by elimination.

For the entropy dual, use the degree-six Taylor polynomial of $\ln(1+x)$ and subtract $|x|^7/[7(1-|x|)]$ to get a rational lower bound at each argument. Use ten terms of $2\operatorname{atanh}(1/3)$ and add the upper bound $2(1/3)^{21}/[21(1-1/9)]$ for its remaining terms to bound $\ln 2$ from above. The exact lower bound on the positive numerator, divided by this upper bound, exceeds $80/10^8$. The checker also verifies row positivity, hull edge tests, the payoff identities and the Pinsker floor.

For the latent source use the same formulas with the integer matrix $2997M+1000\mathbf{1}\mathbf{1}^{\mathsf T}$ and scale $3000000$. As its three rays use the rows of $DM^{-1}$ after multiplying each by the least common multiple of its denominators. For that triangle the three coefficient counts are $21,21,66$ as above. The check of non-simulation includes the nonzero determinant of $P_{SZ}$. The closed forms and integer inputs above determine the certificate without numerical optimization.

A separate verifier checks the sign by an affine matrix test. For a law $q$, let $C(q)=\operatorname{diag}(q_{0:2})-q_{0:2}q_{0:2}^{\mathsf T}$, where $q_{0:2}$ is the column of its first two probabilities. Write the first two coordinates of $r=qW$ as $Lq_{0:2}+b$. The Hessian times $\ln 2$ is $L^{\mathsf T}C(r)^{-1}L-C(q)^{-1}$. The exact inputs give invertible $L$, so inverse order for positive definite matrices makes the sign equivalent to $LC(q)L^{\mathsf T}-C(r)\succ0$. With $u_j$ the first two entries of row $j$ of $W$ as a column, this matrix equals $\sum_j q_j(u_j u_j^{\mathsf T}-\operatorname{diag}(u_j))$. Check the leading diagonal entry and determinant at the nine base generators and the three latent generators. Both are positive at both endpoints. The verifier also evaluates the directed entropy bound by using $x-x^2/2-|x|^3/[3(1-|x|)]$ and $\ln 2<6932/10000$. It gives a strict floor above $80/10^8$ by exact comparison.

The checks use Python 3.14.4 standard-library integers and fractions. The rational checker verifies the base Hessian through pairwise signed rank-one minors and checks non-simulation by exact elimination. The independent program transcribes both source specifications directly and uses the affine test above. On an Intel Core i5-10400 at 2.90 GHz, each replay took under one second. The archive has JSON certificates and a SHA-256 manifest. The finite computations were reproduced independently. The interactive rate reduction and the rest of the written proof received independent AI review. Human specialist review and Lean formalization remain pending.

Run from the extracted replay archive.

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -I -B code/check_integer.py
nice -n 10 python3 -E -s -B code/certify.py data/candidate-100.json
nice -n 10 python3 -E -s -B code/certify_latent.py
nice -n 10 python3 -I -B code/redteam_1.py
```

