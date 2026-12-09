# Signed-coordinate formulas and sharp sign support for all Type B Temperley–Lieb qKZ truncations

## 2. Statement

Use the source's bracket $[u]=(q^u-q^{-u})/(q-q^{-1})$. Let $N$ be a positive integer and $1\le k\le n=\lfloor(N+1)/2\rfloor$. Define
$$
 r=n-k+1,\qquad m=N-r+1,\qquad
 D(x)=\prod_{1\le a<b\le N}[1+x_a-x_b].
$$
For $1\le a\le N$, let $\rho_a x$ change the sign of coordinate $a$. The arbitrary base ansatz $\psi_\Omega^B$ of Eq. (3.20) has the form $Df$, where
$$
 f(x)=\prod_{a<b}[\lambda+1+x_a+x_b]\,\xi^B(x_1+\lambda/2,\ldots,x_N+\lambda/2)
$$
and $\xi^B$ is symmetric and even in each argument. The formulas below apply to every symmetric $f$. All identities concern generic parameters on the common domain of the expressions, with extension at removable singularities. [De Gier and Pyatov, Eqs. (3.20) and (4.4)](https://intlpress.com/site/pub/files/_fulltext/journals/atmp/2010/0014/0003/ATMP-2010-0014-0003-a002.pdf#page=25)

Write
$$
 \theta(z)=\frac{[z+(\omega+\delta)/2][z+(\omega-\delta)/2]}{[2z][\omega+1]},
 \quad c(C)=\frac{[\lfloor C/2\rfloor][\omega+\lceil C/2\rceil]}{[C][\omega+1]},
 \quad B_a(x)=\prod_{b\ne a}\frac{[1-x_a-x_b]}{[1+x_a-x_b]}.
$$
For an integer $0\le l\le N$, define
$$
 V_l(a;x)=\prod_{1\le b\le l,\ b\ne a}\frac{[x_b-x_a-1]}{[x_b-x_a]}\quad(1\le a\le l),
 \qquad V_l(a;x)=0\quad(a>l).
$$
For $C\ge l\ge1$, put $t=C-l+1$ and define the operator on functions
$$
 (L_{l,C}g)(x)=\sum_{a=1}^l\left(V_l(a;x)-\frac{[t-1]}{[t]}V_{l-1}(a;x)\right)
 \left((\theta(x_a)-c(C))g(x)-\theta(x_a)B_a(x)g(\rho_a x)\right).
 \tag{1}
$$

**Theorem 1.** Put $l_s=m-s$ and $C_s=N-2s$ for $0\le s<r$. The Type B truncation of de Gier and Pyatov satisfies
$$
 H_k^B(D f)=D L_{l_{r-1},C_{r-1}}\cdots L_{l_0,C_0} f.
 \tag{2}
$$
For each row, $L_{l,C}$ sends functions symmetric in the first $l$ variables to functions symmetric in the first $l-1$. Consequently there are explicit meromorphic coefficients $A_S(x)$ such that
$$
 H_k^B(Df)(x)=D(x)\sum_{S\subseteq\{1,\ldots,m\},\ |S|\le r} A_S(x)f(\rho_S x),
 \tag{3}
$$
where $\rho_S$ changes the signs in $S$. For every subset $S$ of size $r$, the coefficient $A_S$ is generically nonzero. Even on the source's ansatz, a signed-coordinate formula of the form (3) must include these subsets.

Here is the gauge form of each row. Let $\pi_0g(x)=g(\rho_1 x)$ and let $\sigma_a$ evaluate a function on the list obtained by moving coordinate $a$ to the front and keeping the order of the other coordinates. Set
$$
 Q_j=\sum_{a=1}^j(-1)^{a-1}\sigma_a(1-\pi_0),\qquad
 F_J=\prod_{a<b,\ a,b\in J}\frac{[1+x_a-x_b]}{[x_a-x_b]},\quad
 \Theta_J=\prod_{a\in J}\theta(x_a).
$$
Define $E_0=0$ and, for $j\ge1$,
$$
 E_j\psi=\Theta_{[1,j]}F_{[1,j]} Q_j\big((\Theta_{[2,j]}F_{[2,j]})^{-1}\psi\big).
$$
On $Dg$ with $g$ symmetric in the first $l$ variables, row $(l,C)$ also equals
$$
 E_l-\frac{[t-1]}{[t]} E_{l-1}-\frac{[C]}{[t]}c(C)\,1.
 \tag{4}
$$
The permutations in $Q_j$ and their coefficients are parameter-free. At $k=n$, there is one row with $l=C=N$ and $t=1$. Then Eq. (4) gives the gauge and the scalar of Conjecture 4.2, using its alternating coset representative form for the permutation operator on the source ansatz. [De Gier and Pyatov, Conjecture 4.2, p. 828](https://intlpress.com/site/pub/files/_fulltext/journals/atmp/2010/0014/0003/ATMP-2010-0014-0003-a002.pdf#page=34)

## 3. Geometry and row coefficients

The valley of the source trapezoid is at $v=2k-(N\bmod 2)-1=N-2r+1$. A tile at horizontal position $i$ and bottom height $y$ satisfies
$$
 |i-v|-1\le y,\qquad y+2\le N-i,\qquad y\equiv N-i\pmod 2 .
$$
The index $i=0$ is allowed and gives a half-tile. The source content recurrence gives $u=y+2$. Indeed, the bottom tile at the valley has $y=-1$ and content one. From every higher tile a predecessor at height $y-1$ exists, by moving toward the valley when $i\ne v$ and to an available neighbor when $i=v$. Every existing predecessor is at that same height. Now group the tiles by $C=y+2+i$. The possible values are $C=N-2s$ for $0\le s<r$. For each of these values, the lower height bound is equivalent to $0\le i\le(C+v-1)/2=l_s-1$. Thus row $s$ contains half-tile $C_s$ followed in action order by bulk tiles $(i,C_s-i)$ for $1\le i<l_s$. Any pair of tiles in different rows with indices differing by at most one has strictly greater content in the earlier row. The row order therefore differs from decreasing content only through commuting factors. Products act from right to left. [De Gier and Pyatov, Eq. (4.1), §4.2.1 and Fig. 7](https://arxiv.org/pdf/0710.5362v1#page=25)



For the proof of the row formula put $R(d)=[d-1]/[d]$ and $U(d,u)=[d+u]/([d][u])$. Conjugate the bulk tile $h_i(u)$ by $D$. With $d=x_i-x_{i+1}$, the conjugated tile $T_i(u)=D^{-1}h_i(u)D$ is
$$
 T_i(u)=U(d,u)+R(d)\pi_i,
$$
where $\pi_i$ swaps the two coordinates. In particular $T_i(-1)=R(d)(\pi_i-1)$. The boundary tile becomes
$$
 D^{-1}\bar h_0(C)D=(\theta(x_1)-c(C))-\theta(x_1)B_1(x)\pi_0.
$$
These identities follow by dividing the reflected $D$ by $D$. For a bulk exchange the only surviving ratio is $[1-d]/[1+d]$. For the boundary reflection all pairs involving $x_1$ contribute. [De Gier and Pyatov, Eqs. (3.8), (3.12) and (4.4)](https://arxiv.org/pdf/0710.5362v1#page=24)

Let $J=T_{l-1}(C-l+1)\cdots T_1(C-1)$, with the empty product for $l=1$. Suppose $G$ is symmetric in coordinates $2,\ldots,l$. Then $JG$ is symmetric in coordinates $1,\ldots,l-1$. To prove it, for $1\le i\le l-2$ move $T_i(-1)$ past all factors of $J$ with index at least $i+2$. The next two factors give
$$
 T_i(-1)T_{i+1}(C-i-1)T_i(C-i)
 =T_{i+1}(C-i)T_i(C-i-1)T_{i+1}(-1).
$$
The last factor commutes through all remaining factors, whose indices are at most $i-1$, and kills $G$. This uses the bulk Yang–Baxter equation with the displayed arguments. [De Gier and Pyatov, Eqs. (2.9)–(2.11)](https://arxiv.org/pdf/0710.5362v1#page=6)

Expand $JG$ on the orbit of a point with distinct coordinates. Permutations with the same coordinate in first position give the same value of $G$. The coefficient of the value with $x_l$ first comes from taking the swap at every index, so it is $V_l(l;x)$. For $l\ge2$, the coefficient of the value with $x_{l-1}$ first comes from the diagonal at index $l-1$ followed by all remaining swaps. It is
$$
 U(x_{l-1}-x_l,t)\prod_{b<l-1}R(x_b-x_{l-1}).
$$
Symmetry in the first $l-1$ coordinates transports this formula to every $a<l$. Coefficients can be compared separately since $G(x)=P(x_1)$, with $P$ a polynomial, interpolates arbitrary values on these $l$ choices. Finally, $U(d,t)=R(-d)-[t-1]/[t]$, by the bracket identity $[d+t]=[t][d+1]-[t-1][d]$. The coefficient for each $a$ is therefore $V_l(a;x)-([t-1]/[t])V_{l-1}(a;x)$.

Apply the coefficient formula to $G=D^{-1}\bar h_0(C)Dg$. When $g$ is symmetric in the first $l$ coordinates, $G$ is symmetric in positions $2,\ldots,l$. Its value with $x_a$ moved to the front is exactly the second parenthesis of (1). Thus the row equals $D L_{l,C} D^{-1}$ on that domain and the output has the required symmetry after dividing by $D$. Composing in row order proves (2).

For (4), evaluate the term $(-1)^{a-1}\sigma_a$ in $E_j(Dg)$ and divide by $D$. The sign cancels the alternating Vandermonde sign for moving coordinate $a$ to the front among the first $j$ coordinates. The uncancelled pair ratios are $V_j(a;x)$ and the uncancelled boundary factor is $\theta(x_a)$. Its reflected term has the same factors times $B_a$. Hence $D^{-1}E_j(Dg)$ is the sum with weights $V_j(a;x)$ and with $c(C)$ omitted from (1). A bulk tile on a symmetric input after conjugation acts by $[u+1]/[u]$. Thus $J$ acts on $g$ by $\prod_{i=1}^{l-1}[C-i+1]/[C-i]=[C]/[t]$, giving the scalar in (4). The signed shuffles in $Q_j$ are the singleton rectangle representatives of de Gier and Pyatov's Proposition 4.5, with the boundary factor $1-\pi_0$ on the right. [De Gier and Pyatov, Proposition 4.5](https://intlpress.com/site/pub/files/_fulltext/journals/atmp/2010/0014/0003/ATMP-2010-0014-0003-a002.pdf#page=33)

## 4. Sharp sign bound

Write each row (1) as $d_s(x)+\sum_{a\le l_s}b_{s,a}(x)\rho_a$, with $d_s$ the coefficient of the identity. Starting with $A^{(0)}_\varnothing=1$ and zero otherwise, the exact coefficient recurrence is
$$
 A^{(s+1)}_S(x)=d_s(x)A^{(s)}_S(x)+
 \sum_{a\le l_s} b_{s,a}(x) A^{(s)}_{S\mathbin{\triangle}\{a\}}(\rho_a x).
$$
Here $\triangle$ is symmetric difference and $A_S=A^{(r)}_S$. Only the first $m$ coordinates can change sign. There are at most $\sum_{j=0}^r\binom mj$ evaluations of the input function after collecting identical sign choices.

Take real $q>1$, real $\omega>-1$, and large positive coordinates far enough apart that all differences between their signed values have magnitude greater than $N+1$. For a term with $r$ distinct flips each row must flip one coordinate, and each coordinate is still positive when it is flipped. At every such point the weight of the row is positive. For $a=l$ it is a product of positive factors $R(d)$, and for $a<l$ it is $U(x_a-x_l,t)$ times a product of positive factors $R(d)$. Choose the coordinates large enough that $\theta(x_a)>0$ at the flip. The sign of $B_a$ is $(-1)^{\#\{b:x_b^{\mathrm{abs}}<x_a\}}$, where $x_b^{\mathrm{abs}}$ is the absolute value of coordinate $b$. Indeed the numerator and denominator for a larger absolute coordinate have the same sign, regardless of earlier flips, and those for a smaller absolute coordinate have opposite signs. Hence all terms that flip the same $r$ coordinates have the same nonzero sign.

If $S=\{a_1<\cdots<a_r\}$, then $a_i\le m-r+i$. In the order of evaluation of the row product, the prefix lengths are $m-r+1,\ldots,m$. Choosing $a_i$ in that order is an admissible term. This proves generic nonvanishing. To see the necessity of the maximal subsets on the source ansatz, the coordinates can be chosen with distinct subset sums. For nonzero generic $\lambda$, the scalar $\sum_b((\rho_S x)_b+\lambda/2)^2$ is distinct on the sign orbit. Polynomial interpolation of $\xi^B$ as a polynomial of this scalar gives independent values, since the prefactor $\prod_{a<b}[\lambda+1+x_a+x_b]$ is generically nonzero there. This interpolation respects every symmetry of Eq. (3.20).

## Verification

The argument is symbolic. Independent AI review and exact rational and finite-field checks corroborate the proof. Human specialist review and Lean kernel verification are pending. [Replay instructions](REPLAY.md)

OpenAI Codex (GPT-6) developed the proof, checker and draft on 9 December 2026. A separate OpenAI Codex (GPT-6) session reviewed the argument and wrote an independent checker. The author takes responsibility for the content as published.
