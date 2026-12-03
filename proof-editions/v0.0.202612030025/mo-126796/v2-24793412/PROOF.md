# Exact solution formulas for the seven-term downward lattice recurrence

## Source and exact scope

The MathOverflow problem *Master theorem for probabilistically inspired recurrences* asks about a broader class of recurrences. The Lean statement, credited to @strickvl, treats the three-coordinate, seven-term recurrence and reads the final predecessor as $(i-1,j-1,k-1)$, completing the list of moves that subtract one from each coordinate in a nonempty subset. The formal result gives exact solution formulas for this recurrence and two conclusions about affine bounds. [MathOverflow problem](https://mathoverflow.net/questions/126796)

Let $S=\{0,1,2,\ldots\}^3$, with coordinatewise order and addition. Subtract coordinatewise, truncating at zero. Write $H(s)=s_1+s_2+s_3$. A point is interior if all three coordinates are positive. All other points are boundary points. Use a single function $b:S\to\mathbb R$ for boundary values, so that points common to multiple coordinate planes have one assigned value.

The move set is $M=\{x,y,z,xy,xz,yz,xyz\}$. The step $e_m$ has a one in each coordinate named by $m$ and a zero elsewhere. For weights $p:S\times M\to\mathbb R$, a solution with boundary data $b$ is a function $f:S\to\mathbb R$ satisfying
$$
f(s)=b(s)\quad(s\text{ on the boundary}),\qquad
f(s)=\sum_{m\in M}p(s,m)f(s-e_m)\quad(s\text{ interior}).
$$

For a word $w$ of moves, start at $s$ and follow the moves in order. At an interior state $t$, move to $t-e_m$ with factor $p(t,m)$. At a boundary state, stay there with factor $1$ for $m=x$ and factor $0$ for every other move. Write $E_s(w)$ for the endpoint and $W_{p,s}(w)$ for the product of factors. The empty word has endpoint $s$ and weight $1$. Set
$$
\mathcal{E}(s)=\{E_s(w):w\in M^{H(s)}\},\qquad
K_p(s,z)=\sum_{\substack{w\in M^{H(s)}\\ E_s(w)=z}} W_{p,s}(w).
$$
The endpoint set uses all words, including those of weight zero.

For $s\in S$, let $C_s=\{u\in S:(1,1,1)\le u\le s\}$. On this finite index set define the matrix $A_{s,p}$ and vector $B_{s,p,b}$ by
$$
(A_{s,p})_{u,v}=\sum_{\substack{m\in M\\u-e_m=v}}p(u,m),
\qquad
(B_{s,p,b})_u=\sum_{\substack{m\in M\\u-e_m\text{ on the boundary}}}p(u,m)b(u-e_m).
$$

For weights independent of position, write $q:M\to\mathbb R$. In the real polynomial algebra with monomials $X^d=X_1^{d_1}X_2^{d_2}X_3^{d_3}$ for $d\in S$, define
$$
P_q=\sum_{m\in M}q(m)X^{e_m},\qquad
G_q(d)=\sum_{j=0}^{H(d)}[X^d]P_q^j.
$$
Define $L_{q,b}(t)$ to be zero on the boundary and $\sum_{m\in M,\ t-e_m\text{ on the boundary}} q(m)b(t-e_m)$ in the interior. For a move-count function $k:M\to\{0,1,2,\ldots\}$, let $D(k)=\sum_{m\in M}k(m)e_m$.

Finally, for $c\in\mathbb R$ and $a\in\mathbb R^3$, write $F_{c,a}(s)=c+\sum_{i=1}^3a_i s_i$, using the natural coordinates as real numbers. For interior $t$, the corners of $C_t$ have coordinate $i$ equal to $1$ or $t_i$, including the case $t_i=1$.

**Theorem.** For the recurrence and conventions above, the following statements hold.

1. For every $p:S\times M\to\mathbb R$ and $b:S\to\mathbb R$, there is a unique solution, denoted by $f_{p,b}$.
2. For every such $p,b$, every solution $f$, and every $s\in S$, the solution satisfies
   $$
   f(s)=\sum_{w\in M^{H(s)}} W_{p,s}(w)b(E_s(w))
       =\sum_{z\in \mathcal{E}(s)}K_p(s,z)b(z),\qquad
   (f(u))_{u\in C_s}=(I-A_{s,p})^{-1}B_{s,p,b}.
   $$
3. Suppose that for every interior $t$ all $p(t,m)$ are nonnegative and $\sum_{m\in M}p(t,m)=1$. For every $s\in S$, one has $K_p(s,z)\ge 0$ for every $z\in S$, $\sum_{z\in \mathcal{E}(s)}K_p(s,z)=1$, and every $z\in \mathcal{E}(s)$ is on the boundary. For every $b:S\to\mathbb R$ taking values in $[0,1]$ on the boundary, $0\le f_{p,b}(s)\le 1$.
4. For every $q:M\to\mathbb R$ and $b,f:S\to\mathbb R$, if $f$ solves the recurrence with $p(t,m)=q(m)$, then for every interior $s$,
   $$
   f(s)=\sum_{d\le s}G_q(d)L_{q,b}(s-d).
   $$
5. For every $q:M\to\mathbb R$, integer $j\ge 0$, and $d\in S$,
   $$
   [X^d]P_q^j
   =\sum_{\substack{k:M\to\{0,1,2,\ldots\}\\
                     \sum_{m\in M}k(m)=j,\ D(k)=d}}
      \frac{j!}{\prod_{m\in M}k(m)!}\prod_{m\in M}q(m)^{k(m)}.
   $$
6. For every $c\in\mathbb R$ and $a\in\mathbb R^3$, if $0\le F_{c,a}(s)\le1$ at every interior $s$, then $a=(0,0,0)$.
7. For every interior $t\in S$, every $c\in\mathbb R$ and $a\in\mathbb R^3$, and every $l,h\in\mathbb R$, the inequalities $l\le F_{c,a}(s)\le h$ hold at every $s\in C_t$ if and only if they hold at every corner of $C_t$.

## Proof

### Height and the absorbing walk

Every retreat $s-e_m$ is coordinatewise at most $s$. Whenever $e_m\le s$, its height is $H(s)-H(e_m)$. In particular, at every interior $s$ each move fits and strictly decreases height. The proof machine-checks the move cases over $x,y,z,xy,xz,yz,xyz$. The height decrements when a move fits are $1,1,1,2,2,2,3$, respectively, so all seven give strict decrease.

Define $V_0(s)=b(s)$. For $n\ge0$, let $V_{n+1}$ equal $b$ on the boundary and set $V_{n+1}(s)=\sum_m p(s,m)V_n(s-e_m)$ in the interior. Induction on the first budget $n$ gives $V_n(s)=V_k(s)$ whenever $n,k\ge H(s)$. At boundary points all budgets give $b(s)$. An interior point has positive height, so both budgets are positive there. Each predecessor has height at most $H(s)-1$, hence both reduced budgets satisfy the induction hypothesis. The equality follows term by term. Taking $V_{H(s)}(s)$ now gives a solution, since for an interior $s$ the budget $H(s)-1$ at each predecessor can be replaced by that predecessor's height. For any solution $f$, induction on $n$ also gives $V_n(s)=f(s)$ whenever $n\ge H(s)$. On the boundary this uses the boundary equation, and in the interior the reduced budget satisfies the induction hypothesis at every predecessor and the resulting sum equals $f(s)$ by the recurrence. This proves uniqueness.

To expand $V_n$, induct on $n$ and sum $W_{p,s}(w)b(E_s(w))$ over words of length $n$. The unique empty word gives $b(s)$. Every word of length $n+1$ splits uniquely into its first move and a word of length $n$. At an interior point the contribution of the tail sum is therefore $V_n(s-e_m)$ multiplied by $p(s,m)$, by the induction hypothesis. At a boundary point only first move $x$ has nonzero factor, and its tail sum is $V_n(s)=b(s)$. The expansion thus holds for every budget. At budget $H(s)$ it gives the word formula. Partitioning the finite word set by endpoint and factoring out the common boundary value in each fiber gives the endpoint formula.

Every word of length at least $H(s)$ ends on the boundary. Indeed, while the point is interior, each move reduces the height by at least one, so after such a move the remaining word length is at least the new height. If the word runs out under this condition the height is zero, and if the boundary is reached earlier all subsequent moves leave the point fixed. This applies to every word defining $\mathcal{E}(s)$.

Under the nonnegativity hypothesis all factors are nonnegative. At interior points this is the hypothesis on $p$. At the boundary the two factor cases are $m=x$, giving $1$, and $m\ne x$, giving $0$. Both inequalities $0\le1$ and $0\le0$ are machine-checked. Products and the sums defining $K_p(s,z)$ are therefore nonnegative. For boundary data identically one, the constant function $1$ satisfies the recurrence, by the normalization hypothesis at each interior point. Its endpoint formula gives $\sum_{z\in \mathcal{E}(s)}K_p(s,z)=1$. For the stated general boundary data, each summand in the endpoint formula lies between $0$ and $K_p(s,z)$ since every endpoint is on the boundary. Summing proves the claimed bounds. With boundary values in $\{0,1\}$, the solution is the probability that the first boundary point is labelled one. Each history up to the first boundary hit has exactly one continuation to length $H(s)$ consisting only of the padding move $x$. This continuation has padding factor $1$, and all other continuations have weight zero.

### The finite matrix formula

Fix $s$ and abbreviate $A=A_{s,p}$, $B=B_{s,p,b}$. Each $u\in C_s$ is interior. If a predecessor $u-e_m$ is interior, it belongs to $C_s$ because it is coordinatewise at most $u$. Its contribution to the equation for $f(u)$ is counted in the column indexed by that predecessor. If the predecessor is on the boundary, it belongs to no column and contributes $p(u,m)b(u-e_m)$ to $B_u$. Thus the vector $v=(f(u))_{u\in C_s}$ satisfies $v=Av+B$.

An entry $A_{u,v'}$ can be nonzero only if $H(v')<H(u)$. For every $n\ge0$, $(A^n)_{u,v'}=0$ if $H(u)<H(v')+n$. For $n=0$, the strict inequality implies the indices differ, so the identity entry vanishes. For the induction step, expand $(A^{n+1})_{u,v'}=\sum_t A_{u,t}(A^n)_{t,v'}$. If $H(t)\ge H(u)$ then the first factor vanishes. If $H(t)<H(u)<H(v')+n+1$, then $H(t)<H(v')+n$ because heights are integers, and the second factor vanishes by induction. Since $H(u)\le H(s)$, this gives $A^{H(s)+1}=0$. It also applies when the box is empty, with no entries to check.

The proof uses the ring fact that $I-A$ is a unit when $A$ is nilpotent. Here the finite geometric sum from $A^0$ through $A^{H(s)}$ is a two-sided inverse by telescoping. The matrix results used in Lean identify invertibility of a square matrix with its determinant being a unit and give the left inverse identity for Lean's matrix inverse under that determinant hypothesis. They apply to the real matrix on the finite index set $C_s$, with the unit just established. Applying the inverse to $(I-A)v=B$ proves the formula.

### Constant weights and the displacement sum

First expand $P_q^j$ by the finite multinomial theorem for the commutative polynomial algebra. The terms are indexed by nonnegative counts $k(m)$ with sum $j$. Their multinomial coefficient is $j!/\prod_m k(m)!$, and the product of the chosen powers of $q(m)X^{e_m}$ is $\prod_m q(m)^{k(m)}$ times $X^{D(k)}$. This uses the monomial multiplication rule $X^a X^d=X^{a+d}$, including $X^0=1$, and linearity of coefficient extraction. Taking the coefficient of $X^d$ gives part 5. Also,
$$
H(D(k))=\sum_{m\in M}k(m)H(e_m)\ge \sum_{m\in M}k(m).
$$
Consequently $[X^d]P_q^j=0$ for $j>H(d)$, since no count function with total $j$ has displacement $d$.

For a polynomial $Q$ and a function $g:S\to\mathbb R$, define
$$
T_Qg(s)=\sum_{d\le s}[X^d]Q\,g(s-d).
$$
The sum is linear in $Q$ and $T_1g(s)=g(s)$. For a scalar $r$ and exponent $a$, one has
$$
T_{rX^aQ}g(s)=
\begin{cases}
rT_Qg(s-a), & a\le s,\\
0, & a\nleq s.
\end{cases}
$$
To verify this identity, it suffices by additivity and finite support to check the zero polynomial and single monomials $Q=uX^d$. For zero both sides vanish. For a monomial the left side contributes $ru g(s-(a+d))$ precisely when $a+d\le s$. Coordinatewise this condition is equivalent to $a\le s$ and $d\le s-a$, and under it $s-(a+d)=(s-a)-d$. These conditions and the value are exactly those on the right. Applying the identity to each monomial of $P_q$ shows that $T_{P_q^{j+1}}g(s)$ is the sum of $q(m)T_{P_q^j}g(s-e_m)$ over moves with $e_m\le s$.

Extend the interior values of the solution by zero on the boundary to obtain $U:S\to\mathbb R$, and put $g=L_{q,b}$. Then for all $s$,
$$
U(s)=g(s)+\sum_{\substack{m\in M\\e_m\le s}}q(m)U(s-e_m).
$$
At interior points every move fits. The recurrence terms going to the boundary are exactly those in $g$, and the other terms are accounted for by $U$. At boundary points $U(s)=g(s)=0$, and every permitted predecessor is on the boundary because its coordinates are bounded by those of $s$.

For each $n>H(s)$ one has $U(s)=\sum_{0\le j<n}T_{P_q^j}g(s)$. Induct on $n$, with the case $n=0$ impossible. For budget $n+1$ the term with $j=0$ gives $g(s)$. In the remaining terms use the shift formula and exchange the finite sums over moves and powers. For each permitted move $H(s-e_m)<H(s)\le n$, so its sum over the first $n$ powers equals $U(s-e_m)$ by induction. The resulting expression is exactly the equation for $U(s)$.

For an interior $s$, take $n=H(s)+1$ so the left side is $f(s)$. Expanding $T$ and exchanging the two finite sums gives a coefficient sum through $H(s)$ for each $d\le s$. Since $H(d)\le H(s)$ and all coefficients of degree $d$ in powers beyond $H(d)$ vanish, that inner sum is $G_q(d)$. This gives part 4.

### Affine bounds

A real sequence $C+An$ indexed by $n\ge0$ can stay in $[0,1]$ only if $A=0$. If $A<0$, the Archimedean property of the reals gives a natural $n>C/(-A)$, yielding $C+An<0$ by multiplication by the positive number $-A$. If $A>0$, take a natural $n>(1-C)/A$, giving $C+An>1$. Apply this argument to the points $(n+1,1,1)$, $(1,n+1,1)$, and $(1,1,n+1)$. They are all interior. Each sequence has intercept $c+a_1+a_2+a_3$ and slope equal to the corresponding coordinate of $a$. Thus all three slopes vanish.

For an interior $t$, each corner of $C_t$ lies in $C_t$ because $1\le t_i$ for each coordinate. Conversely, for $s\in C_t$, choose coordinate endpoints $u_i,v_i$ so that $a_i u_i\le a_i s_i\le a_i v_i$. When $a_i\ge0$ take $u_i=1$ and $v_i=t_i$. When $a_i<0$ take $u_i=t_i$ and $v_i=1$, using reversal of the inequalities under multiplication by $a_i$. The points $u,v$ are corners and summing the coordinate inequalities gives $F_{c,a}(u)\le F_{c,a}(s)\le F_{c,a}(v)$. The corner bounds imply the bounds at $s$, proving the equivalence.

## Lean statements

- `OMA.S_mo_126796.main` states the seven conclusions above. Its second conjunct gives the matrix identity using Lean's matrix inverse, whose applicability follows from nilpotence. [Lean statement](statement.lean)
- `OMA.solution` proves the type of `OMA.S_mo_126796.main`. The supporting declarations below are in the namespace `OMA.Mo126796`. [Lean proof](proof.lean)
- `solution_existsUnique` gives existence and uniqueness for arbitrary real weights. `value_words` expands the budgeted recursion over words, `words_grouped` groups by endpoint, and `walk_probability` proves the mass and interval bounds for nonnegative normalized weights.
- `transition_pow_zero` gives the height constraint for matrix powers, `transition_nilpotent` proves nilpotence, and `matrix_recurrence` gives the inverse-matrix identity.
- `polynomial_multinomial` gives the coefficient formula with the displacement condition. `greenAction_iterate` solves the shifted recurrence as a finite sum of polynomial actions, and `green_formula` derives the displacement formula for the original solution.
- `affine_constant` proves the vanishing of the three slopes under the global bounds. `affine_corners` gives the equivalence of the box and corner bounds.
