# A free-group counterexample to bounded-error approximation of a word metric by scaled CAT($-1$) orbit distances

## Source and exact scope

Yellow Pig's MathOverflow problem asks whether a word metric on a group with a discrete, cocompact action on a CAT($-1$) space is always at bounded additive distance from a positively scaled CAT($-1$) orbit distance. It also asks for non-free groups where this holds for every finite generating set, with particular interest in closed surface groups. [Source problem](https://mathoverflow.net/questions/198779)

The Lean proposition is the statement from LeftToSolve's open-math-agents repository (commit 7f5e0bbdd1037c502ba75c1568f45719830447b6).

The universal claim is that for every group with a nonempty CAT($-1$) space carrying a properly discontinuous, cocompact isometric action, and every finite generating set of that group, one can find a cocompact isometric action on a CAT($-1$) space, a basepoint and a positive scale such that the scaled orbit distances differ from the word distances by strictly less than a single positive bound for all pairs of group elements.

For a finite generating set $S$, the word distance from $g$ to $h$ is the least length of a list from $S\cup S^{-1}$ with product $g^{-1}h$. The Lean CAT($-1$) predicate requires constant-speed geodesic segments and, for every $p,q,z,m$ with $d(p,m)=d(m,q)=d(p,q)/2$, the inequality

$$
2\cosh\bigl(d(p,q)/2\bigr)\cosh d(z,m)\le \cosh d(z,p)+\cosh d(z,q).
$$

The formula is an equality in the hyperbolic comparison triangle, so the usual CAT($-1$) triangle comparison implies the midpoint inequality. Cocompactness means compactness of the orbit quotient. Proper discontinuity means that for any two compact sets, only finitely many group elements translate the first to meet the second.

The counterexample refutes the universal claim and answers the source's general existence question in the negative. Its obstruction applies to every isometric output action, including a geometric action as in the source's parenthetical formulation. For $k>0$, multiplying a CAT($-k$) distance by $\sqrt{k}$ gives a CAT($-1$) distance, and the positive scale in the approximation absorbs this change. The non-free and closed-surface questions remain unresolved here.

**Counterexample.** Let $G=F(A,B)$ be the free group on $A,B$ and set $S=\{A,A^2,B\}$. Then $S$ generates $G$, and $G$ admits a properly discontinuous, cocompact isometric action on a nonempty CAT($-1$) space. For every metric space $(X,d_X)$ satisfying the geodesic and midpoint conditions above, every isometric $G$-action on $X$, every basepoint $x\in X$, and all real $a,C>0$, there exist $g,h\in G$ such that

$$
\bigl|d_S(g,h)-a\,d_X(gx,hx)\bigr|\ge C.
$$

## Proof

### The input action

The set $S$ contains the free generators, so it generates $G$. For the input action, use the vertex distance $d_0(g,h)=|g^{-1}h|_{\{A,B\}}$. The free-group normal form identifies each element with a unique reduced signed word. Multiplication concatenates and reduces by deletion of adjacent inverse letters, and inversion reverses the word and inverts its letters. These facts give the triangle inequality, symmetry, and separation for $d_0$. Left invariance follows from the definition.

If two reduced words share a prefix of maximal length $c$, the product of the inverse of the first word with the second cancels exactly that prefix. Thus $d_0(g,h)=|g|+|h|-2c(g,h)$, where $|g|$ is reduced length. Since $c(h,k)\ge\min(c(g,h),c(g,k))$, substitution gives the four-point inequality with first vertex $1$. Left translation gives the general inequality.

$$
d_0(p,q)+d_0(r,s)\le
\max\{d_0(p,r)+d_0(q,s),d_0(p,s)+d_0(q,r)\}.
\tag{1}
$$

The checked construction realizes the tree as functions $f:G\to\mathbb R$ such that $d_0(u,v)\le f(u)+f(v)$ for all vertices and, for each $u$, equality holds for some $v$. Call such a pair $u,v$ an equality pair for $f$. Taking $u=v$ in the sum inequality shows $f\ge0$. If $u,w$ is an equality pair, the triangle inequality through $v$ gives $f(u)\le d_0(u,v)+f(v)$. As a result,

$$
d_0(1,u)-f(1)\le f(u)\le d_0(1,u)+f(1).
$$

The distance between functions is $d(f,h)=\sup_u|f(u)-h(u)|$. This supremum is finite by the displayed bounds and is a metric by the pointwise absolute-value inequalities. The vertex $u$ is represented by $v_u=d_0(u,\cdot)$, which satisfies the defining conditions by the triangle inequality and equality with the vertex $u$. The inequalities defining $f$ and its Lipschitz bound give $d(f,v_u)\le f(u)$, with equality by evaluation at $u$.

For an equality pair $u,v$ of $f$, the following formulas let us extend (1) to the function space.

$$
\begin{aligned}
f(w)&=\max\{d_0(u,w)-f(u),d_0(v,w)-f(v)\},\\
d(f,h)&=\max\{h(u)-f(u),h(v)-f(v)\}.
\end{aligned}
$$

In the first formula the defining sum inequalities give the lower bound. For the upper bound apply (1) to the pair $u,v$ and an equality pair $w,z$ of $f$. In either term of the maximum use $d_0(z,i)\le f(z)+f(i)$ at the vertex $i$ paired with $z$. For the second formula let $M_0$ denote the displayed maximum. The first formula and the sum inequalities for $h$ give $f(w)-h(w)\le M_0$. Choosing an equality partner $z$ of $w$ for $h$, the sum inequality for $f$ gives $h(w)-f(w)\le f(z)-h(z)\le M_0$. Evaluation at $u,v$ gives the opposite bound on the supremum. Now suppose (1) holds with any vertex in the first slot and fixed functions $h,r,s$ in the other slots. Apply it at $u$ and at $v$ and subtract $f(u)$ and $f(v)$ respectively. Taking the maximum of the two left sides gives $d(f,h)+d(r,s)$ by the second formula. Each adjusted right side is bounded by $\max\{d(f,r)+d(h,s),d(f,s)+d(h,r)\}$. The symmetries exchanging positions within a pair and exchanging the two pairs let us extend the inequality one slot at a time from vertices to arbitrary functions.

For $f,h$ at distance $L$ and $0\le t\le L$, define

$$
f_t(u)=\max\{f(u)-t,h(u)-(L-t)\}.
$$

The four-point inequality for $v_u,v_v,f,h$ gives $d_0(u,v)\le f_t(u)+f_t(v)$ by bounding both cross sums by $L+f_t(u)+f_t(v)$. If $f(u)-t$ attains the maximum at $u$, choose an equality partner $v$ for $f$ at $u$. The bound $|f(v)-h(v)|\le L$ gives $f_t(v)\le f(v)+t$, so the sum inequality is an equality. If the maximum is attained by $h(u)-(L-t)$, the same argument with its equality partner gives $f_t(v)\le h(v)+(L-t)$ and again equality. The pointwise bound on $|f-h|$ gives $d(f,f_t)\le t$ and $d(f_t,h)\le L-t$, so the endpoint distances are equalities by the triangle inequality. Each of the two functions of $t$ in the maximum is $1$-Lipschitz, giving $d(f_t,f_s)\le |t-s|$. The endpoint distances give the reverse inequality. The map $s\mapsto f_{sL}$ on $[0,1]$ gives the required constant-speed geodesic, including the constant segment when $L=0$. A point with prescribed endpoint distances $t,L-t$ must be $f_t$, since (1) on the endpoints and the two candidate points bounds their distance by zero. The geodesic four-point characterization of real trees identifies this space as a real tree, which is CAT($-1$) in the usual triangle-comparison sense.

To check the midpoint comparison, let $m$ be a midpoint of $p,q$, put $L=d(p,q)$, and write $U=d(z,p)\le V=d(z,q)$, interchanging endpoints if necessary. By (1), $d(z,m)\le V-L/2$. By the triangle inequalities, $|V-L|\le U$. Monotonicity of $\cosh$ on nonnegative arguments, evenness, and the addition formulas give

$$
2\cosh(L/2)\cosh d(z,m)
\le 2\cosh(L/2)\cosh(V-L/2)
=\cosh V+\cosh(V-L)\le\cosh V+\cosh U.
$$

The space is nonempty since it contains $v_1$. Left translation acts by $(gf)(u)=f(g^{-1}u)$. This preserves the sum and equality conditions by left invariance of $d_0$, is isometric by reindexing the supremum, and sends $v_u$ to $v_{gu}$. To see cocompactness, start with any equality pair $u,v$ for $f$. If its length is positive, let $u'$ be the first vertex toward $v$ in the reduced word for $u^{-1}v$. The first maximum formula gives

$$
f(u')=\max\{1-f(u),f(u)-1\}.
$$

If $f(u)\le1$, the edge $u,u'$ is an equality pair. Otherwise $u',v$ is a shorter equality pair, and iteration applies. If the pair has length zero then $f(u)=0$ and every neighboring vertex has value $1$ by the sum and Lipschitz inequalities. Thus $f$ lies on a unit edge by uniqueness at the prescribed endpoint distances. After reversing an edge labeled by an inverse letter if needed, every such edge is a translate of $[v_1,v_A]$ or $[v_1,v_B]$. The two segments are compact as continuous images of $[0,1]$. Their images under the continuous quotient map are compact and cover the quotient. For proper discontinuity, put $o=v_1$. If $p$ belongs to a compact set $K$ and $gp$ to a compact set $H$, then $d(o,go)\le d(o,gp)+d(o,p)$ is bounded by the sum of bounds for the distances of $H,K$ from $o$. Since $d(o,go)=|g|$, any such $g$ has bounded reduced length. There are only finitely many reduced words of bounded length over the four signed letters, which proves proper discontinuity.

### Word distances on positive words

For a list of unsigned letters $A,B$, let $c_0$ count the $B$ letters plus the sum of $\lceil r/2\rceil$ over its runs of $r$ consecutive $A$ letters. The checked recursion uses two states. In state $0$, reading an $A$ pays one and enters state $1$. In state $1$, reading an $A$ pays zero and returns to state $0$. Reading $B$ in either state pays one and resets to state $0$. Starting in state $s$ gives cost $c_s$, with zero cost for the empty list.

The recursion gives $c_1(v)\le c_0(v)\le c_1(v)+1$ by induction. An initial $B$ makes the costs equal, and for an initial $A$ the difference is one minus the difference on the tail. These inequalities imply that prepending a letter cannot decrease either cost. To see that passing to a sublist cannot increase the cost, induct on the deletion steps. For a common initial letter, the two lists pay the same amount and move to the same state. For a skipped letter, use the prepending inequality. Scanning $uv$ scans $v$ in the state left by $u$, so

$$
c_0(u)+c_0(v)-1\le c_0(uv)\le c_0(u)+c_0(v).
\tag{2}
$$

For a group element, apply $c_0$ to its reduced word after erasing signs. This quantity is subadditive under multiplication, since free reduction deletes letters and (2) bounds the unreduced concatenation. Lean checked by computation that this cost is at most one for each element of $S\cup S^{-1}=\{A,A^2,B,A^{-1},A^{-2},B^{-1}\}$. Their unsigned lists are $A,AA,B,A,AA,B$, respectively, each of cost one. Hence any representation as a list of $S\cup S^{-1}$ elements has length at least the reduced unsigned cost. A positive word is already reduced, and tiling every $A$ run by pairs and at most one singleton, and every $B$ by a singleton, realizes its cost with generators from $S$. Writing $\bar w$ for the group element of a positive list $w$, we obtain $d_S(\bar u,\overline{uv})=c_0(v)$ by cancellation of $\bar u$. Let $P_m$ denote the word $A^mB$ for a nonnegative integer $m$. For nonnegative integers $n,k$, the block costs are

$$
c_0(P_{2n}^k)=k(n+1),\qquad c_0(P_{2n+1}^k)=k(n+2).
\tag{3}
$$

Each block ends with $B$, so it resets the state and the costs of successive blocks add.

### Exponential control of distance differences

For a geodesic $\gamma$ from $x$ to $y$ of length $L>0$, parameterized on $[0,1]$, the midpoint inequality gives

$$
\cosh d(z,\gamma(t))\le
\frac{\sinh((1-t)L)\cosh d(z,x)+\sinh(tL)\cosh d(z,y)}{\sinh L}.
$$

Indeed, the difference between the two sides is continuous and vanishes at the endpoints. If the difference is positive anywhere, continuity on $[0,1]$ gives a positive maximum at an interior point $t$. Choose $b=\min(t,1-t)>0$. The midpoint inequality bounds $2\cosh(bL)$ times the difference at $t$ by the sum of the differences at $t-b,t+b$. Here the model on the right satisfies the midpoint relation with equality by the addition formula for $\sinh$. The sum is at most twice the maximum, contradicting $\cosh(bL)>1$. For $r\le L$ the exponential formula for $\sinh$ gives $\sinh r/\sinh L\le e^{r-L}$, since $e^{r-2L}\le e^{-r}$. Thus at distance $T=tL$ along the segment we have

$$
\cosh d(z,\gamma(t))\le e^{-T}\cosh d(z,x)+e^{T-L}\cosh d(z,y).
\tag{4}
$$

An estimate for the distance difference follows directly. Put $D=d(z,y)$, $B_0=d(z,\gamma(t))$, and suppose $d(z,x)\le M$. The triangle inequalities give $D-L\le B_0-T$ and $D-L\ge-M$. Multiplying (4) by $2e^{-T}$ and expanding $2\cosh D$ gives

$$
e^{B_0-T}-e^{D-L}\le (2e^M+1)e^{-T}.
$$

Here $\cosh d(z,x)\le e^M$, $T\ge0$, and $e^{-L-D}\le e^{-T}$. Using $1+s\le e^s$ at $s=(B_0-T)-(D-L)\ge0$ and $e^{D-L}\ge e^{-M}$ now gives

$$
0\le (B_0-T)-(D-L)\le (2e^M+1)e^M e^{-T}.
\tag{5}
$$

Keep $d(z,x)\le M$ and suppose $R=d(x,u)>0$, $R\le L=d(x,y)$, and $d(u,y)\le L-R+\delta$ with $\delta\ge0$. Choose $p$ on $[x,y]$ at distance $R$ from $x$ and let $q$ be the midpoint of the initial segment to $p$. On the constant-speed segment $\eta$ from $x$ to $u$, take $v=\eta(1/2)$. Lean verifies by numerical normalization that $0\le 1/2\le 1$ and that the parameter pairs $(0,1/2)$ and $(1/2,1)$ both give a distance factor of $1/2$, so $d(x,v)=d(v,u)=R/2$. Equation (4) at $p$ with observer $u$ gives $\cosh d(u,p)\le 1+e^\delta$. With $c=\cosh(R/2)$, apply midpoint comparison first on $[x,u]$ with observer $p$, then on $[x,p]$ with observer $v$. Since $\cosh R=2c^2-1$, this yields

$$
2c\cosh d(p,v)\le 2c^2+e^\delta,\qquad
2c\cosh d(v,q)\le c+\cosh d(p,v).
$$

Consequently $4c^2(\cosh d(v,q)-1)\le e^\delta$. For $s\ge0$, the bounds $1+s/2\le e^{s/2}$ and $e^{-s/2}\le1$ give $s^2\le8(\cosh s-1)$ by squaring their difference bound. Also $4c^2\ge e^R$. Therefore $d(v,q)^2\le 8e^\delta e^{-R}$ and $d(v,q)\le(8e^\delta+1)e^{-R/2}$. Apply (5) at distance $R/2$ on the two segments, and use $|d(z,q)-d(z,v)|\le d(q,v)$. The two errors in (5) lie in the same interval from zero to $(2e^M+1)e^M e^{-R/2}$, so their difference is bounded by its length. This proves

$$
\left|(d(z,y)-d(x,y))-(d(z,u)-d(x,u))\right|
\le K_0 e^{-R/2},\qquad
K_0=(2e^M+1)e^M+8e^\delta+1.
\tag{6}
$$

### The contradiction from three consecutive block lengths

Assume a CAT($-1$) space and an isometric action with basepoint $x$ and $a,C>0$ satisfy the strict bounded-error estimate for every pair. Set $D(w)=a\,d_X(x,\bar w x)$. The estimate and the word calculation give $|c_0(w)-D(w)|<C$ for every positive list. Use (6) with $M=\max\{d_X(A^{-1}x,x),d_X(B^{-1}x,x)\}$ and $\delta=(1+3C)/a$, and use the resulting constant $K_0$ throughout.

Choose a natural number $n>\max\{2C+1,2048a^3 K_0\}$. Set $W=(n-C)/a$ and $\varepsilon=aK_0 e^{-W/2}$. Then

$$
8(n+1)\varepsilon\le\tfrac12.
\tag{7}
$$

Indeed, $e^{W/4}\ge 1+W/4\ge n/(8a)$, so $n^2\varepsilon\le64a^3K_0$, and $8(n+1)\le16n$. It follows that $8(n+1)\varepsilon\le 1024a^3 K_0/n<1/2$.

Let $V=A^{2n}$ and take arbitrary positive lists $w,s$, with $l=wV$. Set $u=\bar l x$, $y=\overline{ls}x$. Both $u,y$ are at distance at least $W>0$ from $x$ because $c_0(V)=n$, sublist deletion cannot increase cost, and the word approximation holds. Isometric invariance gives $a\,d_X(u,y)=D(s)$. By (2) and the three errors of size at most $C$ for $l,s,ls$, we get $D(l)+D(s)-D(ls)\le1+3C$, or $d_X(u,y)\le d_X(x,y)-d_X(x,u)+\delta$. If $y$ is nearer to $x$ than $u$ is, this bound also implies the bound with $u,y$ exchanged. Thus (6) applies with the nearer point at distance at least $W$. For $i\in\{A,B\}$, use $z=i^{-1}x$ and the isometry of $i$ to express prepending $i$ as changing the observer from $x$ to $z$. Multiplication by $a$ gives

$$
\big|[D(iwVs)-D(wVs)]-[D(iwV)-D(wV)]\big|\le\varepsilon.
\tag{8}
$$

For two tails starting with $V$, the increments from prepending one letter after a common prefix differ by at most $2\varepsilon$, by comparing each with the increment obtained by truncating just after that occurrence of $V$ in (8). To prepend a word of length $r$ to both tails, add its letters from right to left. At each step the letters already added form a common prefix. Summing the individual bounds shows that the two displacement increments differ by at most $2r\varepsilon$.

Write $I_m(k)=D(P_m^{k+1})-D(P_m^k)$. For $m\ge 2n$ and $k\ge1$, the tails $P_{m+1}^k,P_m^k$ both begin with $V$. The displacement increments from prepending $P_m$ to these tails differ by at most $2(m+1)\varepsilon$. Since $P_{m+1}=AP_m$, prepend one more $A$ to $P_mP_{m+1}^k$ to obtain $P_{m+1}^{k+1}$. This extra increment differs from $D(AV)-D(V)$ by at most $\varepsilon$, by (8) with empty $w$. Hence

$$
|I_{m+1}(k)-I_m(k)-(D(AV)-D(V))|
\le (2m+3)\varepsilon.
$$

Compare the two estimates at $m=2n$ and $m=2n+1$. The common increment cancels in the difference, and the triangle inequality gives

$$
|2I_{2n+1}(k)-I_{2n}(k)-I_{2n+2}(k)|\le 8(n+1)\varepsilon.
$$

For $F(k)=2D(P_{2n+1}^k)-D(P_{2n}^k)-D(P_{2n+2}^k)$, (7) now gives $F(k+1)\le F(k)+1/2$ for $k\ge1$. Thus $F(k+1)\le F(1)+k/2$ for all $k\ge0$. Replacing each displacement in $F(k)$ by its word cost gives $2k(n+2)-k(n+1)-k(n+2)=k$ by (3). The total error in the combination is less than $4C$, so $F(k+1)> k+1-4C$. Taking a natural number $k>2(F(1)+4C)$ makes the lower bound exceed the upper bound. This rules out the required orbit approximation and completes the counterexample.

## Lean statements

- `OMA.S_mo_198779.main` states the universal existence claim. The definitions `OMA.S_mo_198779.wordDist`, `OMA.S_mo_198779.IsCATNegOne`, and `OMA.S_mo_198779.IsCocompactIsometric` specify the symmetric word distance, the geodesic and midpoint conditions, and an isometric action with compact orbit quotient.
- `MO198779.closure_generators` verifies generation by $\{A,A^2,B\}$. `MO198779.tree_comparison` verifies the CAT($-1$) predicate for the constructed tree, and `MO198779.tree_action_exists` supplies the nonempty input space and its action.
- `MO198779.word_positive` computes the distances along positive words by the two-state cost. `MO198779.cost_blocks_even` and `MO198779.cost_blocks_odd` give the block formulas.
- `MO198779.segment_cosh` gives the hyperbolic interpolation bound and `MO198779.prefix_difference` gives (6). `MO198779.three_block_difference` gives the bound on three increments, and `MO198779.displacement_contradiction` compares its cumulative effect with the word costs.
- `MO198779.no_rough_orbit` rules out the bounded-error estimate for every isometric action satisfying the output comparison predicate. `OMA.disproof` applies this obstruction to the hypothetical output of `main` for the supplied group and generating set, proving the negation of `main`.

[Lean statement](statement.lean) · [Lean proof](proof.lean)
