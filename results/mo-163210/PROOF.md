# A counterexample to finite-product closure for real Banach spaces without copies of $\ell_2(\omega_3)$

## Source and exact scope

M. González posed the problem of whether, for an infinite set $\Gamma$, Banach spaces containing no copies of $\ell_2(\Gamma)$ are closed under finite products. The problem records the affirmative countable case as background. [MathOverflow problem, 2014](https://mathoverflow.net/questions/163210)

The Lean statement credited to @Toolbloxindex asserts that for every infinite index set $\Gamma$, every scalar field $\mathbb K$ in Lean's class `RCLike` (covering real and complex scalars), and every family $(X_i)_{i\in\mathrm{Fin}(n)}$ of Banach spaces over $\mathbb K$ with $n\in\mathbb N$, the product contains no copy of $\ell_2(\Gamma;\mathbb K)$ if every $X_i$ contains no such copy. A copy is a linear subspace with the inherited norm and a bounded linear isomorphism from $\ell_2(\Gamma;\mathbb K)$ with bounded inverse. The product carries the supremum norm, with the zero space as the empty product. The checked result refutes universal closure using two real factors and an index set of cardinality $\aleph_3$.

**Counterexample.** Let $\omega_3$ be the initial ordinal of cardinality $\aleph_3$. There are real Banach spaces $X_0$ and $X_1$ such that neither contains a copy of $\ell_2(\omega_3;\mathbb R)$ and their product, with the maximum norm, contains a copy.

## Proof

### The coloring required for the construction

Put $\Gamma=\omega_3$. We construct a symmetric coloring $c:\Gamma\times\Gamma\to\{0,1\}$ with the following property. For every $\Gamma$-indexed family $(P_i)$ of pairwise disjoint nonempty finite subsets of $\Gamma$, and each $d\in\{0,1\}$, two distinct blocks have color $d$ on every pair across them, in both orders. The checked construction follows the finite-word and pair colorings in Lemma 2.2 and Claim 4.1 of Saharon Shelah's *Colouring and non-productivity of aleph_2-C.C.*

We identify infinite cardinals with their initial ordinals when using ordinal order. A club in a regular uncountable ordinal is a closed unbounded subset, and a stationary set meets every club. We use the club intersection theorem for fewer than the cofinality many clubs and its consequence that a stationary set partitioned into fewer than that many pieces has a stationary piece. Here the ambient ordinals are $\omega_2$ and $\omega_3$, both regular uncountable successor cardinals. To prove unboundedness of the intersection, start above a given bound. At each step choose a point in each club above the current ordinal, then move above all the chosen points. Regularity allows each move and keeps the supremum of the countable sequence in the ambient ordinal. The chosen points in each club are cofinal in that supremum, which therefore lies in every club. The intersection is closed because each club is closed. If every piece of a stationary set were nonstationary, the intersection of clubs avoiding the respective pieces would be a club missing the whole stationary set.

Here are the stationary-set constructions used below.

- For regular uncountable $\nu<\mu$ with $\mu$ regular, the points below $\mu$ of cofinality $\nu$ form a stationary set. In any club, choose a strictly increasing sequence of length $\nu$, taking each term above the earlier ones. Its supremum belongs to the club and has cofinality $\nu$. By regularity of $\nu$, any shorter sequence below that supremum would be bounded by a term of the chosen sequence.
- At $\mu=\nu^+$, every stationary set $S$ contains $\mu$ pairwise disjoint stationary subsets. Choose injections $e_b:b\to\nu$ for $b<\mu$, possible since $|b|\le\nu$. For each $a<\mu$, partition the stationary tail of $S$ above $a$ by the value $e_b(a)$. Some value has a stationary fiber. Choose one value for each $a$. By regularity of $\mu$, some value is chosen for $\mu$ many $a$, since there are only $\nu$ possible values. The corresponding stationary fibers are pairwise disjoint by injectivity of $e_b$. Thus, for any set of labels of size at most $\mu$, we can give every label a stationary fiber within $S$, using a default label elsewhere.
- We use the pressing-down lemma in the following form. A function $g$ on a stationary set with $g(b)<b$ has a stationary constant fiber. If each fiber were disjoint from a club $C_a$, the diagonal set of $b$ with $b\in C_a$ for all $a<b$ would be a club disjoint from the stationary domain. The diagonal set is closed since for any $a$ below a limit in question, the tail above $a$ lies in $C_a$. For unboundedness, repeatedly pick a larger ordinal in the intersection of the clubs indexed up through the current ordinal, and take the supremum after countably many steps.
- Given finite sets $F(a)$ for $a<\mu$, the points $b$ with $F(a)\subset b$ for all $a<b$ form a club. To see unboundedness, start above any bound and iterate taking strictly larger ordinals above all elements of $F(a)$ for $a$ up through the current ordinal. Regularity allows each step and the countable supremum. Closedness follows by testing each $a$ below a limit at some earlier point above $a$. Also, for any unbounded set $S$, the points $b$ such that $S\cap b$ is unbounded strictly below $b$ form a club, allowing $0$ by the vacuous condition. For unboundedness take suprema of strictly increasing countable sequences in $S$. For closedness, test each lower bound at an earlier accumulation point above it.

#### A decoder on finite words

Set $\nu=\omega_1$ and $K=\omega_2$. A marker is a finite subset of $K\times\{0,1\}$. There are $|K|$ markers, since the finite subsets of an infinite set have the same cardinality as the set. We construct a decoder $D$ from finite lists of elements of $K$ to markers. It satisfies the following condition. Suppose that for every $i\in K$, $U_i$ and $V_i$ are finite families of words, each of which contains the letter $i$. For every club $E\subset K$ and every marker $p$, there are $i<j$ in $E$ such that $D(u\mathbin{\smallfrown}v)=p$ for all $u\in U_i$ and $v\in V_j$. Here $\smallfrown$ denotes list concatenation.

Call a point $b\in K$ marked if its cofinality is $\nu$. Assign marker-valued tags to the marked points with each tag occurring stationarily, using the stationary-set constructions above. At each marked $b$ take a strictly increasing cofinal sequence in $b$ of length $\nu$. Such sequences exist by the definition of cofinality and transfinite recursion, since fewer than the cofinality many earlier terms are bounded. For $a<b$ let $\rho(a,b)$ be the first index at which this sequence reaches or exceeds $a$. At unmarked $b$ use the constant sequence with value $b$, so the rank for $a<b$ is zero. The rank is nondecreasing in $a<b$, and at marked $b$ the ranks are cofinal in $\nu$ since at the sequence's term of index $t$ the rank is exactly $t$. To decode a word, consider all pairs of letters $a<b$ in it with $b$ marked, and output the tag of the second member of a pair of maximal rank. Use the empty marker if there is no such pair and fix a choice in case of ties.

To verify the decoding property, let $F(b)$ consist of $b$ and all letters of the words in $U_b\cup V_b$. On the stationary set of points tagged $p$, the finite set $F(b)\cap b$ has a bound strictly below $b$. Press down on those bounds to get one bound on a stationary subset. The finite subsets below or equal to that bound number fewer than $|K|$, so on a stationary subset $F(b)\cap b$ is a fixed finite set $R$. Thin stationarily again so that a single $r<\nu$ bounds the ranks of all eligible pairs within each $F(b)$. This uses the finite maximum of the ranks, with zero included, and the fact that there are fewer than $|K|$ possible maxima. Intersect the resulting stationary set with $E$ and the club of points closed under the finite sets $F$. Call the result $S$. Take $b\in S$ that is an accumulation point of $S$. By cofinality of the ranks and accumulation there is $a\in S\cap b$ with $\rho(a,b)>r$.

For $u\in U_a$ and $v\in V_b$, the pair $(a,b)$ occurs in their concatenation and has rank above $r$. Pairs internal to $F(a)$ or $F(b)$ have rank at most $r$. Every element of $F(a)$ is below $b$. A pair with first member in $F(b)$ and second in $F(a)$ therefore has first member in $F(b)\cap b=R\subset F(a)$. For a pair with first member in $F(a)$ and second in $F(b)$ strictly below $b$, the second belongs to the same $R$. If its second member $y$ is above $b$, its rank is at most $\rho(b,y)\le r$ by monotonicity and the internal bound in $F(b)$. Thus every maximizing pair ends at $b$, proving the decoding property.

#### The coloring on pairs of ordinals

For each $b<\Gamma$, choose a strictly increasing cofinal sequence in $b$ of length $\operatorname{cf}(b)$ and write $C_b$ for its range, using the empty sequence at zero. For $x<y$ the walk from $y$ to $x$ steps from $b$ to the least member of $C_b$ greater than or equal to $x$. This member exists by cofinality and is strictly below $b$. The walk reaches $x$ in finitely many steps by well-foundedness. Write $\tau(x,y)$ for the list of visited points starting at $y$, omitting $x$, and take $\tau(x,x)$ empty.

If $\delta<b$ has cofinality $\omega_2$, then $C_b\cap\delta$ is bounded below $\delta$. Indeed the first term of the cofinal sequence at $b$ reaching $\delta$ has an index of cardinality less than $\aleph_2$, since $\operatorname{cf}(b)\le\aleph_2$. Only the preceding terms can be below $\delta$. Consequently for a nonempty finite set $Y$ above $\delta$, there is a cutoff $v<\delta$ bounding all the parts below $\delta$ of the ladders $C_b$ for points $b$ in traces $\tau(\delta,y)$ with $y\in Y$. There are only finitely many such traces and points. Whenever $v<x<\delta$ and $y\in Y$, the steps toward $x$ agree with those toward $\delta$ until $\delta$ is reached, since none of those ladders meets $[x,\delta)$. Hence
$$
\tau(x,y)=\tau(\delta,y)\mathbin{\smallfrown}\tau(x,\delta).
$$

On points of cofinality $\omega_2$ choose a label function $\lambda$ with values in $K$ and a tag function $t$ with values in $\{0,1\}$, each with stationary fibers there. Use defaults $0$ elsewhere. Choose an injection $f:\Gamma\to\{0,1\}^K$, possible because Cantor's theorem gives $2^{\aleph_2}\ge\aleph_3$. Say that $b$ agrees with a marker $p$ when $f(b)(k)=e$ for every $(k,e)\in p$. To distinguish a point $b$ from finitely many other points, take for each other point one coordinate where its code differs from $f(b)$ and put the corresponding coordinate and bit of $f(b)$ in $p$.

For a pair $x\le y$, decode the word obtained by applying $\lambda$ along $\tau(x,y)$. Search the trace in order for the first point that agrees with the resulting marker and use its tag as the color, with default color $0$. Use the same rule with the endpoints sorted for all ordered pairs. This defines the symmetric coloring $c$.

To check the block property, take a family $(P_i)_{i<\Gamma}$ as required and a desired color $d$. For every $a<\Gamma$ choose a block $W(a)$ lying entirely above $a$. Otherwise choosing a point at most $a$ from every block would inject $\Gamma$ into $a+1$, by disjointness. For each $s$ of cofinality $\omega_2$ and tag $d$, choose a cutoff below $s$ for the traces from $W(s)$ to $s$. Press down so the cutoff is a constant $r$ on a stationary set. Also choose at each such $s$ a marker distinguishing it from the finite union of those traces, whose points all lie above $s$. Since there are only $\aleph_2$ markers, on a stationary set $T$ one marker $p$ works for all these points $s$. Thus for any $s\in T$, $r<x<s$, and $y\in W(s)$, the trace to $x$ visits $s$ and $s$ is the first point agreeing with $p$.

For every $b<\Gamma$ choose $s(b)\in T$ above $b$. For each label $i\in K$, press down on the cutoffs below $b$ for the traces from $W(s(b))$ to $b$, on the stationary set of $b$ of cofinality $\omega_2$ with label $i$. Obtain a stationary set on which that cutoff is a constant $q_i$. Intersect it with the club of points closed under the finite sets $W$, obtaining $H_i$. The $q_i$ have a common bound below $\Gamma$ by regularity. Choose $\delta$ of cofinality $\omega_2$ above this bound and $r$, and an accumulation point of every $H_i$. This uses the club intersection theorem for $\aleph_2$ clubs and stationarity of the cofinality class.

For each $i\in K$, choose $b_i\in H_i$ above $\delta$. Every trace from $y\in W(s(b_i))$ to $\delta$ visits $b_i$, since $\delta>q_i$. Its label word therefore contains $i$. Choose a cutoff $v_i<\delta$ for these traces with target $\delta$. For each $j\in K$ the cutoffs $v_i$ for $i<j$ are bounded below $\delta$, since $|j|<\operatorname{cf}(\delta)$. Choose $\eta\in H_j\cap\delta$ above this bound and $r$. Choose $a_j<\eta$ above the same bounds and above the cutoff at $\eta$ for the trace from $\delta$. This is possible since $\eta$ is a limit point of cofinality $\omega_2$. Then every $x\in W(a_j)$ lies strictly between $a_j$ and $\eta$, by the choice of $W$ and closure at $\eta$. Its trace from $\delta$ visits $\eta$, so that label word contains $j$.

Apply the decoder property with $E=K$ to the upper words from $W(s(b_i))$ to $\delta$ and the lower words from $\delta$ to $W(a_j)$, with prescribed marker $p$. It gives $i<j$. For any $x\in W(a_j)$ and $y\in W(s(b_i))$, we have $v_i<x<\delta<y$, so the two words concatenate to the word for $\tau(x,y)$. Its decoded marker is $p$. Also $r<x<s(b_i)<y$, so the first agreement is at $s(b_i)$, whose tag is $d$. The two nonempty blocks lie on opposite sides of $\delta$ and hence are distinct. Symmetry gives color $d$ in both orders. This proves the required coloring property.

### The two quotient spaces

Write $H=\ell_2(\Gamma;\mathbb R)$ and fix $d\in\{0,1\}$. Define $S_d\subset H$ as follows. A vector $s$ belongs to $S_d$ if there are finitely many pairwise disjoint finite sets $A_j$ covering its support and real weights $w_j$ such that every pair across distinct $A_j$ has color $d$, in both orders, and
$$
\sum_{a\in A_j}|s(a)|\le |w_j|\quad\text{for each }j,
\qquad
\sum_j w_j^4\le 1.
$$
Call these vectors atoms. Every atom has finite support and absolute value at most $1$ in each coordinate, since each $|w_j|\le 1$. The defining inequalities persist on restricting to a set of coordinates or multiplying by a scalar of absolute value at most $1$. A vector supported on a finite set with sum of absolute values at most $1$ is an atom for either color, by using that set as the sole $A_j$ with weight $1$. This includes the zero vector.

On $H\times\ell_1(S_d;\mathbb R)$ use the maximum norm. For $a\in\Gamma$ set
$$
E_a(h,b)=h(a)+\sum_{s\in S_d} b(s)s(a).
$$
The series is absolutely convergent and its absolute value is bounded by $\|b\|_1$ for the atomic part, by the coordinate bound. Together with $|h(a)|\le\|h\|_2$, this makes each $E_a$ continuous and linear. Define
$$
N_d=\bigcap_{a\in\Gamma}\ker E_a,
\qquad
X_d=(H\times\ell_1(S_d;\mathbb R))/N_d,
\qquad
J_d h=[(h,0)].
$$
The two ambient factors are complete, so their product with the maximum norm is complete. The kernels are closed and their intersection is closed, so the quotient with the infimum norm over representatives is Banach. The functionals $E_a$ descend to continuous coordinate functionals on $X_d$ and separate points there by the definition of $N_d$. We have $\|J_d h\|\le\|h\|_2$, and the coordinates of $J_d h$ are those of $h$. If $s\in S_d$, the representative $(0,\mathbf e_s)$, where $\mathbf e_s$ is the unit vector at $s$ in $\ell_1(S_d;\mathbb R)$, has the same coordinates as $(s,0)$. Thus $\|J_d s\|\le1$.

### The product contains a copy

For $s\in S_0$ and $t\in S_1$, write $(A_i)$ and $(B_j)$ for the respective defining sets. If two intersections $A_i\cap B_j$ and $A_{i'}\cap B_{j'}$ are nonempty with $i\ne i'$ and $j\ne j'$, a pair chosen across them would have both colors. It follows that all nonempty intersections lie in a single row or a single column of this array, unless the array is empty. Indeed, if two occupied positions have distinct rows, they must share a column, and every other occupied position must share that column, since it cannot share both rows. The common support is therefore empty or lies in one $A_i$ or one $B_j$. On the respective set the sum of absolute coordinates of its own atom is at most $1$ and the other atom is bounded by $1$ pointwise. In particular for every finite $F\subset\Gamma$,
$$
\left|\sum_{a\in F} s(a)t(a)\right|\le 1.
$$

Put $M=\max(\|J_0h\|,\|J_1h\|)$ for $h\in H$. Given $\epsilon>0$, choose representatives $(u_d,b_d)$ of $J_d h$ with maximum norm at most $R=M+\epsilon$, by the infimum formula for the quotient norm. For a finite set $F$ let $h_F$ denote restriction to $F$ with zeros elsewhere, and likewise for any other vector. Coordinate equality gives in $H$
$$
h_F=(u_d)_F+v_d,qquad v_d=\sum_{s\in S_d}b_d(s)s_F .
$$
The series converges absolutely in $H$ because $\|s_F\|_2\le |F|$ and $b_d$ is absolutely summable. The preceding pairing bound and continuity of the inner product give
$|\langle v_0,v_1\rangle|\le\|b_0\|_1\|b_1\|_1\le R^2$, by expanding against each absolutely convergent series and summing the termwise product bounds. Also $\|(u_d)_F\|_2\le R$. Expanding the pairing of the two decompositions gives
$$
\|h_F\|_2^2
=\langle (u_0)_F,h_F\rangle+\langle h_F,(u_1)_F\rangle
 -\langle (u_0)_F,(u_1)_F\rangle+\langle v_0,v_1\rangle
\le 2R\|h_F\|_2+2R^2.
$$
The inequality uses Cauchy–Schwarz. If $z=\|h_F\|_2>4R$, then $z^2-2Rz-2R^2=(z-4R)(z+2R)+6R^2>0$, a contradiction. Taking the supremum of the norms over finite $F$ and then letting $\epsilon$ tend to zero gives $\|h\|_2\le4M$. Hence
$$
J:H\to X_0\times X_1,qquad J(h)=(J_0h,J_1h),
$$
is bounded, injective, and has inverse of norm at most $4$ on its range. That range is closed because a convergent sequence in it has Cauchy preimages in the complete space $H$. This is the required copy in the product.

### Neither factor contains a copy

Fix $d$ and suppose there were a copy in $X_d$. Composing its isomorphism with the subspace inclusion and dividing by one plus the operator norm gives an injective contraction $T:H\to X_d$ with bounded inverse on its image. We show that for every $\epsilon>0$ there is a unit vector $z$ with $\|Tz\|\le3\epsilon$, contradicting the lower bound furnished by that inverse.

Write $\mathbf e_i$ for the unit vector supported at coordinate $i$ in $H$. We select $\aleph_3$ such vectors whose images have disjoint coordinate supports. Every vector of $X_d$ has countable support, since its representative consists of a square-summable vector and an absolutely summable family of finitely supported atoms. Summable families of absolute values or squared absolute values have countable support, by taking the union of the finite sets where the terms exceed positive thresholds $1/n$. Also, for each fixed target coordinate $a$, the continuous functional $z\mapsto E_a(Tz)$ on $H$ has countable support on the coordinate basis. By the Riesz representation theorem, the values on the $\mathbf e_i$ are the coordinates of its square-summable representing vector. Hence for each $i$, only countably many indices have images whose supports meet that of $T\mathbf e_i$. By transfinite recursion through $\Gamma$ we can avoid those indices and the already chosen indices at each stage. The forbidden set has cardinality at most the number of earlier stages times $\aleph_0$ (or is empty at the first stage), which is less than $\aleph_3$. Write the selected images as $x_i=T\mathbf e_{g(i)}$ for an injection $g:\Gamma\to\Gamma$, and let $W_i$ be their supports. Each $W_i$ is nonempty because $T$ is injective and the coordinates separate points.

For each $x_i$ choose a representative $(h_i,b_i)$ with $\|h_i\|_2,\|b_i\|_1\le2$, possible since $\|x_i\|\le1$. Restrict $h_i$ and every atom in this representation to $W_i$, and keep the original coefficients. Denote the restricted Hilbert term again by $h_i$ and the restricted atoms by $s_{i,s}$ for $s\in S_d$. Then
$$
x_i=J_d h_i+\sum_{s\in S_d} b_i(s)J_d s_{i,s}.
$$
The series is absolutely convergent since each restricted atom has image of norm at most $1$. At coordinates in $W_i$ this is the original representative's coordinate formula, and at coordinates outside $W_i$ both sides vanish. Coordinate separation proves the identity.

Approximate $h_i$ by its restriction $h'_i$ to a finite set $U_i$ within its support, with $\|h_i-h'_i\|_2<\epsilon$. Such restrictions converge in $H$ since the sum of squares is the supremum of its finite subsums. Thin the family again, retaining $\aleph_3$ indices, so all $|U_i|\le m$ for a common natural number $m$. Otherwise the countably many cardinality classes would all have size less than $\aleph_3$ and so would their union, by uncountable regularity. Put $C=2m+1$ and choose a positive integer $k$ so large that $(C+2)/k\le\epsilon$. For each of the remaining indices, choose a finite set $F_i\subset S_d$ and put $w_i=\sum_{s\in F_i} b_i(s)s_{i,s}$ so that the omitted series in $X_d$ has norm less than $\epsilon/k^2$. This is possible by absolute convergence. Form a finite set $P_i\subset W_i$ by taking the union of $U_i$, the supports of the atoms used in $w_i$, and one point of $W_i$. These sets are nonempty and pairwise disjoint.

We need $k^4$ of the blocks $P_i$ with all pairs across different blocks of color $d$. To see why the coloring property gives this, prove by induction that every family of the original cardinality has a subfamily of $2^n$ blocks with that property. A singleton starts the induction. Given the assertion for $2^n$, choose $\aleph_3$ pairwise disjoint groups of $2^n$ block indices by recursion. At each stage fewer than $\aleph_3$ indices have been used, so the unused indices still have cardinality $\aleph_3$ and the induction hypothesis applies to them. Apply the pair property to the finite unions of blocks in these groups. The two chosen groups combine into one of $2^{n+1}$ blocks, with the property across groups and within each group. Take $n=k^4$ and keep any $k^4$ blocks, using $n<2^n$. Lean checks the natural-number base case $0<2^0=1$ directly. For the induction step, $n<2^n$ gives $n+1\le 2^n<2^{n+1}$.

For the selected blocks, let $Q_i$ be the convex hull of all atoms supported on $P_i$. If $y_i$ is an atom supported on $P_i$ for each selected index, then $k^{-1}\sum_i y_i$ is an atom. To see this, intersect each of its constituent finite sets from each $y_i$ with $P_i$, and use the resulting sets together with all the old weights divided by $k$. They are disjoint and every cross pair has the required color, using the defining condition inside each block and the selection of the blocks across distinct blocks. The sum of fourth powers of the weights is at most $k^{-4}k^4=1$. The coordinate bound on each constituent set follows by scaling the old sum of absolute values, since other blocks contribute zero there. Therefore
$$
\left\|J_d\left(k^{-1}\sum_i y_i\right)\right\|\le1
\qquad (y_i\in Q_i).
$$
The extension to the convex hulls follows by expanding the finite convex combinations in each argument into a convex combination of tuples of atoms, using products of their coefficients. The map in the inequality is linear and its unit ball condition is convex.

Now $h'_i/C$ is an atom supported on $P_i$, since it is supported on $U_i$ with sum of absolute coordinates at most $2m/C\le1$. To see that $w_i/2\in Q_i$, use the signed atoms with nonnegative weights $|b_i(s)|/2$ and put any missing weight on the zero atom. The sum of the weights is at most $1$ because $\|b_i\|_1\le2$. Thus the normalized sum $k^{-2}\sum_i J_d h'_i$ has norm at most $C/k$, and $k^{-2}\sum_i J_d w_i$ has norm at most $2/k$. The Hilbert errors $h_i-h'_i$ have pairwise disjoint supports, so they are orthogonal. Their normalized sum in $H$ has norm at most $k^{-2}\sqrt{k^4\epsilon^2}=\epsilon$, and applying the contraction $J_d$ preserves that bound. The normalized sum of the omitted atomic tails in $X_d$ has norm at most $k^{-2}k^4(\epsilon/k^2)=\epsilon$ by the triangle inequality.

With the sum over the selected indices, set $z=k^{-2}\sum_i\mathbf e_{g(i)}$. Distinct unit vectors are orthogonal, so $\|z\|_2=1$. Linearity and the four estimates give
$$
\|Tz\|=\left\|k^{-2}\sum_i x_i\right\|\le (C+2)/k+2\epsilon\le3\epsilon.
$$
If the bounded inverse gave $\|z\|_2\le B\|Tz\|$, we could take $\epsilon=1/(6(B+1))$ to obtain $1\le3B\epsilon<1$. This proves that each $X_d$ has no copy.

### Instantiating the negation in Lean

Lean indexes the factors by $\mathrm{Fin}(2)=\{0,1\}$. The Boolean test $i=1$ gives false at $0$ and true at $1$, selecting $X_0$ and $X_1$, respectively. The arithmetic steps check fixed comparisons such as $4\ne0$ in $\mathbb N$ and $2\ne\infty$ in the extended nonnegative reals. In the coloring, for each input pair the search domain is its finite trace. The predicate checks agreement at every coordinate-bit pair of the decoded marker. The coloring uses the tag of the first agreeing point, with default color $0$ when no trace point agrees. For every $x\in W(a_j)$ and $y\in W(s(b_i))$ in the chosen blocks, the proof identifies that first point as $s(b_i)$, whose tag is $d$.

The negation holds at arbitrary Lean universe levels for the index type, scalar field and factor types. The proof uses universe-lifted copies of the real field, $\Gamma$, and the two factors, with operations, norms and completeness transported from the original spaces. Dropping the lifts gives norm-preserving semilinear bijections, using the ring equivalence from lifted reals to reals. On $\ell_2$, reindexing along the index bijection preserves the sum of squares. On the finite product, the supremum of the factor norms is preserved. Transporting a subspace and its continuous linear isomorphism along these equivalences preserves the copy predicate in either direction. Thus the lifted factors supply the same counterexample at the universe levels of the universal assertion.

## Lean statements

- `OMA.S_mo_163210.ContainsL2Copy` defines a copy by a continuous linear equivalence from scalar $\ell_2$ onto a submodule. `OMA.S_mo_163210.main` is the universal closure proposition refuted by the proof. [Lean statement](statement.lean)
- `OMA.Mo163210.Walks.finiteWordAtSuccessor` constructs the decoder, `OMA.Mo163210.Walks.outerFromWords` proves the pair coloring property from the decoder and ladder data, and `OMA.Mo163210.Walks.finiteStrongPairColor` obtains the required binary coloring on $\omega_3$.
- `OMA.Mo163210.ColorAtoms` defines the atoms, `OMA.Mo163210.ColorSpace` defines the quotient spaces, and `OMA.Mo163210.colorMap` is the map induced by inclusion of the Hilbert factor. `OMA.Mo163210.colorMap_lower` gives the joint lower bound, and `OMA.Mo163210.colorProduct_copy` constructs the copy in the product.
- `OMA.Mo163210.disjoint_supports_of_copy` extracts mutually disjoint supports, `OMA.Mo163210.colorAtoms_assembly` proves the estimate for $k^4$ atoms, and `OMA.Mo163210.colorOperatorSmall` obtains small images of unit vectors for injective contractions. `OMA.Mo163210.colorSpace_no_copy` rules out a copy in either factor.
- `OMA.Mo163210.Lift.containsDown_iff` transports the copy predicate, and `OMA.Mo163210.Lift.disproofInAllUniverses` applies the real example at the required universe levels. `OMA.disproof` negates the type of `OMA.S_mo_163210.main`. [Lean proof](proof.lean)
