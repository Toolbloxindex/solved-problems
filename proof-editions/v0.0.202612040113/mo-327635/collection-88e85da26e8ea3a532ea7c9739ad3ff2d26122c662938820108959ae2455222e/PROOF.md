# The infinite braid group is a counterexample to the existence of a non-linear left-invariant lobster median on every $B_n$ with $n>2$

## Source and exact scope

Joseph Van Name’s MathOverflow problem *Braided lobsters* asks whether $B_n$ for $n>2$, including $n=\infty$, can carry a non-linear lobster median preserved by left translations, and also asks about invariance under both left and right translations. [MathOverflow problem](https://mathoverflow.net/questions/327635)

The Lean existence statement for $B_\infty$ comes from the upstream repository at commit `2984f01ab0f135efcaf8081d0b94eb49b994197c` (statement credited to @sullibar). On the infinite braid group, every lobster median compatible with left multiplication must pick out the middle element of each triple in some linear order on the whole group. This gives a negative answer for ordinary braids at $n=\infty$ under either invariance condition, since two-sided invariance includes left invariance. The finite-strand cases and the pure braid groups are outside the scope of the result.

A median operation is a symmetric ternary operation $m$ satisfying $m(x,y,y)=y$ and the identity

$$
m(m(x,w,y),w,z)=m(x,w,m(y,w,z)).
$$

Write $[x,y]=\{z:m(x,y,z)=z\}$ and put $u\le_x v$ when $m(x,u,v)=u$. A lobster is a median algebra in which any two points of $[x,y]$ are comparable under $\le_x$, for every $x,y$. A median is linear if it is the lattice median of some linear order. The group $B_\infty$ has generators $s_i=\sigma_{i+1}$ for $i\ge 0$, with $s_i s_{i+1}s_i=s_{i+1}s_i s_{i+1}$ and $s_i s_j=s_j s_i$ for $j\ge i+2$.

**Counterexample.** The infinite braid group $B_\infty$ admits no non-linear left-invariant lobster median. Equivalently, for every lobster median $m$ on $B_\infty$ satisfying

$$
r\,m(x,y,z)=m(rx,ry,rz)\qquad(r,x,y,z\in B_\infty),
$$

there exists a linear order on $B_\infty$ for which, for every $x,y,z\in B_\infty$,

$$
m(x,y,z)=\max\bigl(\max(\min(x,y),\min(x,z)),\min(y,z)\bigr).
$$

## Proof

### Betweenness and directions

First work in any lobster $(X,m)$. For a root $o$, write $a\wedge_o b=m(o,a,b)$. By symmetry and the median identity this operation is associative, and it is commutative and idempotent by symmetry and the majority axiom. Thus it gives the partial order $\le_o$ above with least element $o$. In detail, transitivity follows by associating $(a\wedge_o b)\wedge_o c$ when $a\le_o b\le_o c$, and antisymmetry follows from commutativity. The meet lies below both of its arguments by associativity and idempotence, and any common lower bound lies below the meet, again by associativity. The interval $[o,b]$ consists of points below $b$ in this order. In particular any two points below $b$ are comparable by the lobster axiom. The median of three points lies in each of their three pairwise intervals, by the meet property with each point in turn as root.

Write $a\sim_o b$ if $m(o,a,b)\ne o$, and say that $a$ and $b$ have the same direction from $o$. This is an equivalence relation on $X\setminus\{o\}$. Symmetry and reflexivity there follow from the axioms. For transitivity, if $a\sim_o b$ and $b\sim_o c$, the two meets $a\wedge_o b$ and $b\wedge_o c$ are non-root points below $b$. The smaller is a common non-root lower bound of $a,c$, so $a\sim_o c$. In particular, if $u\in[o,v]$ and $u\ne o$, then $u\sim_o v$. By symmetry of the median, $o\in[a,b]$ holds exactly when $a\sim_o b$ fails.

The following interval rules will be used. If $b\in[a,c]$, $c\in[b,d]$, and $b\ne c$, then $c\in[a,d]$. Indeed $b\sim_c a$ while $b\sim_c d$ fails, so $a\sim_c d$ fails. If $a\le_o b\le_o c$, then $b\in[a,c]$. This is immediate when $a=b$. Otherwise $a\sim_b o$ and $o\sim_b c$ fails, which places $b$ between $a$ and $c$. Finally, if $t\in[a,b]$ and $t\ne o$, then $t\sim_o a$ or $t\sim_o b$. If both fail, then $o$ lies in both $[t,a]$ and $[t,b]$, so $a\sim_t o\sim_t b$. This contradicts $t\in[a,b]$.

### Axes of median-preserving permutations

For a median-preserving permutation $f$ of $X$, define its axis by

$$
A_f=\{x:x\in[f^{-1}x,fx]\}.
$$

The inverse of a median-preserving permutation preserves the median, as is seen by applying the permutation to the desired identity. So does its square, by composing the preservation identity with itself. These maps preserve betweenness. If a median-preserving permutation $g$ commutes with $f$, it also commutes with $f^{-1}$ and maps $A_f$ into itself, by applying $g$ to the defining betweenness. Its inverse commutes with $f$ by cancellation, so it too maps $A_f$ into itself.

Suppose $f$ has no fixed points. For $x\in A_f$ and $o\ne x$, the direction of $x$ from $o$ is one of the directions of $fo$ and $f^{-1}o$. To see this, suppose $x$ shares neither direction. Then $o$ lies between $x$ and $f^{-1}o$, and between $x$ and $fo$. Applying $f$ to the first betweenness and $f^{-1}$ to the second gives

$$
fo\in[o,fx],\qquad f^{-1}o\in[o,f^{-1}x].
$$

Both $fo$ and $f^{-1}o$ differ from $o$, so $fx\sim_o fo$ and $f^{-1}x\sim_o f^{-1}o$. Our supposition now implies that $o$ lies in both $[x,fx]$ and $[x,f^{-1}x]$. Hence $fx\sim_x o\sim_x f^{-1}x$, contradicting $x\in A_f$.

It follows that the median of any three points of $A_f$ is one of the three. Otherwise their median $o$ lies in each pairwise interval and differs from all three points, so they occupy three distinct directions from $o$. The preceding argument offers at most two directions, those of $fo$ and $f^{-1}o$.

### A square has a point on its axis

Assume both $f$ and $f^2$ have no fixed points, and take any $x\in X$. Put

$$
a=f^{-1}x,\quad b=fx,\quad p=m(x,a,b),\quad
q=f^{-1}p,\quad r=fp,\quad u=f^{-2}p,\quad v=f^2p.
$$

The median property gives $p\in[x,a]\cap[x,b]\cap[a,b]$. Applying $f^{-1}$ to $p\in[x,b]$ and $f$ to $p\in[x,a]$ gives $q\in[x,a]$ and $r\in[x,b]$. The fixed-point hypotheses ensure that each of $q,r,u,v$ differs from $p$.

We use the following comparison. Given $p,q\in[x,a]$, $p\in[a,b]$, $r\in[x,b]$, $q,r\ne p$, and $q\sim_p r$, we have $q\le_x p$. By comparability in $[x,a]$, the other possibility is $p\le_x q$. In that case $p\le_x q\le_x a$ gives $q\in[p,a]$, so $q\sim_p a$ and $r\sim_p a$. Since $r\in[x,b]$ and $r\ne p$, the interval rule gives $r\sim_p x$ or $r\sim_p b$. Either implies that $a$ shares a direction from $p$ with $x$ or with $b$, contradicting $p\in[x,a]\cap[a,b]$.

We show $p\in[u,v]$ by supposing $u\sim_p v$.

- If $q\sim_p r$ fails, then $p\in[q,r]$. Its images under $f^{-1}$ and $f$ give $q\in[u,p]$ and $r\in[p,v]$. Thus $q\sim_p u\sim_p v\sim_p r$, a contradiction.
- If $q\sim_p r$, the comparison and its version with $a,b$ and $q,r$ interchanged give $q,r\in[x,p]$. If $q\le_x r$, then $r\in[q,p]$. Its images under $f^{-1}$ and $f$ give $p\in[u,q]$ and $v\in[p,r]$. Then $q\sim_p r\sim_p v\sim_p u$ contradicts $p\in[u,q]$. If $r\le_x q$, then $q\in[r,p]$, and its images under $f^{-1}$ and $f$ give $u\in[p,q]$ and $p\in[v,r]$. Now $r\sim_p q\sim_p u\sim_p v$ contradicts $p\in[v,r]$.

This proves $p\in A_{f^2}$.

### Ordering a subset and comparing axes

Let $S$ be a nonempty subset of a lobster such that the median of any three points of $S$ equals one of those points. From every root $o\in S$, at most two directions meet $S\setminus\{o\}$. For if $a,b,c\in S\setminus\{o\}$ lie in three distinct directions, then $o$ lies between each pair. Consequently $b\sim_a o\sim_a c$, so $a\notin[b,c]$. The same argument excludes $b$ and $c$ as possible medians of this triple, a contradiction.

Choose $o\in S$ and choose $p\in S\setminus\{o\}$ if possible, taking $p=o$ when $S=\{o\}$. Place the points $a\in S$ with $a\sim_o p$ before all other points, and order those points by the reverse of $\le_o$. Order the remaining points by $\le_o$. For $S=\{o\}$ this gives the unique order, since $o\sim_o o$ fails. In any one direction two points $a,b$ are comparable under $\le_o$, because $m(o,a,b)$ is one of $o,a,b$ and the common direction excludes $o$. On the remaining side all non-root points have the same direction, and $o$ is least in $\le_o$. The rooted partial order, its reversal, and the placement of the two sides therefore give a linear order on $S$.

If $a\le b\le c$ in this order, then $b\in[a,c]$. Within either side this follows from the rooted chain rule, reversing the chain on the side of $p$. Across the sides the root lies between any point of the chosen direction and any point of the other side. If $a,b$ are in the chosen direction and $c$ is on the other side, then $o\in[c,b]$ and $b\in[o,a]$, with $o\ne b$. The interval extension rule gives $b\in[c,a]$. If $a$ is in the chosen direction and $b,c$ are on the other side, then $b=o$ gives $b\in[a,c]$ directly. Otherwise $o\in[a,b]$ and $b\in[o,c]$, and extension gives $b\in[a,c]$. Thus the median of any triple in $S$ is its middle point in the constructed order, by sorting the triple and using symmetry. This is the displayed maximum of the pairwise minima, since for a sorted triple the pairwise minima are the first point twice and the second point once. It also follows that median betweenness on $S$ is exactly order betweenness, including ties.

Now suppose a median-preserving permutation $f$ of $X$ has no fixed points and preserves $S$ in both directions. Its restriction to $S$ preserves order betweenness by the preceding identification. For any $x\in S$, write the five consecutive orbit points as

$$
a=f^{-2}x,\quad b=f^{-1}x,\quad x,\quad d=fx,\quad e=f^2x.
$$

Consecutive points are distinct. One of $b,a,x$ is between the other two in the first triple. The betweenness of the first triple translates twice under $f$.

- If $b$ is between $a$ and $x$, then $x$ is between $b$ and $d$, and $d$ between $x$ and $e$. If $b<x$, these give $a\le b<x<d<e$. If $x<b$, they give the reverse inequalities.
- If $a$ is between $b$ and $x$, then $b$ is between $x$ and $d$, and $x$ between $d$ and $e$. If $b<x$, then $a\le x$ and $d\le b<x\le e$. If $x<b$, then $a\ge x$ and $d\ge b>x\ge e$.
- If $x$ is between $a$ and $b$, then $d$ is between $b$ and $x$, and $e$ between $x$ and $d$. If $x<b$, then $a\le x\le e\le d\le b$. If $b<x$, then $a\ge x\ge e\ge d\ge b$.

In each case $x$ is between $a$ and $e$ in the order, hence also for the median. Thus $S\subseteq A_{f^2}$, a conclusion that also holds for empty $S$.

Let $f,g$ be commuting median-preserving permutations such that $f,g,f^2,g^2$ have no fixed points. The subset $A_{f^2}$ has the three-point median property because $f^2$ has no fixed points. It is preserved by $g$ and $g^{-1}$ since they commute with $f^2$. The subset result applied to $g$ gives $A_{f^2}\subseteq A_{g^2}$. Interchanging $f$ and $g$ proves equality.

### Applying the axis argument to braids

Assume $m$ is a left-invariant lobster median on $B_\infty$. Write $P_i$ for left translation by $s_i$. The invariance hypothesis makes $P_i$ median-preserving. Neither $P_i$ nor $P_i^2$ has a fixed point. To see this, send each generator to $1$ in the additive group $\mathbb Z$. The two sides of each braid relation have sum $3$, and the two sides of each commutation relation have sum $2$. The universal property of a presented group therefore gives a homomorphism taking $s_i$ to $1$ and $s_i^2$ to $2$. Lean decides the inequalities $t\ne 0$ for the two values $t\in\{1,2\}\subset\mathbb Z$. Both inequalities hold. Hence neither $s_i$ nor $s_i^2$ is the identity. A left translation can fix a point only if its translating element is the identity, by right cancellation.

If $j\ge i+2$, the commutation relator gives $s_i s_j=s_j s_i$ in the presented group. The permutations $P_i,P_j$ commute, so their square axes are equal. For any $i,j$, the generator of index $k=\max(i,j)+2$ exists because the group has infinitely many strands. Both $i$ and $j$ are at least two indices below $k$, so equality through $A_{P_k^2}$ shows that all square axes coincide. Let $S=A_{P_0^2}$ be this common axis. It is nonempty by the square-axis construction applied to $P_0$ with $x$ the identity braid.

Each $P_i$ and its inverse preserves $S$, because $S=A_{P_i^2}$ and both commute with $P_i^2$. The free group on these generators maps onto the presented group, and its elements are products of generators and their inverses. Thus preservation by each generator, its inverse, the identity, and compositions gives preservation under left translation by every braid. Fix $x\in S$. For any braid $y$, left translation by $yx^{-1}$ sends $x$ to $y$, so $S=B_\infty$. Because $P_0^2$ has no fixed points, its axis has the three-point median property. The order construction on this full axis now gives the required linear order. In particular, any proposed non-linear left-invariant lobster median contradicts the linearity just proved.

## Lean statements

- `OMA.S_mo_327635.IsMedian`, `IsLobster`, and `IsLinearMedian` give the median axioms, interval comparability, and existence of a linear order inducing the operation. In the same namespace, `Gen`, `braidRels`, and `BraidGroup` define the Artin presentation, with `BraidGroup ⊤` giving the infinite-strand group. `OMA.S_mo_327635.main` is the existence assertion that the checked proof refutes. [Lean statement](statement.lean)
- In namespace `BraidedLobsters`, `dir_trans`, `between_extend`, `between_chain`, and `dir_segment` establish the direction and interval rules. `axis_directions` and `axis_linear` give the direction bound and the three-point median property on an axis. `axis_overlap` is the interval comparison used in `axis_square_nonempty`, which constructs a point on the axis of the square.
- `BraidedLobsters.order_of_median_hits` constructs the order on a nonempty subset with the three-point median property. `ordered_median` identifies its median formula, and `ordered_between_iff` identifies its betweenness. The latter identification and `square_preserves_order_direction` give `subset_axis_square`. `square_axes_equal` applies that inclusion in both directions for commuting permutations.
- `BraidedLobsters.braidGen_comm` and `BraidedLobsters.braidGen_nontrivial` give the distant-generator commutation and the nonidentity of each generator and its square. `BraidedLobsters.braid_lobster_linear` proves linearity from the lobster and left-invariance hypotheses on the infinite braid group. `OMA.disproof` negates the existence assertion in `main`. [Lean proof](proof.lean)

## References

[Source problem](<https://mathoverflow.net/questions/327635>) — Joseph Van Name  
Formal statement — credited to @sullibar
