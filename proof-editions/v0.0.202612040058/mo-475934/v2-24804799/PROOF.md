# A KC counterexample to the implication from $k_1$ to $k_3$

## Source and exact scope

The MathOverflow problem asks whether the $k_1$ and $k_3$ properties are equivalent in KC spaces and considers whether a compact counterexample exists. The catalogue credits Steven Clontz for the source problem. [MathOverflow problem](https://mathoverflow.net/questions/475934) · [Math Stack Exchange cross-post](https://math.stackexchange.com/questions/4948421/)

Statement credited to @jwr404. The Lean statement comes from the upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`.

A space is **KC** if every compact subset is closed. It is a **$k_1$-space** if a subset is closed whenever its intersection with each compact subspace is closed in that subspace. It is a **$k_3$-space** if the same test using only compact Hausdorff subspaces suffices. All subspaces carry the induced topology, and compactness means the finite-subcover property without a Hausdorff requirement.

There is a space in which compact subsets are closed and tests on compact subspaces detect every failure of closedness. Some set nevertheless passes every compact Hausdorff test while failing to be closed in the space. This answers the main question negatively. The Lean claim ranges over general topological spaces. The proof supplies a compact witness, answering the compact case as well.

**Counterexample.** There are a type $X$ and a topology on $X$ with the following properties.

- For every $A\subseteq X$, if $A\cap K$ is closed in $K$ for every compact $K\subseteq X$, then $A$ is closed in $X$.
- For every compact $K\subseteq X$, the set $K$ is closed in $X$.
- There exists $A\subseteq X$ that is not closed in $X$ and for which $A\cap K$ is closed in $K$ for every compact Hausdorff $K\subseteq X$.

## Proof

### A ladder system on $\omega_2$

We use $L=\omega_2$, the set of ordinals below the second uncountable initial ordinal, and $I=\omega_1$ as an index order. Both are nonempty well-orders with no largest element. Their order cofinalities are $\aleph_2$ and $\aleph_1$, respectively, by regularity of these cardinals. Lean uses the regularity of $\aleph_1$ and the regularity of its successor cardinal, together with the cofinality formula for the order type of a regular initial ordinal. The successor-cardinal rewrite uses the Lean-checked ordinal equality $2=1+1$. The comparison of the two alephs uses the Lean-checked ordinal inequality $1<2$. In either order every countable sequence is bounded, since an unbounded range would be cofinal and have cardinality at most $\aleph_0$. Also $|I|=\aleph_1<\operatorname{cf}(L)$.

A **club** in $L$ is an unbounded subset closed under suprema in $L$ of nonempty subsets of itself. Equivalently, it contains every $d$ with a nonempty strict initial segment such that its elements below $d$ occur strictly above each $a<d$. Indeed, if a nonempty subset of the club has supremum $d$ and does not contain $d$, it has elements strictly between every $a<d$ and $d$. Conversely, if club elements below $d$ have this property and some $a<d$ exists, they form a nonempty subset with supremum $d$. We use the imported club intersection theorem in the form that an intersection of fewer than $\operatorname{cf}(L)$ clubs is club when $\operatorname{cf}(L)\ne\aleph_0$. Here $\operatorname{cf}(L)=\aleph_2$, and the families to which we apply it have at most $\aleph_1$ members. This includes binary intersections, and the empty intersection is $L$.

A **ladder** at $d$ is a strictly increasing sequence $s(0),s(1),\ldots$ below $d$ such that every $a<d$ satisfies $a\le s(n)$ for some $n$. We construct a system $S$ that assigns at most one ladder to each $d$. Its required property is that every club contains the entire range of an assigned ladder.

For a ladder $s$ at $d$, a set $C\subseteq L$, and $n\in\mathbb N$, write
$$
p_s(C,n)=\sup(C\cap[0,s(n)]).
$$
This least upper bound exists because the set of upper bounds is nonempty and has a least member in the well-order. It is at most $s(n)$ and is monotone in $C$ for inclusion. If $C$ is club and $p_s(C,n)>z$ for some $z\in L$, the defining intersection is nonempty, since the supremum of the empty set is the least element. Club closure then gives $p_s(C,n)\in C$.

Fix $z\in L$ and choose a reference ladder at every $d$ admitting one. Given $C\subseteq L$, define a system $S_{C,z}$ as follows. At a level $d>z$ with a reference ladder $s$ and with $C$ occurring strictly above each $a<d$ and below $d$, assign an increasing cofinal sequence of values $p_s(C,n)$ above $z$. At every other level leave the ladder unassigned. To see that the sequence exists, for each $a<d$ take $b\in C$ with $a<b<d$, then choose $n$ with $b\le s(n)$. This gives $a<p_s(C,n)<d$. Start above $z$ and at step $k+1$ take a value above both the preceding value and $s(k)$. This ensures strict increase and cofinality. Use choice to fix a sequence for each applicable $C,d$.

Suppose no system guesses all clubs. For every $C$ choose a club $F(C)$ containing the range of no ladder assigned by $S_{C,z}$. Recursively define
$$
C_i=\bigcap_{j<i}\bigl(C_j\cap F(C_j)\bigr),\qquad i\in I.
$$
The intersection theorem makes each $C_i$ a club and also makes $C_* = \bigcap_{i\in I} C_i$ a club. Choose a strictly increasing sequence $(a_n)$ in $C_*$ above $z$ by unboundedness and let $d=\sup_n a_n$. The sequence is bounded in $L$, and $a_n<a_{n+1}\le d$ for all $n$. Every $x<d$ is strictly below some $a_n$, since otherwise $x$ would be an upper bound. Thus $d>z$ admits a ladder, and each $C_i$ has points strictly between every $x<d$ and $d$.

Use the same reference ladder $s$ at $d$ for all $C_i$. For each $n$, the values $p_s(C_i,n)$ are nonincreasing with $i$ and reach their minimum at some $i_n$, by well-ordering of $L$. Choose an upper bound $i\in I$ for the countable set of $i_n$. Then all coordinates at any $j\ge i$ equal those at $i$. Choose $j>i$. Every value of the ladder that $S_{C_i,z}$ assigns at $d$ is $p_s(C_i,n)>z$ for some $n$. It equals $p_s(C_j,n)$ and hence belongs to $C_j$ by club closure. Since $C_j\subseteq F(C_i)$, this ladder lies entirely in $F(C_i)$, a contradiction. Fix a system $S$ with the required property.

### The two points at each level

Let $Y=L\times\{0,1\}$. Write $[0,d)$ for the levels strictly below $d$ and $[0,d]$ for the levels at most $d$. Call a set of levels *bounded below $d$* if it is empty or contained in $[0,a]$ for some $a<d$.

We specify the sets $E$ of levels that may be excluded at a point $(d,b)$. The corresponding basic set is
$$
U((d,b),E)=\{(d,b)\}\cup\{(a,c):a<d,\ a\notin E,\ c\in\{0,1\}\}.
$$
At a level $d$ with no assigned ladder, side $0$ may exclude the empty set or $[0,a]$ for any $a<d$. Side $1$ may exclude those same sets and also $[0,d)$.

At a level $d$ with a ladder $s=S(d)$, set $m(a)=\min\{n:a\le s(n)\}$ for $a<d$. Use the pairing bijection between $\mathbb N$ and $\mathbb N\times\mathbb N$ from Lean, with the first coordinate as the row of an index. The permitted exclusions are the sets $\{a<d:m(a)\in W\}$ for the following choices of $W$.

- On side $0$, $W$ has finite intersection with each row.
- On side $1$, $W$ meets only finitely many rows.

Here $m(a)\le n$ if and only if $a\le s(n)$. In particular, $m$ is nondecreasing and $m(s(n))=n$. A set of levels below $d$ is bounded below $d$ exactly when its image under $m$ is finite. A bound $a<d$ bounds the indices by $m(a)$, and a finite set of indices is bounded by some $n$, so that $s(n)<d$ bounds the levels.

The exclusions satisfy the following properties.

1. The empty set is permitted on both sides, and each side is closed under finite unions. This follows from the nesting of initial segments at levels without ladders and the two finiteness conditions at levels with ladders.
2. On either side, every $[0,a]$ with $a<d$ is contained in a permitted exclusion. At a ladder level use all indices through $m(a)$, a finite set permitted on both sides.
3. If $E$ is permitted at $(d,b)$ and $a<d$ lies outside $E$, then $E\cap[0,a)$ is bounded below $a$. Without a ladder, such an $E$ is empty or is an initial segment ending strictly before $a$. With a ladder, every $x\in E\cap[0,a)$ has $m(x)<m(a)$ by monotonicity and $m(a)\notin W$. If $m(a)=0$ the intersection is empty. If $m(a)=n+1$, every such $x$ is at most $s(n)$, and $s(n)<a$ by the definition of $m(a)$.
4. Two exclusions at $d$ on opposite sides have intersection bounded below $d$. Without a ladder the exclusion on side $0$ is already bounded below $d$. With a ladder, the two index sets have finite intersection, since only finitely many rows meet the side-$1$ set and the side-$0$ set meets each of them finitely.
5. Suppose $T\subseteq[0,d)$ intersects every exclusion on the opposite side to $b$ in a set bounded below $d$. Then some exclusion on side $b$ contains $T$. Without a ladder, side $1$ can exclude the whole strict initial segment, and for side $0$ the test against that segment shows $T$ is bounded below $d$. With a ladder, for each opposite index set $W$, the intersection $m(T)\cap W$ is the image under $m$ of the intersection of $T$ with the exclusion defined by $W$. It is finite by the boundedness assumption. For side $0$, testing against whole rows proves that $m(T)$ meets each row in a finite set. For side $1$, choose one member of $m(T)$ in every row it meets. These chosen indices form an opposite index set, so their intersection with $m(T)$ is finite. Thus $m(T)$ meets only finitely many rows. In either case use $W=m(T)$ to exclude $T$.

Declare a subset open if it contains one such basic set at each of its points. Property 1 gives the whole space and closure under finite intersections, and the pointwise condition gives closure under arbitrary unions. To see that a basic set is open, consider a lower point $(a,c)$ in it. Property 3 bounds the excluded levels below $a$, and properties 1 and 2 allow an exclusion there covering all those levels. The resulting basic set at $(a,c)$ stays inside the original one.

We will also use this consequence of the ladder system. For every club $C$ in $L$, some $d$ has the property that for any two opposite exclusions $E,F$ at $d$, there is $a\in C$ with $a<d$ and $a\notin E\cup F$. Choose $d$ with a ladder whose range is contained in $C$. The pairing bijection gives infinitely many rows, each infinite. Choose a row missed by the side-$1$ index set and then an index $n$ in that row outside the side-$0$ index set. The level $s(n)$ works because its index is $n$.

### Compact subsets and closed Hausdorff subsets of $Y$

Put $P_d=[0,d]\times\{0,1\}$. Each $P_d$ is open because each basic set at a point of $P_d$ stays at or below that point's level. It is closed by property 2, which lets any higher point exclude all of $[0,d]$.

Each $P_d$ is compact by well-founded induction. In an open cover, choose one member around each of the two points at $d$ and a basic set inside each chosen member. The uncovered levels must lie in the intersection of the two exclusions. By property 4 this intersection is either empty or bounded by $a<d$. In the second case the cover restricts to a cover of the compact $P_a$, so finitely many additional members suffice. The open cover of $Y$ by the $P_d$ has no finite subcover, since any finite set of levels has a strict upper bound. Thus $Y$ is noncompact. To verify $k_1$, suppose that $A\cap K$ is relatively closed for each compact $K$. For each $(d,b)\notin A$, the set $P_d\setminus A$ is a relatively open neighborhood and is open in $Y$ because $P_d$ is open.

To prove KC, let $K\subseteq Y$ be compact and $p=(d,b)\notin K$. Let $T$ be the set of levels below $d$ represented in $K$. For any exclusion $E$ on side $1-b$ at $d$, consider
$$
H=(K\cap P_d)\setminus U((d,1-b),E).
$$
It is compact, as the intersection of $K$ with closed sets, and lies strictly below level $d$. Indeed, $p\notin K$ and the other point of level $d$ is in the basic set being removed. The open cover of $H$ by the $P_a$ for $a<d$ has a finite subcover. If there are members in that subcover, the largest of their levels bounds the levels of $H$ below $d$. If the subcover is empty, $H$ is empty. Every level in $T\cap E$ is represented in $H$. Property 5 therefore gives an exclusion at $p$ containing $T$, and its basic set misses $K$. This makes $K$ closed.

Next let $B\subseteq Y$ be closed and Hausdorff in its subspace topology. If its levels are bounded, $B$ is a closed subset of some compact $P_d$ and is compact. Otherwise let $C$ be its unbounded set of levels. To see that $C$ is club, suppose $d$ has a nonempty strict initial segment and $C$ occurs strictly above each $a<d$ and below $d$. If $d\notin C$, both points at $d$ have basic neighborhoods disjoint from $B$. Every level of $C$ below $d$ then lies in both exclusions. Property 4 makes that intersection empty or bounded below $d$, contradicting the hypothesis on $C$.

Apply the consequence of ladder guessing to this club and take its level $d$. Both points of level $d$ must lie in $B$. If one did not, take a basic neighborhood disjoint from $B$ and use the empty exclusion at the opposite point. Guessing gives a level in $C$ below $d$ outside the chosen exclusion, so the neighborhood meets $B$. Given a pair of basic neighborhoods of the two points, guessing gives a level in $C$ outside both exclusions, so each point of $B$ at that level belongs to both neighborhoods. Every relatively open neighborhood in $B$ comes from an ambient open set, so the two points cannot have disjoint neighborhoods in $B$. This contradicts Hausdorffness. Thus every closed Hausdorff subspace of $Y$ is compact. In particular this gives the compactness condition on closed Hausdorff locally compact subspaces used in the compactification step.

### The compact counterexample

Take $X=Y\cup\{\infty\}$ with the one-point compactification topology. The copy of $Y$ is open and has its original topology. A set containing $\infty$ is open precisely when its complement in $Y$ is closed and compact. These are the imported one-point compactification facts used in Lean, valid for the topology on an arbitrary base space. In particular a subset of the copy of $Y$ is closed in $X$ exactly when it is closed and compact in $Y$. The space $X$ is compact because a member of an open cover containing $\infty$ has compact complement, which is covered by finitely many more members. It is $k_1$ by using $X$ itself as a compact test.

To show $X$ is KC, let $K\subseteq X$ be compact. If $\infty\notin K$, then $K$ is compact in $Y$ by the subspace embedding and closed there by KC. The closedness criterion just given makes it closed in $X$. If $\infty\in K$, put $B=K\cap Y$. For each compact $D\subseteq Y$, the set $D$ is closed in $Y$ by KC and hence closed in $X$ by the same criterion. Thus $K\cap D$ is compact in $X$, and the embedding of $Y$ makes it compact in $Y$. It is closed in $Y$ by KC and in $D$ by restriction. These are the compact tests of $B$ in $Y$, so $B$ is closed in $Y$ by $k_1$. The complement of $K$ is then open in the open subspace $Y$, and hence open in $X$.

Finally take $A=Y\subseteq X$. It is not closed in $X$ because $Y$ is noncompact. For a compact Hausdorff subspace $K$ of $X$, the set $B=K\cap Y$ is closed in $Y$, since $X$ is KC. It is also an open subspace of $K$ with the same induced topology, so it is Hausdorff and locally compact. Here Lean uses the standard facts that compact Hausdorff spaces are locally compact and open subspaces inherit local compactness. By the property of $Y$ proved above, $B$ is compact. Its inclusion into $X$ is continuous, so its image is compact in $X$ and closed by KC. Restricting to $K$ shows that $A\cap K$ is closed in $K$. This proves that $X$ fails the $k_3$ test.

## Lean statements

- `OMA.S_mo_475934.IsKC`, `OMA.S_mo_475934.IsK1Space`, and `OMA.S_mo_475934.IsK3Space` define the three properties. `OMA.S_mo_475934.main` asserts the existence of a type in Lean's `Type` and a topology making it a KC $k_1$-space that fails $k_3$. [Lean statement](statement.lean)
- `Mo475934.club_guessing_abstract` proves existence of a guessing ladder system in well-orders under the countable boundedness and cofinality hypotheses used above. `Mo475934.clippedSystem_spec` describes its intermediate systems, and `Mo475934.stabilizes` gives a common stabilization stage for all coordinates.
- `Mo475934.ladderLayout` supplies the neighborhood exclusions, and `Mo475934.ladder_guesses` transfers ladder guessing into the common-level property of the basic sets. `Mo475934.compact_of_bounded_prefix` proves compactness of the initial segments and `Mo475934.layout_kc` proves KC. `Mo475934.sufficient_layout` uses these facts to obtain a noncompact $k_1$ KC base with the required compactness property for closed Hausdorff locally compact subspaces.
- `Mo475934.onePoint_kc` proves that the compactification of a $k_1$ KC space is KC. `Mo475934.onePoint_not_k3` proves failure of $k_3$ under the noncompactness and subspace hypotheses, and `Mo475934.k1_of_compact` supplies $k_1$. `Mo475934.sufficient` combines these steps.
- `Mo475934.ordinal_layout` verifies the order hypotheses for $\omega_1$ and $\omega_2$ and applies the construction. `OMA.solution` has the type of `OMA.S_mo_475934.main` and supplies its proof. [Lean proof](proof.lean)
