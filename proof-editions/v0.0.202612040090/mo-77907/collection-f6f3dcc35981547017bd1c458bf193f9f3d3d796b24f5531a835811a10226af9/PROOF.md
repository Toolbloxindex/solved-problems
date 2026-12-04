# Regrouping and lexicographic powers of finite symmetric complete-graph colorings with a common monochromatic clique bound, including a three-to-two-color family from a 16-vertex seed

## Source and exact scope

In the MathOverflow problem *Constructive lower bounds for multicolor Ramsey numbers*, Vor asks for constructions or references relating Ramsey lower bounds with different numbers of colors. The complete-graph example asks how to turn a lower-bound witness into one with fewer colors and a larger forbidden monochromatic clique. Vor also invites analogues for other graph classes, such as complete bipartite graphs. [MathOverflow problem](https://mathoverflow.net/questions/77907)

The proof uses the statement credited to @Venkat-RJ at upstream commit `3e76d417c9f939fd63e52ddfcbe03eb427fdcda4`. It addresses Vor’s complete-graph color-reduction example by regrouping colors and taking lexicographic powers.

Start with a finite symmetric complete-graph coloring and a common upper bound on clique sizes in its original colors. Choose any map to a new palette, any label from that palette for the diagonal, and any nonnegative word length. The resulting word coloring is symmetric, and its vertex count is the original count raised to the word length. In each new color, the largest clique size is the corresponding size after regrouping raised to that same power. The theorem also gives a recursive upper bound using the common bound and the number of original colors mapped to that label. The 16-vertex Greenwood–Gleason seed has no monochromatic triangle in its three original colors. The length-$t$ power of its two-color regrouping is symmetric on $16^t$ vertices, and the colors labeled false and true have largest clique sizes $2^t$ and $5^t$, respectively. [Greenwood and Gleason](https://doi.org/10.4153/CJM-1955-001-4)

Write $[m]=\{0,\ldots,m-1\}$, with $[0]=\varnothing$. A coloring is a function on pairs of vertices, and symmetry makes it a coloring of unordered edges. Only distinct vertices impose a color condition. A set is a clique of color $c$ if every pair of distinct vertices in it has color $c$. The empty set and singletons satisfy this condition for every color. Write $\omega_c(h)$ for the maximum size of a clique of color $c$ in a finite coloring $h$.

For a map $g$ on colors, let $f_g(x,y)=g(f(x,y))$. Write $P_t(h,d)$ for the coloring on words of length $t$ in which distinct words get their color from $h$ on the entries at the first differing coordinate. Equal words get the diagonal label $d$, and at $t=0$ the only vertex is the empty word. Define
$$
\begin{aligned}
T(0,b)&=T(a,0)=0,\\
T(a+1,b+1)&=1+T(a,b+1)+T(a+1,b),\\
B(0,s)&=1,\\
B(q+1,s)&=T(s,B(q,s)).
\end{aligned}
$$

For the seed $b$ on $[16]$, regard each vertex as a four-bit word and take the bitwise exclusive-or of the two vertices. Assign color $0$ to results in $\{1,2,4,8,15\}$, color $1$ to results in $\{3,5,7,10,11\}$, and color $2$ to every other result, including zero on the diagonal. Let $m$ be its regrouping with color $0$ sent to $\mathrm{false}$ and colors $1$ and $2$ sent to $\mathrm{true}$.

**Theorem.** Let $r,k_1,k_2,s$ be nonnegative integers. Let $f:[r]\times[r]\to[k_1]$ be symmetric, and suppose every clique of every color in $f$ has size at most $s$. For every color map $g:[k_1]\to[k_2]$, label $d\in[k_2]$, and integer $t\ge 0$, the coloring $P_t(f_g,d)$ is symmetric and has $r^t$ vertices. For every $c\in[k_2]$,
$$
\omega_c(P_t(f_g,d))=\omega_c(f_g)^t\le B(|g^{-1}(\{c\})|,s)^t.
$$
In addition, for every $c\in[3]$, every clique of color $c$ in $b$ has size at most $2$. For every nonnegative integer $t$, the coloring $P_t(m,\mathrm{false})$ is symmetric, has $16^t$ vertices, and satisfies
$$
\omega_{\mathrm{false}}(P_t(m,\mathrm{false}))=2^t,
\qquad
\omega_{\mathrm{true}}(P_t(m,\mathrm{false}))=5^t.
$$
Here $x^0=1$ also for $x=0$.

## Proof

### Bounding a regrouped color

Suppose $S$ is a finite set and $P$ is a symmetric relation on it. Assume that a subset whose distinct pairs all satisfy $P$ has size at most $a$, and one whose distinct pairs all satisfy $\neg P$ has size at most $b$. We prove $|S|\le T(a,b)$ by induction on $a$, and for each positive $a$ by induction on $b$. If either bound is zero, a vertex of $S$ would form a singleton violating that bound. Thus $S$ is empty in either base case.

For bounds $a+1,b+1$, an empty $S$ satisfies the inequality immediately. Otherwise choose $v\in S$. Partition $S\setminus\{v\}$ into $A$, where $P(v,x)$ holds, and $D$, where it fails. A subset of $A$ whose pairs satisfy $P$ can be enlarged by $v$ because all the new pairs satisfy $P$ by the definition of $A$ and symmetry. It therefore has size at most $a$ before enlargement. The $\neg P$ bound on $A$ remains $b+1$ by inclusion in $S$. On $D$ the $P$ bound remains $a+1$, and the $\neg P$ bound drops to $b$ by adjoining $v$, since the complement of a symmetric relation is symmetric. The two induction hypotheses give $|A|\le T(a,b+1)$ and $|D|\le T(a+1,b)$. Adding these bounds and the vertex $v$ gives precisely $T(a+1,b+1)$.

Now let $J$ be a set of $q$ original colors, and suppose every edge on a subset $S$ has its original color in $J$. We show $|S|\le B(q,s)$ by induction on $q$. If $q=0$, two distinct vertices of $S$ would give an edge with color in the empty set, so $|S|\le 1$. For the step, write $J=\{j\}\cup J'$ with $j\notin J'$ and $|J'|=q$. On $S$ apply the two-relation bound to $P(x,y)$ defined by $f(x,y)=j$. It is symmetric by symmetry of $f$. A $P$-clique has at most $s$ vertices by the hypothesis on $f$. A $\neg P$-clique has all its edge colors in $J'$, so the induction hypothesis bounds its size by $B(q,s)$. Thus $|S|\le T(s,B(q,s))=B(q+1,s)$.

In a clique of color $c$ for $f_g$, every original edge color belongs to $g^{-1}(\{c\})$. Applying the palette bound to each such clique gives $\omega_c(f_g)\le B(|g^{-1}(\{c\})|,s)$.

### Clique sizes in word powers

For colorings $h$ on $V$ and $j$ on $W$ with the same color labels, define their product on $V\times W$ by using $h$ on pairs with different first coordinates and $j$ on the second coordinates when the first coordinates agree. Let $S$ be a clique of color $c$ in the product. Its projection to $V$ is a clique of color $c$ for $h$, because two different first coordinates can be lifted to a pair of vertices in $S$ whose edge uses $h$. In each fiber of the projection, the second coordinates form a clique of color $c$ for $j$, because all edges within the fiber use $j$. Projection to the second coordinate is injective within a fiber. Summing over the fibers gives $|S|\le\omega_c(h)\omega_c(j)$.

Each factor has a maximum clique because its family of cliques is finite and contains the empty set. The Cartesian product of two maximum cliques of color $c$ is itself a clique of color $c$. For distinct product vertices with equal first coordinates, the second coordinates are distinct and give color $c$ in $j$. For vertices with different first coordinates, those coordinates give color $c$ in $h$. The Cartesian product has size $\omega_c(h)\omega_c(j)$, proving the exact product formula.

At length zero the word coloring has one vertex and maximum clique size one in every color, regardless of $d$. A word of length $t+1$ consists of a first entry and a word of length $t$, and its coloring is the product just analyzed. Counting the words and applying the exact product formula inductively give $|V|^t$ vertices and $\omega_c(h)^t$ as the maximum clique size in color $c$. If $h$ is symmetric, swapping two words keeps their first differing coordinate and preserves the color there. On the diagonal the value is $d$, so the word coloring is symmetric on all pairs. Since $f_g$ is symmetric by symmetry of $f$, these results apply with $h=f_g$. Raising the palette bound to the nonnegative integer power $t$ gives the general inequality.

### The 16-vertex construction

The finite checks use a recursion on a list $L$ of candidate vertices with a Boolean edge test $p$ and a recursion parameter $n$. Write its value as $C_p(n,L)$. It is zero when $n=0$ or $L$ is empty. Otherwise, write the list as a head vertex $v$ followed by a tail $L'$. Let $L'_v$ be the list obtained by retaining each entry $x$ of $L'$ with $p(v,x)=\mathrm{true}$. Then
$$
C_p(n+1,v::L')=\max\bigl(C_p(n,L'),\ 1+C_p(n,L'_v)\bigr).
$$

If $|L|\le n$, then $C_p(n,L)$ bounds the size of every set of vertices drawn from $L$ whose ordered distinct pairs all pass $p$. To prove this by induction on $n$, observe that the candidate set must be empty if $n=0$ or if the list is empty. In the recursive step, a set omitting $v$ is contained in the tail. A set containing $v$ leaves, after removing $v$, a set in the filtered tail, since each remaining $x$ passes $p(v,x)$. The pair condition is inherited in either case. Both tails have length at most the reduced parameter, so the two branches bound the corresponding set sizes by induction.

Lean machine-checked the following tests with `decide`.

- With $L=(0,1,\ldots,15)$ and $n=16$, for each $c\in\{0,1,2\}$ the test $p(x,y)=[b(x,y)=c]$ gives $C_p(16,L)\le 2$. With the same list and parameter, the test $p(x,y)=[m(x,y)=\mathrm{true}]$ gives $C_p(16,L)\le 5$. Here the brackets denote the Boolean truth value.
- For each $j\in\{0,1,2\}$, the check verifies that if $j$ merges to $\mathrm{false}$ then $j=0$.
- For $\{0,1\}\subseteq[16]$, the check verifies cardinality $2$ and color $\mathrm{false}$ on every ordered pair of distinct members. For $\{0,3,5,9,14\}\subseteq[16]$, it verifies cardinality $5$ and color $\mathrm{true}$ on every ordered pair of distinct members.

The recursion bound applies because the list has length 16 and contains every vertex. Its first tests give the asserted bound on every original color and the upper bound of $5$ for $\mathrm{true}$. A clique in $\mathrm{false}$ is a clique in original color $0$ by the merge check, so its size is at most $2$. The two checked sets attain the bounds. Bitwise exclusive-or is commutative, which makes the seed and its regrouping symmetric. Applying the word-power formulas to the regrouped seed proves the remaining assertions.

### Ramsey lower bounds for complete graphs

Let $R_k(n)$ be the least complete-graph order forcing a monochromatic clique of size $n$ in every $k$-coloring. Suppose $f$ on $r$ vertices witnesses $R_{k_1}(n_1)>r$, where $n_1\ge 1$. Then every monochromatic clique has size at most $s=n_1-1$, since any larger clique contains an $n_1$-vertex clique. Choose a palette size $1\le k_2<k_1$, a color map $g:[k_1]\to[k_2]$, a diagonal label $d\in[k_2]$, and a word length $t\ge 1$. Set
$$
M=\max_{c\in[k_2]} B(|g^{-1}(\{c\})|,s)^t,
\qquad n_2=\max(n_1+1,M+1).
$$
The word coloring is explicit and every monochromatic clique in it has size at most $M$. It therefore witnesses $R_{k_2}(n_2)>r^t$, with fewer colors and $n_2>n_1$.

The seed witnesses $R_3(3)>16$. For every $t\ge 1$, the largest monochromatic clique in the regrouped power has size $5^t$, so the power witnesses $R_2(5^t+1)>16^t$. The forbidden size satisfies $3<5^t+1\le 16^t$.

## Lean statements

- `OMA.S_mo_77907.main` states the general regrouping and powering result, the three-color seed bound, and the exact two-color family. `OMA.solution` proves that same proposition. [Lean statement](statement.lean) · [Lean proof](proof.lean)
- `PairwiseOn` and `Mono` impose the pair condition on distinct vertices. `cliqueNumber` is the maximum clique size, including the empty clique. `two` and `bucketBound` define $T$ and $B$. `regroup`, `productColor`, `Words`, and `powerColor` define the color map, product coloring, word space, and word coloring. `base`, `merge`, and `merged` define the concrete seed and regrouping.
- `ramsey_insert` and `ramsey_neighbor_bound` justify adjoining a vertex and lowering the clique bound in its neighborhood. `ramsey_two` proves the two-relation bound, and `ramsey_palette` iterates it over a set of original colors.
- `card_le_clique`, `clique_le_of_bound`, and `clique_attained` give the finite maximum properties used by `clique_product` to prove the exact product formula. `ramsey_words_card`, `ramsey_power_symm`, and `clique_power` give the word count, symmetry, and exact clique sizes.
- `cliqueCap` is the list recursion and `cliqueCap_upper` proves its upper-bound property. `base_cap` and `merged_cap` carry out the recursion checks. `base_clique_bound` bounds all three original colors, and `merged_false_clique` and `merged_true_clique` prove the exact sizes in the two regrouped colors.
