# For sheaves of sets on discrete spaces, singleton restriction gives a product on every open set, with a two-point counterexample to the coproduct formula

## Source and exact scope

The MathOverflow problem asks why a passage on page 80 of *Sheaves in Geometry and Logic* gives a coproduct formula for sections and whether the product of the sections over the singleton opens is the correct formula. Bonan Su is credited with cataloguing the source problem. [MathOverflow problem](https://mathoverflow.net/questions/461162)

The Lean statement comes from the upstream repository at commit `e74442e67de5bc7e672773b61b263c0303e3edb6` (statement credited to @marcusbuffett). In this setting, a presheaf of sets assigns a set $F(U)$ to each open $U$ and has restriction maps $F(U)\to F(V)$ for inclusions $V\subseteq U$. Discreteness makes each singleton an open set. The product consists of families with one section over each singleton, and the coproduct is the disjoint union whose elements are tagged by the point indexing their singleton.

For a sheaf of sets on a discrete space, a section over any open set is uniquely specified by choosing a section over each singleton inside it. The constant one-point sheaf on a two-point discrete space has one section over the whole space, and the disjoint union of its singleton sections has two elements.

**Theorem.** Fix arbitrary universe levels $u$ for the space and $v$ for the section sets. For every discrete topological space $X$ in universe $u$, every presheaf $F$ of sets in universe $v$ on $X$ satisfying the sheaf condition, and every open $U\subseteq X$, the map
$$
F(U)\longrightarrow \prod_{x\in U} F(\{x\}),\qquad
t\longmapsto (t|_{\{x\}})_{x\in U}
$$
is bijective. The universal claim that $F(U)$ is in bijection with $\coprod_{x\in U}F(\{x\})$ for all such $X$, $F$, and $U$ is false.

## Proof

### Gluing sections along an open cover

Lean's sheaf hypothesis gives the sheaf condition on the site of opens after applying the functor of maps from any fixed test object in the target category. Take the test object to be the one-point set. Evaluation at its unique point gives a bijection from maps into $F(V)$ to elements of $F(V)$ for each open $V$. Its inverse sends an element to the constant map with that value. Evaluation commutes with restriction because the maps between test-object hom sets are given by postcomposing with the restrictions of $F$. These bijections therefore give a natural isomorphism. The sheaf condition for the presheaf of maps transfers across this isomorphism to the presheaf of sections.

Let $(A_i)_{i\in I}$ be opens contained in an open $V$ with $\bigcup_{i\in I}A_i=V$. The presieve of the cover consists of the inclusions $A_i\hookrightarrow V$. The sieve it generates also contains inclusions obtained by factoring through those opens. It is covering in the Grothendieck topology of opens, since each point of $V$ belongs to some $A_i$, and the inclusion of that $A_i$ belongs to the generated sieve. The imported equivalence between the sheaf condition for a presieve and for its generated sieve thus gives the sheaf condition for these inclusions. In the formulation for an indexed family of arrows, a family $s_i\in F(A_i)$ is compatible if the restrictions of $s_i$ and $s_j$ to every open $W\subseteq A_i\cap A_j$ agree. Such a family has a unique section $t\in F(V)$ with $t|_{A_i}=s_i$ for each $i$.

Apply gluing to the empty cover of the empty open. The empty family of sections is compatible, so it has a unique gluing. Since every section over the empty open restricts to the empty family, any two such sections are equal.

### The singleton cover

Fix a discrete space $X$, a sheaf of sets $F$ on it, and an open $U$. For each $x\in U$, let $A_x=\{x\}$. Discreteness makes $A_x$ open, and membership of $x$ in $U$ gives $A_x\subseteq U$. These opens cover $U$ because each $x\in U$ belongs to its own singleton. For distinct $x,y\in U$, a point in $A_x\cap A_y$ would equal both $x$ and $y$, so the intersection is empty.

Take an arbitrary family $s=(s_x)_{x\in U}$ with $s_x\in F(A_x)$. To check compatibility, take points $x,y\in U$ and an open $W$ with inclusions into both $A_x$ and $A_y$. If $x=y$, the two maps from $W$ to that singleton are equal because there is at most one inclusion between two opens. Hence the two restrictions of the same section agree. If $x\ne y$, then $W$ lies in the empty intersection and is itself empty. The two restrictions agree by uniqueness of sections on the empty open.

Gluing along the singleton cover gives a unique section over $U$ with the prescribed restrictions. Pointwise equality of the restrictions is equality of the indexed families. Existence for each family gives surjectivity, and two sections with the same family are equal by uniqueness. This proves bijectivity, including when $U$ is empty.

### Counterexample to the coproduct formula

Let $X$ be the two-point discrete space with points labelled $\mathrm{false}$ and $\mathrm{true}$, and take $U=X$. Let $F$ be the constant presheaf at the one-point set $\{*\}$, with every restriction the identity. The one-point set is terminal in the category of sets, so this is a sheaf by the imported result that a presheaf constant at a terminal object satisfies the sheaf condition. Lean uses a universe lift of the Boolean type for $X$ and the one-point type in universe $v$ for $F$, so the example applies at the stated universe levels.

The set $F(U)$ has just one element. In the disjoint union there are two elements $(\mathrm{false},*)$ and $(\mathrm{true},*)$, one from each singleton. If there were a bijection from $F(U)$ to the disjoint union, its inverse would send these two elements to equal sections of $F(U)$. Injectivity of the inverse would make the two tagged elements equal. Taking their point labels would then give $\mathrm{false}=\mathrm{true}$, which is impossible since these are distinct Boolean constructors. This refutes the universal coproduct assertion.

## Lean statements

- `OMA.S_mo_461162.pointOpen` forms the open singleton of a point in a discrete space. `OMA.S_mo_461162.pointRestrictions` sends a section over an open set to its family of singleton restrictions.
- `OMA.S_mo_461162.main` states the conjunction of the universal bijectivity of singleton restriction and the negation of the universal coproduct assertion. [Lean statement](statement.lean)
- `concrete_sheaf` obtains the sheaf condition on sections by evaluating maps from a one-point type. `cover_gluing` gives unique gluing for a compatible family along an indexed open cover. `bot_subsingleton` deduces that any two sections over the empty open are equal.
- `point_cover` shows that singleton opens cover the given open set. `point_inf` shows that distinct singleton opens have empty intersection. `point_bijective` uses these facts to prove bijectivity of singleton restriction.
- `punit_isSheaf` gives the sheaf condition for the constant presheaf at the one-point type. `coproduct_fails` uses that sheaf on the two-point space to refute the universal coproduct assertion.
- `OMA.solution` proves both conjuncts of `OMA.S_mo_461162.main`. [Lean proof](proof.lean)

## References

[Source problem](<https://mathoverflow.net/questions/461162>) — Bonan Su  
Formal statement — credited to @marcusbuffett
