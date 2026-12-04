# For colimits of countable monic sequences in categories with pullbacks, the van Kampen condition only needs comparisons with adjacent pullback squares

## Source and exact scope

Mike Shulman’s 2012 MathOverflow problem asks for the name of an exactness property of categories with pullbacks and colimits of countable sequences of monomorphisms. A 2012 comment gives the name “exhaustive,” a follow-up specifies $\omega$-exhaustive or countably exhaustive, and the 2019 answer gives the term “exhaustive.” [MathOverflow problem](https://mathoverflow.net/questions/93567) · [2012 comment](https://mathoverflow.net/questions/93567#comment245511_93567) · [2012 follow-up](https://mathoverflow.net/questions/93567#comment245828_93567) · [2019 answer](https://mathoverflow.net/a/326590)

The Lean statement comes from upstream commit `bae13e702bc14de9952c312ffa14ae91d061e711` (statement credited to @marcusbuffett).

The supporting result concerns a fixed colimit of a countable sequence with monic successor maps in a category with pullbacks. Its van Kampen property amounts to the following test. For each compatible comparison whose squares at successive stages are pullbacks, the upper cocone is a colimit exactly when all the squares along the cocone legs are pullbacks. The source property requires this test for every such colimit in a category where all countable monic sequences have colimits. The theorem assumes the chosen bottom colimit.

View $\mathbb N$ as the category with one arrow $m\to n$ when $m\le n$. For a functor $A\colon\mathbb N\to C$, write $A_n=A(n)$ and $A_{mn}$ for its map on that arrow. Write $a_\infty$ for the vertex of a cocone $a$ and $a_n\colon A_n\to a_\infty$ for its legs. Use the same notation for $B$ and $b$.

**Theorem.** Let $C$ be a category with pullbacks and $A\colon\mathbb N\to C$ a functor whose maps $A_{n,n+1}$ are monomorphisms. Fix a cocone $a$ on $A$ with a colimit structure. Then $a$ is a van Kampen colimit if and only if the following condition holds.

For every functor $B\colon\mathbb N\to C$, cocone $b$ on $B$, natural transformation $\alpha\colon B\to A$, and morphism $f\colon b_\infty\to a_\infty$, assume that $a_n\circ\alpha_n=f\circ b_n$ for every $n$ and that the square with top $B_{n,n+1}$, bottom $A_{n,n+1}$, and sides $\alpha_n$ and $\alpha_{n+1}$ is a pullback for every $n$. Then $b$ admits a colimit structure if and only if for every $n$ the square with top $b_n$, bottom $a_n$, and sides $\alpha_n$ and $f$ is a pullback.

## Proof

The definition of a van Kampen colimit uses the same comparisons $(B,b,\alpha,f)$ and the same compatibility equation as the theorem. Its hypothesis on $\alpha$ requires the square with top $B_{mn}$, bottom $A_{mn}$, and sides $\alpha_m$ and $\alpha_n$ to be a pullback for every arrow $m\to n$. Under that hypothesis, it requires the same equivalence between the existence of a colimit structure on $b$ and the pullback condition on every cocone-leg square.

Assume the adjacent squares are pullbacks. Fix $m$ and prove by induction on $m\le n$ that the square for $m\to n$ is a pullback. When $n=m$, both horizontal maps are identities, since the unique arrow $m\to m$ is the identity and functors preserve identities. A compatible pair of maps to the upper-right and lower-left objects lifts uniquely by taking the given map to the upper-right object as the map to the upper-left object. Compatibility ensures that its composite with $\alpha_m$ is the given map to the lower-left object.

For the step from $k$ to $k+1$, paste the pullback for $m\to k$ from the induction hypothesis with the assumed pullback for $k\to k+1$. Given a compatible pair of maps to the outer upper-right and lower-left objects, compose the latter map with the bottom map of the left square to obtain a map to the lower-middle object. The right pullback gives a unique lift to the upper-middle object. The left pullback then gives a unique lift to the upper-left object. The two uniqueness statements give uniqueness for the outer rectangle. The composite $m\to k\to k+1$ is the unique arrow $m\to k+1$, so functoriality identifies the horizontal composites with $B_{m,k+1}$ and $A_{m,k+1}$. Every arrow $m\to n$ is represented by its inequality $m\le n$, so this proves the required pullback condition on all arrows.

If $a$ is van Kampen, take a compatible comparison with adjacent pullback squares. The induction supplies the pullback hypothesis on every arrow, so the van Kampen condition gives the stated equivalence for $b$. Conversely, suppose the stated test holds and take a comparison in the definition of a van Kampen colimit. Its pullback hypothesis on every arrow includes each successor arrow $n\to n+1$. The test gives the equivalence required by the definition.

The induction and the two implications use only the category structure. The comparison hypotheses supply the pullbacks used in pasting, and the given colimit and monomorphism assumptions place the theorem in the setting of the source problem.

## Lean statements

- `OMA.S_mo_93567.main` states the equivalence for a given colimit cocone on a sequence of monomorphisms in a category with pullbacks. Lean writes the assertion that $b$ admits a colimit structure as `Nonempty (IsColimit b)`. [Lean statement](statement.lean)
- The private lemma `mo93567_pullback_of_le` proves that adjacent pullback squares for a natural transformation of sequences imply the pullback square for every $m\le n$. The proof uses the horizontal identity square and horizontal pullback pasting.
- `OMA.solution` proves the type of `OMA.S_mo_93567.main` by applying that induction in one direction and restricting to successor arrows in the other. [Lean proof](proof.lean)
