# Type $A_2$ counterexample at $c=(0\,1\,2)$ to realizing the positive-root order on reflections by a partial order invariant under conjugation by $c$

## Source and exact scope

The 2016 MathOverflow problem, credited in the catalogue to Jeanne Scott, asks for a systematic way to realize the positive-root poset of a Dynkin or affine Dynkin diagram on the Weyl-group reflections using a chosen Coxeter element. The asker clarifies that the order on roots compares their differences by nonnegative integral combinations of simple roots, and asks to obtain the poset of order ideals from the Coxeter interval alone. [Source problem](https://mathoverflow.net/questions/236501) · [Request for a systematic construction](https://mathoverflow.net/questions/236501#comment585174_236501) · [Clarification about order ideals](https://mathoverflow.net/questions/236501#comment585310_236501)

Statement from LeftToSolve's open-math-agents repository (commit f1ed72bf6de0ad647955bde740bfd5f03774a60e). In type $A_2$ with $c=(0\,1\,2)$, the interval consists of its two endpoints and the three reflections. Conjugation by $c$ rotates those reflections. Every partial order on them preserved by that rotation has eight downward-closed subsets. The positive-root order has five. The specified labeling does put the positive-root order on the reflections, and the proof exhibits a comparison that the rotation fails to preserve.

This is a supporting result for the source problem. An interval-based construction that respects the symmetry of the interval and returns an order on its reflections would have to preserve that order under the rotation. The unequal ideal counts rule out such a construction in this instance.

**Counterexample.** Let $I=\{0,1,2\}$ and let $W$ be the group of permutations of $I$, composed from right to left. Put $r_0=(0\,1)$, $r_1=(1\,2)$, $r_2=(2\,0)$, $T=\{r_0,r_1,r_2\}$, and $c=r_0r_1=(0\,1\,2)$. Define $\ell(1)=0$, $\ell(w)=1$ for $w\in T$, and $\ell(w)=2$ otherwise. Write $u\preceq v$ if $\ell(u)+\ell(u^{-1}v)=\ell(v)$. For a relation $R$ on $W$, put $R_I(i,j)\iff R(r_i,r_j)$. An order ideal of a relation $P$ on $I$ is a subset $S\subseteq I$ such that $P(i,j)$ and $j\in S$ imply $i\in S$. Write $i\leq_\Phi j$ for the coordinatewise comparison of $p_i$ and $p_j$, where $p_0=(1,0)$, $p_1=(0,1)$, and $p_2=(1,1)$. Define $L(u,v)$ on $W$ to mean that there exist $i,j\in I$ with $u=r_i$, $v=r_j$, and $i\leq_\Phi j$. This instance has the following properties.

1. For every $w\in W$, $1\preceq w\preceq c$ if and only if $w=1$, $w\in T$, or $w=c$.
2. For every relation $R$ on $W$ that is reflexive, transitive, and antisymmetric on $T$ and satisfies

   $$
   R(a,b)\ \Longrightarrow\ R(cac^{-1},cbc^{-1}) \qquad(a,b\in T),
   $$

   the relation $R_I$ has exactly eight order ideals.
3. The relation $\leq_\Phi$ has exactly five order ideals.
4. For all $i,j\in I$, $L(r_i,r_j)$ if and only if $i\leq_\Phi j$.
5. The relation $L$ fails the conjunction of the partial-order and conjugation hypotheses in item 2.

## Proof

### The interval and its symmetry

The six permutations are $1,r_0,r_1,r_2,c,c^{-1}$. Each three-cycle is a product of two transpositions and has reflection length two. Thus $\ell$ is the reflection length on $W$. Substituting $u=1$ into the definition of $\preceq$ gives $1\preceq w$ for every $w$. For $w=1$ and $w=c$, the sum $\ell(w)+\ell(w^{-1}c)$ is $2$. For a transposition $w$, the permutation $w^{-1}c$ is odd, so it is another transposition and the sum is $1+1=2$. For $w=c^{-1}$, the product $w^{-1}c=c^2=c^{-1}$ gives the sum $2+2=4$. Since $\ell(c)=2$, the interval excludes only $c^{-1}$. Lean checked the equivalence in item 1 over all six permutations.

Conjugation by $c$ sends $(a\,b)$ to $(c(a)\,c(b))$, so it sends $r_i$ to $r_{i+1}$ with indices taken modulo $3$. It preserves $\ell$ by fixing $1$ and permuting $T$. It also commutes with taking $u^{-1}v$, so it preserves $\preceq$ and fixes the endpoints of the interval. Lean checked membership in $T$ and the conjugation identity for all three indices and injectivity of $i\mapsto r_i$ for all nine ordered pairs of indices. It also checked that three successor steps return to the original index, that no index is its own successor, and that in every distinct ordered pair of indices one index is the successor of the other.

### The obstruction from order ideals

Let $R$ satisfy the hypotheses of item 2. Because all $r_i$ belong to $T$, $R_I$ inherits reflexivity and transitivity, and it inherits antisymmetry by injectivity of $i\mapsto r_i$. The conjugation condition gives

$$
R_I(i,j)\ \Longrightarrow\ R_I(i+1,j+1).
$$

Suppose two distinct indices are comparable. They are consecutive in one of the two cyclic orientations. If $R_I(i,i+1)$ holds, rotating once and twice gives $R_I(i+1,i+2)$ and $R_I(i+2,i)$. Transitivity gives $R_I(i+1,i)$, contrary to antisymmetry. If $R_I(i+1,i)$ holds, the rotations give $R_I(i+2,i+1)$ and $R_I(i,i+2)$. Transitivity along $i,i+2,i+1$ gives $R_I(i,i+1)$, again contrary to antisymmetry. Reflexivity supplies every diagonal comparison. This proves that $R_I$ is equality, as in the Lean proof. Equality on $W$ itself satisfies the hypotheses of item 2.

In the usual realization of $A_2$, the positive roots are $e_0-e_1$, $e_1-e_2$, and $e_0-e_2$, where the $e_i$ are the standard coordinate vectors. The first two roots are simple, and the third is their sum, so their simple-root coordinates are $p_0,p_1,p_2$. Reflection in the root $e_i-e_j$ sends $x$ to $x-(x_i-x_j)(e_i-e_j)$, swapping coordinates $i$ and $j$. Thus the three roots correspond to $r_0,r_1,r_2$. Their root order is given by the three diagonal comparisons and the two strict comparisons $(0,2)$ and $(1,2)$.

After replacing $R_I$ by equality, Lean computes the ideal counts for equality and $\leq_\Phi$. In each computation, the candidates are the eight subsets of $I$, and downward closure is quantified over the nine ordered pairs in $I\times I$. Every subset passes for equality. For $\leq_\Phi$, the passing subsets are $\varnothing$, $\{0\}$, $\{1\}$, $\{0,1\}$, and $I$. If a subset contains $2$, downward closure requires both $0$ and $1$. Lean connects its classically defined count to these computations using the fact that, for a given relation, any two decidability instances agree.

A poset isomorphism sends an ideal to an ideal, and its inverse gives the inverse map on ideals. Eight ideals and five ideals therefore rule out an isomorphism between the invariant reflection order and the positive-root order. The different cardinalities also rule out an isomorphism between their posets of ideals.

### The labeled order

The witnesses $i,j$ show that $i\leq_\Phi j$ implies $L(r_i,r_j)$. Conversely, injectivity of $i\mapsto r_i$ forces any witnesses for $L(r_i,r_j)$ to be $i,j$. Lean checked the equivalence for all nine ordered pairs, with the existential test ranging over the nine possible witness pairs in $I\times I$. Because $i\mapsto r_i$ is a bijection onto $T$, this makes $L$ a partial order on $T$ isomorphic to the root order.

In particular, $L(r_0,r_2)$ holds. Conjugation sends $(r_0,r_2)$ to $(r_1,r_0)$, where the comparison fails because the second coordinate of $p_1=(0,1)$ exceeds that of $p_0=(1,0)$. Lean checked the labeled comparison on $(r_0,r_2)$ and its negation on the conjugated pair. Both original reflections belong to $T$, so item 5 follows from failure of the conjugation implication.

## Lean statements

- `OMA.S_mo_236501.main` states the five properties above. [Lean statement](statement.lean)
- `OMA.mo236501ReflectionMem`, `OMA.mo236501ReflectionInj`, and `OMA.mo236501Conjugate` give reflection membership, injectivity, and the action of conjugation. `OMA.mo236501NextCube`, `OMA.mo236501NextNe`, and `OMA.mo236501Neighbors` give the successor identities used in the cycle argument.
- `OMA.mo236501IntrinsicEq` proves that every relation satisfying `Intrinsic` restricts to equality on the indices. `OMA.mo236501IdealCount` identifies the classical and decidable counts. `OMA.mo236501EqIdealCount` and `OMA.mo236501RootIdealCount` give the counts eight and five.
- `OMA.solution` proves the type of `OMA.S_mo_236501.main`, using these lemmas and the finite interval and labeling checks. [Lean proof](proof.lean)
