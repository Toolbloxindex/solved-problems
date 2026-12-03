# Equivalences compatible with fibre functors preserve fundamental groups, and the absolute Galois group of the rationals is isomorphic to its continuous profinite completion

## Source and exact scope

The MathOverflow problem asks whether equivalent Galois categories can have non-isomorphic fundamental groups. The supplied excerpt discusses continuous actions of the absolute Galois group of the rationals on finite sets and ends while introducing the proposed example with finite étale schemes over $\mathbb Q$. The catalogue credits Anonymoose for the source problem. [MathOverflow problem 419873](https://mathoverflow.net/questions/419873)

The Lean formulation comes from the upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6` (statement credited to @futurum-dev).

If an equivalence carries one fibre functor to the other up to natural isomorphism, it identifies the two fundamental groups as topological groups. This answers the problem in the case where that comparison of fibre functors is supplied. The accompanying supporting result says that the absolute Galois group of $\mathbb Q$, with its Krull topology, is recovered by the canonical map to the inverse limit of its continuous finite quotients.

The completion assertion uses open normal subgroups for the Krull topology. Completion of the underlying abstract group uses all finite-index normal subgroups. The subgroup fixing an infinite algebraic extension $K/\mathbb Q$ inside $\overline{\mathbb Q}$, cited in the excerpt, has infinite index. For every finite subextension $L/\mathbb Q$ of $K/\mathbb Q$, the subgroup fixing $K$ lies in the subgroup fixing $L$. The latter has index $[L:\mathbb Q]$ because the $\mathbb Q$-embeddings of $L$ into $\overline{\mathbb Q}$ extend to automorphisms of $\overline{\mathbb Q}$. These degrees are unbounded because arbitrarily large finite sets of $\mathbb Q$-linearly independent elements of $K$ generate finite subextensions.

**Theorem.** For all Galois categories $C$ and $D$, all fibre functors $F\colon C\to\mathrm{FinSet}$ and $G\colon D\to\mathrm{FinSet}$ with values in the same category of finite sets, every equivalence $e\colon C\simeq D$, and every natural isomorphism $i\colon G\circ e\xrightarrow{\sim}F$, there exists a topological group isomorphism $\operatorname{Aut}(G)\cong\operatorname{Aut}(F)$. Each automorphism group consists of natural automorphisms and carries the topology induced by evaluation on all objects into the discrete automorphism groups of the corresponding finite sets.

Moreover, for $\Gamma_{\mathbb Q}=\operatorname{Gal}(\overline{\mathbb Q}/\mathbb Q)$ with the Krull topology, the canonical homomorphism

$$
\Gamma_{\mathbb Q}\longrightarrow
\varprojlim_{N\trianglelefteq_{\mathrm{open}}\Gamma_{\mathbb Q}}
\Gamma_{\mathbb Q}/N
$$

is an isomorphism in the category of profinite groups. The transition maps are the quotient maps $\Gamma_{\mathbb Q}/N\to\Gamma_{\mathbb Q}/M$ for $N\subseteq M$.

## Proof

### The isomorphism of fundamental groups

Precomposition with $e$ gives a functor from the category of finite-set-valued functors on $D$ to the corresponding functor category on $C$. Precomposition with a quasi-inverse to $e$ gives a quasi-inverse to this functor by the unit and counit of $e$. In particular, precomposition is fully faithful and induces a bijection from the automorphisms of $G$ to the automorphisms of $G\circ e$. It preserves composition, so this is a group isomorphism. Conjugating by $i$ gives a group isomorphism $\Phi\colon\operatorname{Aut}(G)\to\operatorname{Aut}(F)$ whose component at $X\in C$ is

$$
\Phi(a)_X=i_X\circ a_{e(X)}\circ i_X^{-1}.
$$

For each $X$, evaluation $a\mapsto a_{e(X)}$ is continuous by the definition of the topology on $\operatorname{Aut}(G)$. Conjugation by $i_X$ is continuous because its domain, the automorphism group of the finite set $G(e(X))$, is discrete. Thus every component $a\mapsto\Phi(a)_X$ is continuous. The product topology and the induced topology on $\operatorname{Aut}(F)$ then give continuity of $\Phi$.

Mathlib supplies compactness of $\operatorname{Aut}(G)$ under the Galois category and fibre functor hypotheses for $D$ and $G$. The target is Hausdorff because evaluation embeds it into a product of discrete Hausdorff groups. The continuous injection $\Phi$ is a closed embedding since it sends closed subsets of its compact domain to compact, hence closed, subsets of its Hausdorff target. Continuity of $\Phi^{-1}$ now follows from the embedding property and continuity of $\Phi\circ\Phi^{-1}=\operatorname{id}$.

### The continuous completion of the absolute Galois group

The extension $\overline{\mathbb Q}/\mathbb Q$ is normal because it is an algebraic closure, and separable because the base field has characteristic zero. It is therefore Galois, and Mathlib's infinite Galois theory equips its Galois group with the structure of a profinite group in the Krull topology.

Lean uses Mathlib's general result that the canonical map from a profinite group $P$ to the inverse limit of its quotients by open normal subgroups is an isomorphism. The quotients are finite because they are discrete and are continuous images of the compact group $P$. The open normal subgroups form a neighbourhood basis at the identity, as seen by taking finite intersections of coordinate kernels in a presentation of $P$ as an inverse limit of finite groups. Their intersection is trivial, so the canonical map is injective.

For surjectivity, a compatible tuple of quotient elements determines one closed coset in $P$ for each open normal subgroup. Given finitely many of the subgroups, their intersection is open and normal. The tuple's coordinate at that intersection lifts to an element lying in every one of the corresponding cosets, by compatibility with the quotient maps. The cosets thus have the finite intersection property, and compactness gives an element in all of them. The canonical map is continuous by its quotient coordinates. Its target is Hausdorff as a subspace of a product of finite discrete groups, so the resulting continuous bijection has continuous inverse. Applying the general result to $P=\Gamma_{\mathbb Q}$ proves the second assertion.

## Lean statements

- `OMA.S_mo_419873.absoluteGroup` defines the profinite absolute Galois group of a field of characteristic zero using its algebraic closure.
- `OMA.S_mo_419873.main` states the conjunction of the topological group isomorphism for compatible fibre functors and the isomorphism of the canonical limit map for $\Gamma_{\mathbb Q}$. [Lean statement](statement.lean)
- The private lemma `mo419873_continuous` proves continuity of precomposition followed by conjugation. The private lemma `mo419873_autEquiv` uses that map to construct the topological group isomorphism under the hypotheses of the first assertion.
- `OMA.solution` proves the conjunction, using `mo419873_autEquiv` for the first assertion and the profinite-group limit isomorphism for the second. [Lean proof](proof.lean)
