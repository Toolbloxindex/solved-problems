# A counterexample to preservation of regularity by a right calculus of fractions

## Source and exact scope

The 2013 MathOverflow problem asks whether localizing a regular category at a class of morphisms with a right calculus of fractions always gives a regular category. Here regularity means finite limits, regular-epimorphism–monomorphism factorizations, and stability of regular epimorphisms under arbitrary pullback. A regular epimorphism is a coequalizer of a parallel pair. A right fraction from $X$ to $Y$ is a span $X\leftarrow T\to Y$ whose leg to $X$ belongs to the class being inverted. [MathOverflow 143277](https://mathoverflow.net/questions/143277)

**Counterexample.** Let $\mathcal C$ be the category of sequences $(X_n,s_n)_{n\ge0}$ of finite sets with self-maps, with morphisms the sequences of functions commuting with the self-maps. Invert the morphisms that are injective in each component, surjective on fixed points in each component, and surjective on all points from some index onward. Then $\mathcal C$ is regular, this class has a right calculus of fractions, and its localization is not regular.

## Proof

### Regularity and the fractions

The terminal object has a singleton at every index. Pullbacks are formed componentwise as sets of pairs with equal images. The two self-maps take such a pair to another such pair by equivariance, and the universal map into the pullback is equivariant for the same reason. Terminal objects and pullbacks give all finite limits.

The image of an equivariant map in each component is a finite set preserved by the target self-map. Factoring through these images gives a componentwise surjection followed by a componentwise injection, which is a monomorphism. A componentwise surjection is the coequalizer of its kernel-pair projections. Indeed, any map constant on its fibers descends uniquely by choosing preimages, and the descended map is equivariant by applying the commuting identity to any preimage. Conversely, if $e$ is a coequalizer, the surjection onto its image coequalizes its defining pair because the image inclusion is mono. The coequalizer property gives a factorization of that surjection through $e$. Composing the resulting map back with the image inclusion gives the identity by cancellation of the epimorphism $e$. Thus its image is the entire target. Componentwise surjections are stable under pullback by the pair description. This proves regularity.

The denominators contain identities and are closed under composition, using the larger of the two tail bounds. They are preserved by pullback. The pullback projection is injective since its fiber over each point has at most one element, and it is surjective on the tail where the original map is surjective. A fixed point of the new base maps to a fixed point in the original target. Choose a fixed lift through the original denominator and pair it with the fixed point of the new base. This proves surjectivity on fixed points after pullback. These pullbacks furnish the common spans required by the right calculus. Its cancellation condition follows because denominators are monomorphisms. In particular two original maps become equal after localization exactly when they agree after precomposition with some denominator.

An object $P$ with at most one map from each object remains subterminal in the localization. To see this, represent the source up to isomorphism by an original object and use two right fractions to $P$. Pull back their denominators to a common denominator. The two numerators on that common domain agree by subterminality. This applies both to the terminal family $1$ and to the family $D_n$ which is $1$ with its $n$th component replaced by the empty set.

### Failure of a regular factorization

Let $F$ have the two-element flip in every component and write $Q$ for the localization functor. Suppose $Q(F)\to Q(1)$ factors as a regular epimorphism to $Q(Y)$ followed by a monomorphism, replacing the intermediate object by an isomorphic original object if necessary. The family of self-maps of $Y$ gives an endomorphism $s$ of $Y$. By subterminality of $Q(1)$, postcomposing $Q(s)$ and the identity with the mono gives equal maps. Cancelling the mono gives $Q(s)=Q(1_Y)$. Thus $s$ and $1_Y$ agree after precomposition with a denominator. On its surjective tail this says that each self-map of $Y$ is the identity.

Represent the regular epimorphism by a right fraction from $F$ to $Y$. Its denominator is surjective on a tail, so its numerator gives a point in $Y_n$ for each index on that tail. Choose an index $n$ on both tails. Then $Y_n$ contains a fixed point.

Removing the $n$th component of $F$ gives a map back into $F$ that is a denominator: that component originally had no fixed points, and the map is an isomorphism at every other index. The resulting family maps to $D_n$, giving a right fraction $Q(F)\to Q(D_n)$. By subterminality it coequalizes the parallel pair defining the proposed regular epimorphism. Hence a map $Q(Y)\to Q(D_n)$ must exist. In a right fraction for this map the denominator must lift a fixed point of $Y_n$ to a fixed point at index $n$ of its domain. The numerator would send that point to the empty component of $D_n$. This contradiction rules out the factorization.

## Lean statements

`OMA.S_mo_143277.IsRegularCategory` defines regularity and `OMA.S_mo_143277.main` proposes its preservation. `Mo143277.regular` proves regularity of the example, and the right calculus is established for `Mo143277.denominators`. `Mo143277.localization_not_regular` proves the contradiction, and `OMA.disproof` refutes `main`. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030013/results/mo-143277/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030013/results/mo-143277/proof.lean)
