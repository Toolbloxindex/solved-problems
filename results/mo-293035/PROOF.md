# Dimensions of irreducible components after field extension

Let $X$ be an integral scheme of finite type over a field $k$, and let $K/k$ be any field extension. Every irreducible component of $X_K$ has the same Krull dimension as $X$. The extension need not preserve reducedness or irreducibility. The official LeftToSolve checker verified the proof in Lean 4. [Original MathOverflow problem](https://mathoverflow.net/questions/293035)

## Affine calculation

For an integral finite-type $k$-algebra $A$, Noether normalization gives a finite injective map $k[t_1,\ldots,t_d]\to A$, with $d=\dim A$. After extending scalars we obtain a finite injective map $K[t_1,\ldots,t_d]\to A\otimes_k K$. Each nonzero element of the polynomial subring is a nonzerodivisor in $A\otimes_k K$. Indeed, the injection of $A$ into its fraction field of fractions extends to an injection after tensoring over $k$, by flatness over $k$. The resulting algebra $\operatorname{Frac}(A)\otimes_k K$ is flat over $K[t_1,\ldots,t_d]$: the fraction field $\operatorname{Frac}(A)$ is a vector space over $k(t_1,\ldots,t_d)$, which is flat over $k[t_1,\ldots,t_d]$. Base change preserves this flatness. A nonzero polynomial acts injectively on that flat algebra and hence on the subalgebra.

Every element of a minimal prime of a Noetherian ring is a zerodivisor, so each minimal prime $\mathfrak p$ of $A\otimes_k K$ contracts to zero in the polynomial subring. The domain $(A\otimes_k K)/\mathfrak p$ is therefore integral over that polynomial ring. Going up and incomparability give equality of Krull dimensions, namely $d$.

## Passing to schemes

The projection $X_K\to X$ is flat, so it lifts generalizations. The generic point of any irreducible component of $X_K$ therefore maps to the generic point of $X$: any lift of a further generalization would properly generalize a point already generic in the whole space. It follows that every nonempty affine open $U$ in $X$ meets the image of the component. The component restricted to $U_K$ is an irreducible component there, since it is the closure in this open set of its generic point. The affine argument gives its dimension as $\dim U$.

Both $X$ and the component are covered by these respective open sets. A chain of irreducible closed subsets has its full length in any open set meeting the smallest member, since the generic points of all members then belong to that open set. Krull dimension is consequently the supremum of the dimensions on the cover. The equalities on the affine opens give the desired equality globally.
