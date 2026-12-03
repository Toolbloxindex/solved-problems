# Irreducible components retain the dimension of an integral finite-type scheme after field extension

## Source and exact scope

The 2018 problem asks about the dimensions of all irreducible components after extending the base field of an integral finite-type scheme. Components carry the subspace topology. Dimension is the supremum of lengths of strict chains of nonempty irreducible closed subsets, which on an affine scheme agrees with the Krull dimension of its coordinate ring. [Original MathOverflow problem](https://mathoverflow.net/questions/293035)

**Theorem.** Let $f:X\to\operatorname{Spec}k$ be a locally finite-type, quasi-compact morphism from an integral scheme to the spectrum of a field. For any field extension $K/k$, every irreducible component $C$ of $X_K=X\times_{\operatorname{Spec}k}\operatorname{Spec}K$ satisfies $\dim C=\dim X$.

## Proof

### Affine computation

Let $A$ be a finite-type $k$-algebra that is a domain, and let $D=K\otimes_k A$. By Noether normalization there is a finite injection $R=k[t_1,\ldots,t_d]\to A$. Going up and incomparability for this integral injection show $\dim A=\dim R=d$. Here going up lifts a strict chain one prime at a time, starting with a prime above its first term by lying over. Incomparability makes contraction of any strict chain strict. Base change gives a finite injection $R_K=K[t_1,\ldots,t_d]\to D$, since $K$ is flat over $k$.

Each nonzero element of $R_K$ acts injectively on $D$. To see this, set $F=\operatorname{Frac}(A)$ and use flatness over $k$ to deduce $D\hookrightarrow K\otimes_k F$. The field $F$ is a vector space over $\operatorname{Frac}(R)$, so it is flat over that field and over $R$, since $\operatorname{Frac}(R)$ is a localization of $R$. By base change, $K\otimes_k F$ is flat over $R_K$. Tensoring multiplication by a nonzero polynomial on $R_K$ with this flat module proves the injectivity there and hence on $D$.

The ring $D$ is Noetherian by finite generation over $K$. Every element of a minimal prime $\mathfrak p$ of a Noetherian ring is a zero divisor. Thus $\mathfrak p\cap R_K=(0)$. Its component has underlying space $\operatorname{Spec}(D/\mathfrak p)$, and $D/\mathfrak p$ is integral over $R_K$, into which $R_K$ injects. The same chain comparison gives $\dim D/\mathfrak p=d$.

### Applying the computation on an affine cover

The map $p:X_K\to X$ is flat by base change of the map on spectra induced by the field extension. A flat scheme morphism lifts generalizations by going down. If $\eta_C$ is the generic point of $C$, any strict generalization of $p(\eta_C)$ would therefore lift to a strict generalization of $\eta_C$. Such a lift cannot exist since $C$ is an irreducible component. The integral scheme $X$ has just one point without strict generalizations, namely its generic point. Thus $p(\eta_C)$ is that point and belongs to every nonempty open subset of $X$.

For a nonempty affine chart $U=\operatorname{Spec}A$ in an affine cover of $X$, the base change $U_K$ identifies with the open inverse image of $U$. The intersection $C\cap U_K$ is an irreducible component of $U_K$. It contains $\eta_C$ and is its closure there. Any larger irreducible subset would have closure in $X_K$ containing $C$, contrary to maximality. The ring $A$ is a finite-type $k$-domain by integrality and local finite type on this affine chart. The affine computation shows $\dim(C\cap U_K)=\dim U$.

For an open cover of a scheme or of one of its components, the dimension equals the supremum of the dimensions of its opens. In a finite strict chain, any open meeting the smallest closed irreducible set contains the generic points of all members of the chain. Restricting to that open therefore preserves its length. Conversely, chains in an open give chains of the same length after closure in the ambient space, since intersecting back with the open recovers the original sets. Applying this comparison to $X$ and to $C$, with the matching open dimensions above, proves the equality.

## Lean statements

- `OMA.S_mo_293035.main` states equality of topological Krull dimensions for each component after an arbitrary field extension. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030008/results/mo-293035/statement.lean)
- `OMA.solution` proves it by the affine argument and comparison on open covers. [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030008/results/mo-293035/proof.lean)
