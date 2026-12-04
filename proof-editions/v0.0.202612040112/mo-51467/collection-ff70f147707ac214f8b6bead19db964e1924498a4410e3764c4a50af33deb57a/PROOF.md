# In small categories, sheafification commutes with limit- and filtered-colimit-preserving functors between bicomplete coefficient categories when the sheafified composite is a sheaf, and with continuous and cocontinuous site functors with pointwise right Kan extensions for all presheaves and sheafification adjoints on both sites, and has an invertibility criterion for sheaf-preserving coefficient functors with sheafification adjoints in both coefficient categories

## Source and exact scope

Martin Brandenburg's MathOverflow problem asks which coefficient functors commute with taking associated sheaves. It proposes preservation of limits and directed colimits as a sufficient condition, asks for a proof using universal properties and for a failure example, and also asks which changes of site commute with sheafification. [MathOverflow problem](https://mathoverflow.net/questions/51467)

The Lean statement comes from the upstream repository at commit `cd8b7d20a59f2971ff5de739ef9a063a4f0075c1` (statement credited to @marcusbuffett). It gives a supporting result for the problem. The site comparison gives a sufficient condition for commutation with sheafification, and the coefficient criterion applies to functors that already send sheaves to sheaves. The requested failure example and a possible characterization of site changes lie beyond these assertions.

All categories in the theorem are small. For a Grothendieck topology $J$ on $C$ and a coefficient category $B$, a presheaf is a functor $C^{\mathrm{op}}\to B$. Write $U_{J,B}$ for the inclusion of the full subcategory of $J$-sheaves. Where a sheafification adjunction is assumed, write $a_{J,B}\dashv U_{J,B}$, so $a_{J,B}$ takes values in sheaves. In the first assertion, write $S_{J,B}P$ for Mathlib's sheafification viewed as a presheaf and $\eta_P\colon P\to S_{J,B}P$ for its canonical map. A sheafification equivalence is a map of presheaves that becomes an isomorphism under sheafification.

Suppose a coefficient functor between bicomplete categories preserves limits and filtered colimits. If applying the functor to a presheaf and then using Mathlib's sheafification construction produces a sheaf, applying the construction before the functor gives an isomorphic presheaf. The isomorphism identifies the two canonical maps from the presheaf with changed coefficients. Restriction along a continuous and cocontinuous functor of sites also commutes with taking associated sheaves up to natural isomorphism, provided all presheaves on the domain site admit pointwise right Kan extension along the opposite functor and both sites have sheafification adjoints in the fixed coefficients. On a fixed site with sheafification adjoints in both coefficient categories, a functor that takes sheaves to sheaves has an invertible canonical comparison exactly when changing coefficients preserves maps that become isomorphisms after sheafification.

**Theorem.** The following three assertions hold for small categories.

1. For all categories $C,D,E$, every Grothendieck topology $J$ on $C$, every functor $F\colon D\to E$, and every presheaf $P\colon C^{\mathrm{op}}\to D$, assume $D$ and $E$ have all small limits and colimits and $F$ preserves all small limits and filtered colimits. If $S_{J,E}(F\circ P)$ is a $J$-sheaf, there is an isomorphism of presheaves
   $$
   e\colon S_{J,E}(F\circ P)\xrightarrow{\sim} F\circ S_{J,D}P
   $$
   such that $e\circ\eta_{F\circ P}=F_*\eta_P$, where $F_*$ is postcomposition with $F$.
2. For all categories $C,D,A$, all Grothendieck topologies $J$ on $C$ and $K$ on $D$, and every functor $G\colon C\to D$ that is continuous and cocontinuous for $J$ and $K$, suppose each presheaf $C^{\mathrm{op}}\to A$ admits a pointwise right Kan extension along $G^{\mathrm{op}}$. Suppose also that $a_{J,A}\dashv U_{J,A}$ and $a_{K,A}\dashv U_{K,A}$ exist. Write $G^*$ for precomposition with $G^{\mathrm{op}}$ on presheaves and $G_{\mathrm{sh}}^*$ for the resulting functor from $K$-sheaves to $J$-sheaves. Then there exists a natural isomorphism
   $$
   a_{J,A}\circ G^*\cong G_{\mathrm{sh}}^*\circ a_{K,A}.
   $$
3. For all categories $C,D,E$, every Grothendieck topology $J$ on $C$, and every functor $F\colon D\to E$ whose postcomposition sends $J$-sheaves to $J$-sheaves, suppose $a_{J,D}\dashv U_{J,D}$ and $a_{J,E}\dashv U_{J,E}$ exist. Write $F_{\mathrm{sh}}$ for the functor on sheaves induced by $F_*$. Then $F_*$ sends every map inverted by $a_{J,D}$ to a map inverted by $a_{J,E}$ if and only if the canonical natural transformation
   $$
   \kappa\colon a_{J,E}\circ F_*\longrightarrow F_{\mathrm{sh}}\circ a_{J,D}
   $$
   is an isomorphism. The component $\kappa_P$ is adjoint to the map obtained by applying $F_*$ to the sheafification unit at $P$.

## Proof

### Changing coefficient categories

The Mathlib isomorphism `GrothendieckTopology.sheafifyCompIso` compares the underlying presheaves in the direction $F\circ S_{J,D}P\cong S_{J,E}(F\circ P)$. Its hypotheses are supplied by bicompleteness of the two coefficient categories and preservation of limits and filtered colimits by $F$. Take its inverse for $e$. The imported identity `GrothendieckTopology.toSheafify_comp_sheafifyCompIso_inv` says that the canonical map to $S_{J,E}(F\circ P)$ followed by this inverse is exactly $F_*\eta_P$. Lean rewrites the unit-compatibility goal using this identity. The explicit assumption that $S_{J,E}(F\circ P)$ is a $J$-sheaf is among the quantified hypotheses of the assertion. The two imported results already give the isomorphism and identity without invoking that assumption.

### Changing sites

The proof applies Mathlib's `pushforwardContinuousSheafificationCompatibility` to $G$. Continuity gives the restriction functor on sheaves, called continuous pushforward in Lean. On presheaves, restriction along $G^{\mathrm{op}}$ has the pointwise right Kan extension as its right adjoint. Cocontinuity lets this right Kan extension send $J$-sheaves to $K$-sheaves, giving the corresponding right adjoint on sheaves.

To see the adjunction behind the imported compatibility, let $R$ be the right Kan extension on presheaves and let $R_{\mathrm{sh}}$ be its restriction to sheaves. The right adjoint of $a_{J,A}\circ G^*$ is $R\circ U_{J,A}$, and the right adjoint of $G_{\mathrm{sh}}^*\circ a_{K,A}$ is $U_{K,A}\circ R_{\mathrm{sh}}$. These agree up to the canonical isomorphism given by the restriction of $R$. Uniqueness of left adjoints therefore gives the comparison. The pointwise right Kan extension hypothesis supplies $R$ for every presheaf, and the two sheafification hypotheses supply the other adjunctions used by the compatibility theorem. Lean takes the resulting natural isomorphism as a witness to existence.

### Detecting invertibility of the coefficient comparison

The proof applies Mathlib's `GrothendieckTopology.preservesSheafification_iff_of_adjunctions_of_hasSheafCompose` with the two sheafification adjunctions. The assumption that postcomposition sends sheaves to sheaves supplies $F_{\mathrm{sh}}$ and makes the target of the comparison a sheaf.

Write $\eta^D_P\colon P\to U_{J,D}a_{J,D}P$ for the unit in $D$-coefficients, and write $\varepsilon^E$ for the counit in $E$-coefficients. The adjoint of $F_*\eta^D_P$ is the composite
$$
a_{J,E}F_*P
\xrightarrow{\ a_{J,E}(F_*\eta^D_P)\ }
a_{J,E}U_{J,E}F_{\mathrm{sh}}a_{J,D}P
\xrightarrow{\ \varepsilon^E\ }
F_{\mathrm{sh}}a_{J,D}P .
$$
Here postcomposition on sheaves has the same underlying presheaf as postcomposition on presheaves. By the triangle identity and full faithfulness of the sheaf inclusion, $a_{J,D}(\eta^D_P)$ is invertible. If $F_*$ preserves sheafification equivalences, the first arrow in the displayed composite is therefore invertible. The second arrow is invertible because $U_{J,E}$ is fully faithful. Thus each $\kappa_P$ is invertible. Conversely, if $\kappa$ is invertible and $a_{J,D}$ inverts a map $f$, then $F_{\mathrm{sh}}a_{J,D}$ inverts $f$ because functors preserve isomorphisms. Naturality of $\kappa$ identifies $a_{J,E}(F_*f)$ with that isomorphism via the components of $\kappa$, so $a_{J,E}$ inverts $F_*f$. This is the equivalence supplied by the imported criterion.

## Lean statements

- `OMA.S_mo_51467.main` states the conjunction of the unit-compatible coefficient comparison, the existence of the site comparison, and the criterion for invertibility of the canonical coefficient comparison. [Lean statement](statement.lean)
- `OMA.solution` proves that exact conjunction using the Mathlib comparison isomorphisms, the coefficient unit identity, and the sheafification criterion for the given adjunctions. [Lean proof](proof.lean)

## References

[Source problem](<https://mathoverflow.net/questions/51467>) — Martin Brandenburg  
Formal statement — credited to @marcusbuffett
