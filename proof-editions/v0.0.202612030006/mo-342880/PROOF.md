# Spreading out a morphism between generic fibers over the integers

Let $X,Y$ be finite-type schemes over $\operatorname{Spec}\mathbb Z$. A morphism over $\mathbb Q$ from $X_{\mathbb Q}$ to $Y_{\mathbb Q}$ extends over a nonempty open subset of $\operatorname{Spec}\mathbb Z$. Any two extensions of the same morphism agree over some nonempty smaller open.

## Proof

Every such scheme is Noetherian, quasi-separated and of finite presentation over the base. The generic point is the limit of the affine opens $\operatorname{Spec}\mathbb Z[1/N]$ ordered by further localization. We describe the finite-presentation argument for morphisms in this limit.

Cover $X,Y$ by finitely many affine opens. On each affine chart of $X$, cover the generic fiber by finitely many principal opens each mapping to a specified affine chart of $Y$. The functions defining those opens lie in finitely localized coordinate rings after clearing their denominators. A finite list of principal opens covers an affine scheme if its defining elements generate the unit ideal. The relation expressing this on the generic fiber comes from a finite localization, so these pieces cover $X$ after shrinking the base.

On each piece the morphism to the chosen affine target chart is given by the images of finitely many coordinate generators. Clear denominators in those images and in the finitely many defining relations. This defines the required piecewise homomorphisms after further localization.

We use the same method for their agreement without requiring $Y$ separated. On an overlap, the generic map takes values in the intersection of its two target charts. This intersection is quasi-compact and can be covered by finitely many affine opens. Refine the overlap on the source by finitely many affine principal pieces mapping generically into these intersection charts. The factorization into each intersection chart spreads out by the generator-and-relation argument. Equality of each composition to the original chart map is tested on finitely many generators and hence holds after inverting another integer. The refined pieces cover the original overlap after shrinking, by the same finite-cover argument. Finitely many such localizations suffice for all pieces and overlaps, and the maps then glue.

For uniqueness, apply the agreement argument on a finite affine refinement over the intersection of the two proposed base opens, starting from the same generic morphism. This gives one further localization on which all chart restrictions agree, and hence the two morphisms agree there.

[Source problem on MathOverflow](https://mathoverflow.net/questions/342880)
