# The tensor unit has a commutative semisimple endomorphism ring in an abelian category linear over a field and equipped with a monoidal structure, provided the ring is finite-dimensional over the field and the unit is isomorphic to a finite biproduct of simple objects

## Source and exact scope

The MathOverflow problem asks which conditions on a multifusion category over an arbitrary field give a commutative semisimple endomorphism algebra for the tensor unit and a block decomposition with fusion categories on the diagonal. It asks in particular whether the category being split suffices. In a split category, scalar multiplication identifies the ground field with the endomorphism algebra of each simple object. [MathOverflow problem](https://mathoverflow.net/questions/333463)

The source problem is catalogued by Arthur. The Lean statement comes from the upstream repository at commit `ddc2d27c5f9695c4af19c9e50c9d6582c510beab`. Statement credited to @marcusbuffett.

Take an abelian category with a linear structure over a field and a monoidal structure. Suppose the tensor unit can be written as a finite direct sum of simple objects and its space of self-maps is finite-dimensional over the field. Then those self-maps commute under composition and form a semisimple ring. This supporting result gives a sufficient condition for the endomorphism-algebra conclusion in the problem. The block decomposition of the category and the fusion properties of its diagonal blocks are outside the scope of the theorem.

Write $I$ for the tensor unit. Multiplication in an endomorphism ring is composition, with $fg=f\circ g$. A simple object is a nonzero object with no proper nonzero subobjects. Semisimplicity here is ring semisimplicity, meaning that the regular left module is a direct sum of simple modules. For a finite-dimensional algebra over a field this is the usual semisimplicity condition on the algebra.

**Theorem.** Let $K$ be any field and $\mathcal C$ an abelian category equipped with a $K$-linear structure and a monoidal structure with tensor unit $I$. Assume that $\operatorname{End}_{\mathcal C}(I)$ is finite-dimensional over $K$. For every natural number $n$ and family $(S_i)_{i\in\mathrm{Fin}(n)}$ of simple objects with a biproduct $B=\bigoplus_i S_i$, if there is an isomorphism $e\colon I\to B$, then $fg=gf$ for every $f,g\in\operatorname{End}_{\mathcal C}(I)$ and $\operatorname{End}_{\mathcal C}(I)$ is a semisimple ring. Here $\mathrm{Fin}(n)$ consists of the indices $0,\ldots,n-1$ and is empty when $n=0$.

## Proof

### Commutativity at the tensor unit

Let $\lambda_I,\rho_I\colon I\otimes I\to I$ be the left and right unitors at $I$. They agree by monoidal coherence. For a unit endomorphism $a$, naturality of the left unitor gives $\lambda_I\circ(1_I\otimes a)=a\circ\lambda_I$. Naturality of the right unitor, using $\rho_I=\lambda_I$, gives $\lambda_I\circ(a\otimes 1_I)=a\circ\lambda_I$.

Bifunctoriality of the tensor product gives both factorizations

$$
f\otimes g
=(1_I\otimes g)\circ(f\otimes 1_I)
=(f\otimes 1_I)\circ(1_I\otimes g).
$$

Composing these with $\lambda_I$ and using the two naturality identities gives $(g\circ f)\circ\lambda_I=(f\circ g)\circ\lambda_I$. The unitor is an isomorphism, so it can be cancelled on the right. Thus $f$ and $g$ commute.

### The endomorphism ring of the biproduct

Conjugation by the given isomorphism sends $t\in\operatorname{End}(B)$ to $e^{-1}\circ t\circ e\in\operatorname{End}(I)$. This map is a ring isomorphism. Composition and the identity are preserved because $e$ and $e^{-1}$ are inverses, and addition is preserved because composition in an abelian category is additive in each variable. The inverse conjugation sends $u$ to $e\circ u\circ e^{-1}$. In particular, commutativity of $\operatorname{End}(I)$ implies commutativity of $\operatorname{End}(B)$.

Write $\iota_i\colon S_i\to B$ and $\pi_j\colon B\to S_j$ for the biproduct maps. They satisfy $\pi_i\circ\iota_i=1_{S_i}$ and $\pi_j\circ\iota_i=0$ for $i\ne j$. For $t\in\operatorname{End}(B)$, commutativity gives

$$
(\iota_j\circ\pi_j)\circ t=t\circ(\iota_j\circ\pi_j).
$$

Compose on the left with $\pi_j$ and on the right with $\iota_i$ for $i\ne j$. The left side becomes $\pi_j\circ t\circ\iota_i$. The right side vanishes because $\pi_j\circ\iota_i=0$. Thus every off-diagonal component of $t$ is zero.

The biproduct defines a diagonal map $D$ from $\prod_i\operatorname{End}(S_i)$ to $\operatorname{End}(B)$ characterized by $D(a)\circ\iota_i=\iota_i\circ a_i$ for every $i$. The coproduct property says that these composites determine a map out of $B$. Accordingly, $D$ preserves identity and zero by the defining relation, and it preserves sums by additivity of composition. For two families $a,b$,

$$
D(a)\circ D(b)\circ\iota_i
=D(a)\circ\iota_i\circ b_i
=\iota_i\circ a_i\circ b_i,
$$

so it preserves multiplication as well. Since $\pi_i\circ D(a)\circ\iota_i=a_i$, the map is injective. For any $t\in\operatorname{End}(B)$, take $a_i=\pi_i\circ t\circ\iota_i$. Then $D(a)$ and $t$ have the same diagonal components by the choice of $a_i$ and the same off-diagonal components by the vanishing just proved. The product and coproduct properties together say that all these components determine an endomorphism of $B$. Hence $D(a)=t$, so $D$ is a ring isomorphism.

### Semisimplicity

Each $S_i$ is simple, so $1_{S_i}\ne 0$. Indeed, an object with zero identity is a zero object. The imported Schur lemma for simple objects in an abelian category says that every nonzero map between simple objects is an isomorphism. A nonzero such map has zero kernel by simplicity of its domain and full image by simplicity of its codomain, so it is both monic and epic and hence invertible in an abelian category. Applied to each $S_i$, this makes $\operatorname{End}(S_i)$ a division ring, which is semisimple because its regular left module is simple.

The finite product of these rings is semisimple. Its regular left module is the direct sum of the coordinate left ideals, each simple because the corresponding coordinate ring is a division ring. For the empty family the product is the zero ring and the regular module is the empty direct sum. This is the finite-product semisimplicity used by Lean. The diagonal ring isomorphism transfers semisimplicity to $\operatorname{End}(B)$, and conjugation transfers it to $\operatorname{End}(I)$.

## Lean statements

- `OMA.S_mo_333463.main` states the commutativity and semisimplicity of the tensor unit's endomorphism ring under the field, category, finite-dimensionality and simple-biproduct hypotheses. [Lean statement](statement.lean)
- `OMA.Mo333463.tensorUnitEndComm` proves that any two endomorphisms of the tensor unit in a monoidal category commute.
- `OMA.Mo333463.biproductOffDiagonal` proves that the off-diagonal components of every endomorphism of a finite biproduct in an abelian category vanish when its endomorphism ring is commutative.
- `OMA.Mo333463.simpleEndSemisimple` proves that the endomorphism ring of a simple object in an abelian category is semisimple.
- `OMA.Mo333463.biproductEndSemisimple` proves that a finite biproduct of simple objects in an abelian category has a semisimple endomorphism ring if that ring is commutative.
- `OMA.solution` proves the type of `OMA.S_mo_333463.main`, using conjugation along the given isomorphism to identify the two endomorphism rings. [Lean proof](proof.lean)
