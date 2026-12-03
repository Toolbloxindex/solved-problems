# Every Tannakian category embeds in a hereditary Tannakian category

## Source and exact scope

David Corwin's 2025 MathOverflow problem asks whether every Tannakian category is equivalent to a Tannakian subcategory of a hereditary one. The Lean statement is credited to @Toolbloxindex. The theorem gives an affirmative answer over any base field, including for non-neutral categories. [MathOverflow problem](https://mathoverflow.net/questions/498243)

A Tannakian category over a field $k$ is a $k$-linear abelian symmetric monoidal category with duals, a $k$-bilinear tensor product, and a bijective scalar map $k\to\operatorname{End}(\mathbf 1)$, $a\mapsto a\,\mathrm{id}_{\mathbf 1}$. It admits a faithful exact symmetric strong monoidal fibre functor to finite-dimensional vector spaces over an extension field $K$ of $k$. Linearity of the fibre functor means that it sends $af$ to the product of the image of $a$ in $K$ with the image of $f$. Exactness is expressed by preservation of finite limits and finite colimits. A hereditary abelian category has $\operatorname{Ext}^n(X,Y)=0$ for every pair of objects and every natural number $n\ge 2$. A Tannakian embedding is a fully faithful exact $k$-linear symmetric strong monoidal functor whose essential image is closed under subobjects and quotients.

**Theorem.** Let $k$ be a field and let $C$ be a Tannakian category over $k$ as defined above. There exist a hereditary Tannakian category $D$ over $k$ and a Tannakian embedding $I:C\to D$. In the universe-polymorphic statement, if $k$, the objects of $C$, and the morphisms of $C$ have universe levels $w,u,v$, respectively, then $D$ has object and morphism types in level $\max(u,v,w)$. For either category, the extension field and the carriers of the fibre functor's vector spaces are taken at the maximum of the base-field, object, and morphism levels.

## Proof

### The coefficient ring

Choose a fibre functor over $K$ from the hypothesis. Let $\mathcal V$ be the category with one representative $K^n$ of each finite dimension, with all linear maps between them. The inclusion into finite-dimensional $K$-vector spaces is an equivalence by the existence of bases. Transport the abelian and symmetric monoidal structures along the equivalence. Let $G:C\to\mathcal V$ be the fibre functor composed with the inverse equivalence, and $P:C\to K\text{-}\mathrm{Mod}$ be $G$ followed by inclusion into all $K$-modules. Both are faithful, exact, $k$-linear, and symmetric strong monoidal. The inclusion of finite-dimensional spaces into all modules preserves finite limits and colimits since finite sums, kernels, and cokernels remain finite-dimensional. In particular $P$ is additive, and it reflects isomorphisms since faithfulness reflects monomorphisms and epimorphisms and $C$ is abelian.

Use the category of pairs $(X,x)$ with $X$ in $C$ and $x\in P X$. An arrow $(Y,y)\to(X,x)$ is a map $f:Y\to X$ with $P(f)y=x$. This category is cofiltered. It is nonempty by taking the zero vector at a terminal object. Products supply a pair mapping to any two pairs, using the vector with the prescribed projections. Equalizers supply a pair equalizing parallel arrows, since the two linear maps agree on the specified vector. These arguments use preservation of finite limits by $P$ and by the underlying-set functor on modules.

On the opposite of this category take the filtered colimit $A$ of the $K$-linear duals $(P X)^*$, with transition maps given by pullback. Write $[X,x,\phi]$ for the image of $\phi$ from stage $(X,x)$. The category of pairs admits a small model in universe $\max(u,v,w)$ because its objects are pairs of a source object and a vector, and its morphisms are source morphisms subject to an equation. Filtered colimits of modules are computed on underlying sets, so every element has a representative of this form and equality of representatives can be tested at a common stage. In particular,
$$
[X,x,\phi]=0
\quad\Longleftrightarrow\quad
\exists f:Y\to X,\ y\in P Y,\quad P(f)y=x,\quad \phi\circ P(f)=0.
$$
The colimit relation is $[Y,y,\phi\circ P(f)]=[X,P(f)y,\phi]$. For fixed $(X,x)$ the coefficient is $K$-linear in $\phi$. It is also additive in $x$. To see this, choose a pair $(Y,y)$ mapping to $(X,x)$ and $(X,x')$ by arrows $f,g$. Additivity of $P$ makes $f+g$ carry $y$ to $x+x'$. The colimit relation expresses the coefficient at $x+x'$ as the coefficient at $y$ of $\phi\circ P(f)+\phi\circ P(g)$, giving the desired sum.

Use the structure isomorphisms of $P$ to identify $P(X\otimes Y)$ with $P X\otimes_K P Y$ and $P\mathbf 1_C$ with $K$. With these identifications put
$$
[X,x,\phi][Y,y,\psi]=[X\otimes Y,x\otimes y,\phi\otimes\psi],
\qquad 1=[\mathbf 1_C,1,\mathrm{id}_K].
$$
The product form evaluates on pure tensors by multiplying its two values. For fixed first coefficient the formula is linear in the second form, and naturality of the tensor isomorphism makes it compatible with the colimit maps. It therefore defines a linear map on $A$. Applying the same reasoning to the first form yields a bilinear product by the colimit property in the first variable. For associativity, apply the coefficient relation to the associator. It carries one bracketing of the vector tensor to the other, and the transported forms agree since both evaluate to the same product on pure tensors. The braiding gives commutativity by interchanging the vector and form factors. The left unitor sends $1\otimes x$ to $x$ and transports $\mathrm{id}_K\otimes\phi$ to $\phi$, giving the unit law, and commutativity gives the right unit law. The compatible evaluations $[X,x,\phi]\mapsto\phi(x)$ give a $K$-linear map to $K$ taking $1$ to $1$, so $A$ is a nonzero commutative ring.

There are two unital ring maps $\ell,r:K\to A$ given by
$$
\ell(a)=[\mathbf 1_C,a,\mathrm{id}_K],\qquad r(a)=a\,1,
$$
where $a\,1$ uses the colimit vector space structure. Multiplication by $\ell(a)$ scales the vector by $a$ by the left unitor, and multiplication by $r(a)$ scales the form by $a$ by bilinearity. These rules give multiplicativity, and the two additivity laws follow from additivity in the vector and linearity in the form. If $a$ comes from $k$, the corresponding scalar endomorphism of $\mathbf 1_C$ maps under $P$ to $a\,\mathrm{id}_K$. Applying the coefficient relation to it at $1$ moves $a$ from the vector to the form. Thus $\ell$ and $r$ agree on $k$.

### Transition isomorphisms

Write $L(V)=A\otimes_{K,\ell}V$ and $R(V)=A\otimes_{K,r}V$ for the two scalar extensions, on all $K$-modules or on $\mathcal V$ by restriction. These functors preserve colimits as left adjoints to restriction of scalars, and preserve finite limits by flatness over the field $K$. They are $k$-linear by agreement on $k$. Their strong monoidal tensor maps multiply the $A$-coefficients on pure tensors, so they commute with the flips defining the braidings. The unit maps send $a\in A$ to $a\otimes 1$.

For a finite basis $(e_i)$ of $P X$ with coordinate forms $(e_i^*)$, define $\tau_X:L(P X)\to R(P X)$ by
$$
\tau_X(a\otimes x)=\sum_i a[X,x,e_i^*]\otimes e_i .
$$
This defines an $A$-linear map by additivity in $x$ and the rule that $\ell(b)$ scales the vector by $b$ for $b\in K$. A form $\phi\in(P X)^*$ extends to $\phi_R$ on $R(P X)$ with $\phi_R(a\otimes x)=a\,r(\phi(x))$. Then
$$
\phi_R\bigl(\tau_X(a\otimes x)\bigr)=a[X,x,\phi],
$$
by expanding $\phi=\sum_i\phi(e_i)e_i^*$ and using the rule for $r$. The extended coordinate forms distinguish vectors because the scalar extension of the basis is an $A$-basis. For a morphism $f:X\to Y$, evaluating both composites $L(P X)\to R(P Y)$ against an extended form reduces naturality to the coefficient relation for $f$.

The transitions respect the unit since a form on $P\mathbf 1_C\simeq K$ is determined by its value at $1$, and $[\mathbf 1_C,1,\phi]=r(\phi(1))$. They respect tensor products as well. On generators $a\otimes x$ and $b\otimes y$, evaluating the tensor compatibility equation against an extended product form $\phi\otimes\psi$ gives
$$
ab[X\otimes Y,x\otimes y,\phi\otimes\psi]
=a[X,x,\phi]\,b[Y,y,\psi].
$$
This is the product rule in $A$. Product forms from coordinate bases distinguish vectors in the scalar extension of the tensor product, so linearity gives tensor compatibility.

Rigidity of $C$ makes this monoidal natural transformation invertible. For $X$ with right dual $X^\vee$, both $L P$ and $R P$ send the evaluation and coevaluation to dual pairings, by strong monoidality and the triangle identities. Denote the two images of $X$ by $M,N$ and the corresponding paired objects by $M^\vee,N^\vee$. Naturality on the evaluation and coevaluation, combined with tensor and unit compatibility, says that $f=\tau_X$ and $g=\tau_{X^\vee}$ preserve these pairings. An inverse to $f$ is the composite
$$
N\longrightarrow M\otimes M^\vee\otimes N
\xrightarrow{\mathrm{id}\otimes g\otimes\mathrm{id}}M\otimes N^\vee\otimes N
\longrightarrow M
$$
using coevaluation for $M$ and evaluation for $N$. Precomposing with $f$ reduces to the triangle identity for $M$ by preservation of evaluation. Postcomposing with $f$ reduces to the triangle identity for $N$ by preservation of coevaluation. Thus $\tau$ gives a monoidal natural isomorphism $L G\cong R G$, since $L$ and $R$ on $\mathcal V$ act through the inclusion used in $P$.

### The ambient category

Let $D$ have objects $(V,t)$ with $V\in\mathcal V$ and $t:L V\xrightarrow{\sim}R V$. A map $h:(V,t)\to(W,s)$ is a linear map $h:V\to W$ with $s\circ L(h)=R(h)\circ t$. Write $U:D\to\mathcal V$ for the forgetful functor. It is faithful and reflects isomorphisms because the inverse of an invertible linear map satisfying the transition equation also satisfies it. Morphism spaces are $k$-linear subspaces of the underlying spaces of linear maps by linearity of $L,R$.

A finite diagram in $D$ gives isomorphic $L$- and $R$-diagrams. The preserved limits of those diagrams induce the transition on the underlying limit. The limit projections commute with the transitions by construction, and the induced map from any other cone satisfies the transition equation after composing with each $R$-projection, hence satisfies it by the limit property. For colimits the isomorphism of the two colimits defines the transition, and one tests compatibility by precomposing with the $L$-injections. Uniqueness follows from faithfulness. Thus $U$ preserves finite limits and colimits. It also reflects them. If a cone becomes limiting after applying $U$, its comparison map to the constructed limit becomes an isomorphism, so the comparison map is already an isomorphism in $D$. The same argument applies to colimits. The canonical coimage-to-image map becomes an isomorphism under $U$, since it preserves kernels and cokernels and $\mathcal V$ is abelian. It is therefore an isomorphism in $D$. This is the coimage-to-image criterion for a preadditive category with finite limits and colimits to be abelian.

Take the tensor product on underlying spaces, with transition the tensor product of the transitions transported by the tensor isomorphisms of $L,R$. The unit transition is $L\mathbf 1_{\mathcal V}\cong A\cong R\mathbf 1_{\mathcal V}$. The tensor maps, associators, unitors, and braidings of $\mathcal V$ satisfy the transition equations by naturality and the strong monoidal and braiding identities of $L,R$. Their coherence and symmetry in $D$ follow by faithfulness of $U$. Bilinearity of tensoring follows from that of the underlying tensor product. For a right dual, take the underlying right dual of $V$ and use the transition dual to $t^{-1}$ for the dual pairings preserved by $L,R$. The defining identities of the dual map give the transition equations for evaluation and coevaluation. Their triangle identities hold after forgetting, hence in $D$. Symmetry gives left duals as well.

The functor $I:C\to D$ sends $X$ to $(G X,\tau_X)$ and acts by $G$ on morphisms. Naturality gives the morphism equation. Exactness follows because $G$ is exact and $U$ reflects finite limits and colimits. The tensor and unit isomorphisms of $G$ satisfy the transition equations by monoidality of $\tau$, and their coherence and compatibility with the braiding follow upon forgetting. Thus $I$ is symmetric strong monoidal, and it is faithful and $k$-linear since $G$ is.

### Subobjects, fullness, and quotients

First let $W\subseteq P X$ be any subspace such that $[X,x,\phi]=0$ for each $x\in W$ and each form $\phi$ vanishing on $W$. For each $x\in W$, choose an arrow $(Y,y)\to(X,x)$ whose linear image has smallest dimension. The identity gives a candidate. The chosen image is contained in the image of any other arrow to $(X,x)$. Indeed, cofilteredness gives a common refinement of the two domains and then equalizes the composites to $(X,x)$. The resulting image is contained in both images and is equal to the chosen one by minimal dimension. For each $\phi$ vanishing on $W$, the zero criterion supplies an arrow to $(X,x)$ on whose image $\phi$ vanishes. Thus all such forms vanish on the chosen image. These forms cut out $W$, by extending a basis of $W$ to a basis of $P X$, so the chosen image lies in $W$ and contains $x$. Now choose an arrow into $X$ with image contained in $W$ of largest dimension, with the zero map as an initial candidate. The sum of this image and any of the images just constructed is realized by a map from the biproduct of the two domain objects. This sum still lies in $W$, and maximality forces it to equal the maximal image. Hence every $x\in W$ belongs to that image, which therefore equals $W$.

Suppose $i:V\hookrightarrow P X$ is injective and $\theta:L V\to R V$ satisfies $\tau_X\circ L(i)=R(i)\circ\theta$. Then $W=\operatorname{im} i$ satisfies the vanishing condition. For $x=i(v)$ and $\phi$ vanishing on $W$, evaluating the transition equation on $1\otimes v$ with $\phi_R$ gives $[X,x,\phi]=0$, since $\phi_R\circ R(i)$ extends the zero form $\phi\circ i$. By the preceding paragraph choose an arrow into $X$ with image $W$ under $P$. Replace it by its image inclusion $f:Z\hookrightarrow X$ in $C$. The range under $P$ is unchanged because the arrow onto that image is an epimorphism and $P$ takes epimorphisms to surjective maps. Exactness also makes $P(f)$ injective. The two injective maps onto $W$ give an isomorphism $e:P Z\cong V$ with $i\circ e=P(f)$. It intertwines $\tau_Z$ and $\theta$, since after composition with $R(i)$ the required equality is naturality for $f$, and $R(i)$ is injective by flatness.

In particular, for a monomorphism $(V,t)\to I(X)$ in $D$, the underlying map is injective because $U$ and the inclusion into modules preserve finite limits. Apply the preceding argument with $\theta=t$. Full faithfulness of the inclusion of $\mathcal V$ into modules identifies $e$ with an isomorphism in $\mathcal V$, and its transition equation gives $I(Z)\cong(V,t)$. This proves subobject closure.

For fullness, let $g:P X\to P Y$ underlie a morphism $I(X)\to I(Y)$. The graph inclusion into $P(X\oplus Y)$, with components $\mathrm{id}_{P X}$ and $g$, intertwines transitions with $\tau_X$ on its domain. This follows by adding the equations for the two components composed with the biproduct injections, using naturality for the injections and the transition equation for $g$. Apply the lifting argument for an injective map to the graph inclusion to obtain $f:Z\to X\oplus Y$ and $e:P Z\cong P X$. If $p:Z\to X$ and $q:Z\to Y$ are the components of $f$, then $P(p)=e$ and $P(q)=g\circ e$. Reflection of isomorphisms makes $p$ invertible, so $q\circ p^{-1}$ maps to $g$. Faithfulness of forgetting identifies its image under $I$ with the original morphism.

Finally, an epimorphism $I(X)\twoheadrightarrow B$ has kernel isomorphic to $I(Z)$ by subobject closure. By fullness its kernel inclusion then comes from a map $Z\to X$. Exactness carries the cokernel of that map to $B$ up to isomorphism, since an epimorphism in an abelian category is the cokernel of its kernel. This gives quotient closure.

### Heredity

All objects of $\mathcal V$ are projective since surjective maps of vector spaces have linear sections, obtained by lifting a basis of the target. We first prove that for any short exact sequence $S$ in $D$ and any epimorphism $p:E\twoheadrightarrow S_1$, its extension class in $\operatorname{Ext}^1(S_3,S_1)$ lifts to $\operatorname{Ext}^1(S_3,E)$ along $p$.

The sequence splits under $U$ by projectivity of $U S_3$. In this splitting the transition of $S_2$ is the block matrix
$$
\begin{pmatrix}t_1&b\\0&t_3\end{pmatrix}
$$
where $t_1,t_3$ are the transitions of the ends and $b:L(U S_3)\to R(U S_1)$. The diagonal and zero blocks follow from the transition equations for the inclusion and projection. Choose a section $s:U S_1\to U E$ of $U(p)$ using projectivity of $U S_1$ and exactness of $U$. On $U E\oplus U S_3$ put the transition
$$
\begin{pmatrix}t_E&R(s)\circ b\\0&t_3\end{pmatrix}.
$$
It is invertible, factoring as an upper triangular shear with identity diagonal followed by the diagonal isomorphism with entries $t_E,t_3$. The inverse shear negates its off-diagonal entry. The inclusion of $E$ and projection to $S_3$ commute with this transition and form a short exact sequence, since the underlying biproduct sequence is split exact and $U$ reflects exactness. There is a map of short exact sequences to $S$, with end maps $p$ and $\mathrm{id}_{S_3}$, whose middle map in the splittings is diagonal with entries $U(p)$ and $\mathrm{id}_{U S_3}$. Its transition equation holds on the first summand by compatibility of $p$ and on the second because $R(U(p))\circ R(s)\circ b=b$. Naturality of the short exact sequence class gives the claimed lift.

For the next step, positive-degree Ext classes in an abelian category can be killed by pullback along epimorphisms in the first variable. In the derived-category description used in Lean, an element of $\operatorname{Ext}^n(X,Y)$ is represented by a derived morphism from $X$ in cochain degree $0$ to $Y$ in degree $-n$. The right-fraction theorem for derived morphisms gives a roof through a complex $Q$ concentrated in degrees at most $0$, with a quasi-isomorphism $\pi:Q\to X[0]$ on the source side. The bound is available by good truncation in degree $0$, which preserves cohomology since the roof complex is quasi-isomorphic to $X[0]$. The degree-zero component $Q^0\to X$ is epi because it factors through the quotient $Q^0\twoheadrightarrow H^0(Q)$ followed by the cohomology isomorphism of $\pi$. The identity in degree zero gives a chain map from $Q^0$ concentrated in degree zero to $Q$, since $Q^1=0$. Its composite with the target side of the roof is zero because $n>0$, while the composite with $\pi$ is the epimorphism just constructed. This proves effacement of the class. The argument applies to $D$ with the standard derived-category Ext groups.

Take $\alpha\in\operatorname{Ext}^n(X,T)$ in $D$, with $n\ge 2$. Choose an epimorphism $B\twoheadrightarrow X$ killing $\alpha$ and let $S$ be its short exact kernel sequence, with kernel $J$. The map $\operatorname{Ext}^{n-1}(J,T)\to\operatorname{Ext}^n(X,T)$ in the contravariant long exact sequence composes a class with $[S]$. By exactness, its image is the kernel of pullback along $B\twoheadrightarrow X$. Thus there is a $\beta\in\operatorname{Ext}^{n-1}(J,T)$ with $\alpha=\beta\circ[S]$. For $n=2$, choose $q:F\twoheadrightarrow J$ killing $\beta$ by the same effacement argument. The lift just proved writes $[S]=q_*\gamma$ with $\gamma\in\operatorname{Ext}^1(X,F)$. Associativity of Ext composition gives $\alpha=(q^*\beta)\circ\gamma=0$. For $n>2$, induction on $n$, applied to $J,T$, gives $\beta=0$ and hence $\alpha=0$. The closed natural-number tests used by Lean's decision procedure in the degree-two step are $0<0+2$ and $0<1$. Both were machine-checked as true.

### The Tannakian conditions for the ambient category

The composite of $U$ with the inclusion into finite-dimensional $K$-vector spaces is a faithful exact $k$-linear symmetric strong monoidal fibre functor for $D$, over the same extension $K$. The scalar map for the unit of $D$ is bijective because full faithfulness of $I$ identifies the endomorphisms of $\mathbf 1_C$ with those of $I(\mathbf 1_C)$, and conjugation by the unit isomorphism identifies the latter with the endomorphisms of $\mathbf 1_D$. Both identifications respect scalar multiples of the identity by $k$-linearity. Together with the duals and the bilinear tensor product already constructed, this proves that $D$ is Tannakian over $k$. The rank representatives are indexed by a copy of $\mathbb N$ in universe $\max(u,v,w)$. The coefficient ring and the carriers of the scalar extensions also lie in that universe. Each transition isomorphism is given by two linear maps between those carriers, so the object and morphism types of $D$ have the required sizes. The embedding and heredity conclusions now give the theorem.

## Lean statements

- In the namespace `OMA.S_mo_498243`, `HasFibreFunctor` specifies the functor over a field extension, `IsTannakian` collects the Tannakian hypotheses, `IsHereditary` requires projective dimension at most one in the sense of higher Ext vanishing, and `IsTannakianEmbedding` specifies the functor and its essential image. The target `OMA.S_mo_498243.main` states the existence theorem and `OMA.solution` proves its type. [Lean statement](statement.lean) · [Lean proof](proof.lean)
- In `Mo498243.S140`, `coeff_zero_iff` tests vanishing of a coefficient at a later stage, `exists_least_support` supplies the least image for a vector, and `exists_map_range_eq` recovers a subspace from vanishing coefficients. `coeffRing`, `scalarAgreement`, and `transitionIso` construct the ring, the agreement of the two maps on the base field, and the monoidal transition isomorphism. `subobject_lift` and `full_transition` recover subobjects and intertwining maps.
- `Mo498243.IsoData` is the category of objects with transitions. `Mo498243.IsoData.abelian` gives its abelian structure, and `Mo498243.IsoData.extClass_lifts_of_split_underlying` gives the lift of a short exact sequence class from an underlying splitting and section. `Mo498243.effaceExt` kills positive-degree classes by pullback along epimorphisms, and `Mo498243.hereditary_of_lifted_classes` deduces higher Ext vanishing from the lifting property. `Mo498243.IsoData.hereditaryOverRankVect` applies this to the category over the rank representatives.
- `Mo498243.S140.reconstructEmbedding` assembles the hereditary Tannakian category and the embedding from the given fibre functor and scalar endomorphisms of the source unit.
