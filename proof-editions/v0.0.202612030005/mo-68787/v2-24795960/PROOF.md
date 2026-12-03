# Torsion-free injective quasi-coherent sheaves on integral schemes are direct sums of rational-function sheaves

## Source and exact scope

The [2011 MathOverflow problem](https://mathoverflow.net/questions/68787) asks for the sheaf analogue of the decomposition of a torsion-free injective module over a domain. Here $X$ is an integral scheme, torsion-freeness means that the sections on each nonempty open are torsion-free over the ring of regular functions on that open, and injectivity is in the full subcategory of quasi-coherent modules. For the generic point $\eta$ with function field $K$, write $j:\operatorname{Spec}K\to X$ for the canonical map and $\mathcal K_X=j_*\mathcal O_{\operatorname{Spec}K}$.

**Theorem.** Every torsion-free injective quasi-coherent $\mathcal O_X$-module $\mathcal F$ on an integral scheme $X$ is isomorphic, as an $\mathcal O_X$-module, to $\bigoplus_{i\in I}\mathcal K_X$ for some set $I$.

## Proof

Let $V=\mathcal F_\eta$, a $K$-vector space, and put $\mathcal G=j_*\widetilde V$. Every nonempty open contains $\eta$, so $\mathcal G$ has sections $V$ there, with identity restriction between nonempty opens under these identifications. It has zero sections on the empty open. On a nonempty affine chart $\operatorname{Spec}R$, the generic point corresponds to the zero prime of the domain $R$ and $K=\operatorname{Frac}(R)$. The restriction of $\mathcal G$ is the sheaf associated to $V$ as an $R$-module. Indeed on a nonempty principal open of the chart, every localization denominator already acts invertibly on $V$, so its localization is again $V$ with the given restriction maps. This proves quasi-coherence.

Sending each section to its germ at $\eta$ defines a map $a:\mathcal F\to\mathcal G$. On an affine chart its section map is the localization of the torsion-free $R$-module of sections at the nonzero elements of $R$. In a localization a section maps to zero exactly when it is killed by one of these elements, so the map is injective. For a section on any open, vanishing of its germ then implies its restriction is zero on every nonempty affine subchart, hence the section is zero. On the empty open the section space is zero. Thus $a$ is a monomorphism, also in the full subcategory of quasi-coherent modules.

By injectivity, the identity on $\mathcal F$ extends along $a$ to $r:\mathcal G\to\mathcal F$, with $ra=1_{\mathcal F}$. Endomorphisms of $\mathcal G$ are determined by their composites with $a$. Indeed, given $v\in\mathcal G(U)=V$ on a nonempty $U$, the element $v$ is a germ of some section of $\mathcal F$ on a neighborhood $W$ of $\eta$. Endomorphisms agreeing after $a$ agree on this germ in $\mathcal G(W)$. Restrict to $U\cap W$, which is nonempty, and use that restriction in $\mathcal G$ is the identity on $V$. They therefore agree on $v$ on $U$. This holds on every open, proving the determination claim. Apply it to $ar$ and $1_{\mathcal G}$, whose composites with $a$ agree. This gives $ar=1_{\mathcal G}$ and $\mathcal F\cong\mathcal G$.

Choose a $K$-basis of $V$ indexed by $I$, so $V\cong\bigoplus_{i\in I}K$. For every nonempty open, the induced maps from the copies of $\mathcal K_X$ into $\mathcal G$ give the direct sum of those modules of sections. On the empty open all sections are zero. Hence the presheaf direct sum is already a sheaf, since it is identified on all opens and restriction maps with $\mathcal G$. It is therefore also the coproduct of the rational-function sheaves in the category of modules. This proves the claimed isomorphism.

## Lean statements

OMA.S_mo_68787.main states the decomposition of the underlying module sheaf for torsion-free injective objects of the quasi-coherent subcategory. OMA.solution proves the statement. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030013/results/mo-68787/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030013/results/mo-68787/proof.lean)
