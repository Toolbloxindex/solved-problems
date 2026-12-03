# Higher Tor vanishes for coherent sheaves pulled back from opposite factors

## Source and exact scope

The 2020 MathOverflow problem asks about coherent sheaves on two schemes over $\mathbb C$ and their inverse images on the product. Coherence in the checked statement means quasi-coherence and, on each affine open, a finite module of sections such that every map from a finite free module has finitely generated kernel. The conclusion is stated at each stalk, over the local ring of the fiber product. [MathOverflow 369542](https://mathoverflow.net/questions/369542)

**Theorem.** Let $X,Y$ be schemes over $\mathbb C$, with coherent structure-sheaf modules $E,F$ respectively. Let $Z=X\times_{\mathbb C}Y$ with projections $p,q$. For every $i>0$ and every $z\in Z$,
$$
\operatorname{Tor}^{\mathcal O_{Z,z}}_i\bigl((p^*E)_z,(q^*F)_z\bigr)=0.
$$

## Proof

### Tensoring from opposite factors

Work over $k=\mathbb C$. For a flat map of commutative rings $j:B\to R$, let $U$ be an $R$-module that is flat when regarded as a $B$-module, and let $N$ be a $B$-module. Then $\operatorname{Tor}^R_i(U,R\otimes_B N)=0$ for $i>0$. To see this, take a projective resolution $P_\bullet\to N$ over $B$. Flatness of $R$ makes extension of scalars exact, and the extension of a projective module is projective because a direct summand of a free module extends to a direct summand of a free module. Thus $R\otimes_B P_\bullet$ resolves $R\otimes_B N$. The complex obtained by tensoring it over $R$ with $U$ has underlying $B$-complex $U\otimes_B P_\bullet$. The isomorphism in each degree sends $u\otimes(r\otimes v)$ to $ru\otimes v$, with inverse $u\otimes v\mapsto u\otimes(1\otimes v)$, and commutes with the differentials. The latter complex is exact in positive degrees by flatness of $U$ over $B$. Exactness of a complex of $R$-modules can be checked on its underlying $B$-modules, so the claimed Tor groups vanish.

For $k$-algebras $A,B$ let $R=A\otimes_k B$. The map $B\to R$, $b\mapsto1\otimes b$, is flat since $R\cong B\otimes_k A$ is a free $B$-module, using a vector-space basis of $A$ over $k$. If $M$ is an $A$-module, the $R$-module $R\otimes_A M$ restricts to the free $B$-module $B\otimes_k M$. The isomorphism is $(a\otimes b)\otimes m\mapsto b\otimes am$, with inverse $b\otimes m\mapsto(1\otimes b)\otimes m$. The preceding result gives
$$
\operatorname{Tor}_i^R(R\otimes_A M,R\otimes_B N)=0\qquad(i>0).
$$

We also use preservation of this vanishing under a flat map $R\to S$. Given a projective resolution of the second $R$-module, extension to $S$ again gives a projective resolution. Tensoring that resolution with the extended first module is the extension to $S$ of the original tensor complex by associativity of tensor product. Flatness preserves exactness at each degree where the original Tor vanishes.

### Passing to the stalks

Fix $z\in Z$ and take affine opens $U=\operatorname{Spec}A$ and $V=\operatorname{Spec}B$ containing its two projections. Their fiber product is the open subscheme $p^{-1}(U)\cap q^{-1}(V)$, canonically $\operatorname{Spec}R$ with $R=A\otimes_k B$. The restricted projections correspond to the canonical ring maps $A\to R$ and $B\to R$. Quasi-coherence identifies the restrictions of $E,F$ with the sheaves of modules $M=\Gamma(U,E)$ and $N=\Gamma(V,F)$. Pullback of such a sheaf along a map of affine schemes corresponds to extension of scalars. This identification can be obtained from the adjunction of pullback to pushforward: on affine quasi-coherent modules pushforward is restriction of scalars, whose left adjoint is extension of scalars.

Thus on $\operatorname{Spec}R$ the two pullbacks correspond to $R\otimes_A M$ and $R\otimes_B N$. Let $\mathfrak p$ be the prime corresponding to $z$ on this chart. The stalk of the sheaf associated to an $R$-module $W$ is $W_{\mathfrak p}$: the principal opens containing $\mathfrak p$ give a basis and the direct limit of their localized modules is localization at $\mathfrak p$. An open immersion identifies the stalks of a sheaf on the ambient scheme with the stalks of its restriction, since the neighborhoods inside the open subscheme are cofinal. The local ring is correspondingly identified with $R_{\mathfrak p}$. Since $R\to R_{\mathfrak p}$ is flat, apply the base-change argument to the vanishing over $R$ and then use the stalk identifications. This gives the displayed conclusion for the arbitrary $z$ and $i$.

## Lean statements

`OMA.S_mo_369542.main` states the stalkwise vanishing and `IsCoherent` specifies the hypothesis on the sheaves. In `Mo369542`, `tor_relative` proves the affine tensor calculation, `tor_flat_baseChange` passes vanishing along a flat ring map, and `tor_on_affine_product_stalk` and `tor_scheme_product` identify the required stalks. `OMA.solution` proves `main`. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030013/results/mo-369542/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030013/results/mo-369542/proof.lean)
