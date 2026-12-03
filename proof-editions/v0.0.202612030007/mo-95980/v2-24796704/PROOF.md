# A universal homeomorphism giving a counterexample to invariance of formally étale schemes

## Source and exact scope

[Lars's MathOverflow problem (2012)](https://mathoverflow.net/questions/95980) asks whether the usual topological invariance for étale schemes extends to formally étale schemes. The audited assertion permits either a closed immersion of locally Noetherian schemes that is a homeomorphism or a universal homeomorphism with no Noetherian hypothesis. For a scheme $X$, let $\mathrm{FEt}(X)$ be the full subcategory of $X$-schemes whose structure morphism is formally étale on affine open pairs. The proposed equivalence is required to agree with pullback up to natural isomorphism after inclusion into the slice over the new base.

**Counterexample.** There is a universal homeomorphism $i:X_0\to X$ for which no equivalence $\mathrm{FEt}(X)\simeq\mathrm{FEt}(X_0)$ agrees with pullback along $i$ in the indicated sense. The example uses the unrestricted universal-homeomorphism alternative.

## Proof

Let $P$ be the perfect closure of $\mathbb F_2[t]$ in characteristic two. Equivalently, it is the direct limit of copies of $\mathbb F_2[t]$ with transition map squaring. Squaring on $\mathbb F_2[t]$ is injective, so the initial ring embeds in $P$. Every element $b$ of $P$ has $b^{2^n}\in\mathbb F_2[t]$ for some $n$, by taking a representative at stage $n$. Squaring is surjective in $P$ since an element represented by a polynomial at stage $n$ has a square root represented by that same polynomial at stage $n+1$.

Put $R=P/(t)$. Squaring remains surjective, and a square root $r$ of $t$ in $P$ gives a nonzero square-zero class in $R$. To see nonvanishing, if $r=tb$ then $t=t^2b^2$. Choose $n$ so that $b^{2^n}=a\in\mathbb F_2[t]$. Raising this equality to $2^n$ and using injectivity of the initial inclusion gives
$$
t^{2^n}=t^{2^{n+1}}a^2
$$
in $\mathbb F_2[t]$. The coefficient of $t^{2^n}$ is one on the left and zero on the right, a contradiction.

Let $I$ be the nilradical of $R$. For each $x\in I$, surjectivity of squaring gives $x=y^2$. Since $x$ is nilpotent, so is $y$, giving $x\in I^2$ and hence $I^2=I$. The ring $R$ is non-Noetherian. If it were Noetherian, the ideal $I$ would be finitely generated, and Nakayama’s lemma would give $I=0$ because the nilradical is contained in the Jacobson radical. This contradicts the nonzero class of $r$. A quotient with idempotent kernel is formally étale. Indeed an $R$-algebra map from $R/I$ into $B/J$ across a square-zero ideal $J$ means the image of $I$ in $B$ lies in $J$. Because $I=I^2$, its image lies in $J^2=0$, so the structure map factors through $R/I$ in $B$, and the lift is unique. The same argument applies to nilpotent $J$ by iterating the idempotence equality.

Set $X=\operatorname{Spec}R$, $X_0=\operatorname{Spec}(R/I)$ and let $i$ be the induced morphism. The quotient is formally étale on the affine schemes: on an affine open pair, the restrictions of the two structure-sheaf maps to the opens are étale, so the composite from $R$ is formally étale. The restriction from $R$ to the target affine open is formally unramified. By the lifting criterion this descends formal étaleness to the map of sections for the open pair: a lift over $R$ is automatically linear over the target-open ring because the two maps from that ring agree modulo the nilpotent ideal and formal unramifiedness gives uniqueness. Thus $i$ is an object of $\mathrm{FEt}(X)$.

The morphism $i$ is a closed immersion, and its image is the entire space because every prime contains $I$. After any base change the extended ideal remains nil, since every element is a finite sum of multiples of images of nilpotents. The same argument on affine opens shows the pullback is again a surjective closed immersion and thus a homeomorphism on spaces. But $i$ is not an isomorphism, since $R\to R/I$ kills the nonzero class of $r$.

The objects $i$ and $\operatorname{id}_X$ of $\mathrm{FEt}(X)$ are not isomorphic: an isomorphism from $i$ to $\operatorname{id}_X$ over $X$ would have underlying map $i$. Both objects pull back to copies of $\operatorname{id}_{X_0}$. For $i$ this follows from $X_0\times_X X_0\simeq X_0$ because $i$ is a monomorphism. If the proposed equivalence existed, its two images would therefore be isomorphic in the slice over $X_0$. Fullness of $\mathrm{FEt}(X_0)$ makes this an isomorphism there, and an equivalence reflects isomorphism of objects. This contradicts the preceding distinction.

## Lean statements

`OMA.S_mo_95980.main` states the proposed equivalence with its pullback compatibility. `mo95980_squares` and `mo95980_nilpotent` establish the two properties of $R$. `mo95980_reduction_obstruction` constructs the formally étale reduction, and `OMA.disproof` uses the failure to distinguish the two slice objects. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030007/results/mo-95980/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030007/results/mo-95980/proof.lean)
