# A counterexample to a Cartesian pushout along a smooth reduction

## Source and exact scope

The source asks for a scheme square formed by the reduction immersion of a nonreduced complex scheme and a proper map from its smooth reduction to a reduced complex scheme. The required square must be both a pullback and a pushout in schemes. [MathOverflow 140363 (2013)](https://mathoverflow.net/questions/140363).

**Counterexample.** There exist a nonreduced scheme $X$ over $\mathbb C$ with smooth reduction $Y=X_{\mathrm{red}}$, a reduced scheme $Z$ over $\mathbb C$, and a proper morphism $f:Y\to Z$ over $\mathbb C$, such that the square with top arrow $i:Y\hookrightarrow X$ and left arrow $f$ admits no completion to both a pullback and a pushout.

## Proof

### The thickening and its reduction

Take $k=\mathbb C$. Glue two copies of $\operatorname{Spec}(k[t,\epsilon]/(\epsilon^2))$ along their open loci $t\ne0$, with common overlap $\operatorname{Spec}(k[t,t^{-1},\epsilon]/(\epsilon^2))$. The two ring maps to the overlap send the first chart's variables to $t,\epsilon$ and the second chart's variables, denoted $s,\eta$, to $t^{-1},t^{-1}\epsilon$. The first map is localization. The second also gives an open immersion, as it is localization followed by the overlap automorphism $(t,\epsilon)\mapsto(t^{-1},t^{-1}\epsilon)$. Applying this automorphism twice fixes both variables.

Let $X$ be the glued scheme. It is nonreduced since the first affine chart has the nonzero nilpotent $\epsilon$. On each chart the nilradical is exactly the square-zero variable ideal, since its quotient is the domain $k[t]$ or $k[s]$. Reducing the gluing gives the two affine lines joined by $s=t^{-1}$, the projective line $Y$. The natural maps on the reduced charts induce $i:Y\hookrightarrow X$ and the projections forgetting the square-zero directions glue to $x_Y:X\to Y$, with $x_Y\circ i=\mathrm{id}_Y$. These maps agree on the overlaps by the displayed substitutions. The reduction immersion is surjective on points because a prime ideal contains every nilpotent. It is a monomorphism and is not an isomorphism by nonreducedness of $X$.

Set $Z=\operatorname{Spec} k$ and let $f$ be the structure morphism of $Y$. It is smooth since it is locally the structure map of a polynomial ring in one variable. It is proper by the valuative criterion. The scheme is quasi-compact and locally of finite type by its two charts, and quasi-separated because their overlap is affine. Over a valuation ring with fraction field $K$, a generic point of a test map to $Y$ has a coordinate $u\in K$ in one of the charts. If $u$ is in the ring, extend using that coordinate. Otherwise $u\ne0$ and $u^{-1}$ is in the valuation ring, so use the other chart. For uniqueness, each lift lands in a chart containing the image of the closed point because an open containing the closed point of a local spectrum contains all its points. If two lifts use one chart, equality over $K$ implies equality of their coordinates in the ring. If they use different charts, their coordinates multiply to one in $K$, hence in the valuation ring. They then agree by the overlap gluing. The map $x=f\circ x_Y:X\to Z$ makes $f=x\circ i$, so the data are over $k$ as required.

### Injectivity on global functions rules out the pullback

We claim that restriction $\Gamma(X,\mathcal O_X)\to\Gamma(Y,\mathcal O_Y)$ is injective. A section restricting to zero on $Y$ has chart expressions $\epsilon P(t)$ and $\eta Q(s)$, with $P,Q$ ordinary polynomials. Compatibility on the overlap gives
$$
P(t)=t^{-1}Q(t^{-1}).
$$
The left uses only exponents at least zero, and the right only exponents at most $-1$. Comparing Laurent coefficients gives both polynomials zero. Since the two charts cover $X$, the section is zero. Lean verifies the coefficient comparison by checking the effect of truncation on each monomial.

Suppose maps $j:X\to W$ and $g:Z\to W$ complete the data to a pullback square. Since $i$ is onto on points and $Z$ has only one point, all of $j(X)$ lies at the image of that point under $g$. Choose an affine open neighborhood $V$ of that image. Both $j$ and $g\circ x$ factor through $V$ and agree on $Y$ by commutativity. Maps into the affine scheme $V$ are determined by their induced maps to global functions. By injectivity of restriction, the two maps from $X$ to $V$ induce the same maps on global functions, hence agree. Thus $j=g\circ x$.

Now the pair $(\mathrm{id}_X,x)$ is compatible with the maps to $W$. By the pullback property it yields a morphism $l:X\to Y$ with $i\circ l=\mathrm{id}_X$. Since $i$ is a monomorphism, $l\circ i=\mathrm{id}_Y$ as well, contrary to $i$ not being an isomorphism. The pullback property is already impossible.

## Lean statements

`OMA.S_mo_140363.main` states the proposed simultaneous pullback and pushout. `OMA.thickScheme` and `OMA.thickReduction` give the square-zero thickening and its reduction, `OMA.thickEmbedding_mono_global` proves injectivity on global functions, and `OMA.mo140363_noPbOfMonoSections` rules out the pullback. `OMA.disproof` applies these to the proper structure map. [Audited statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030021/results/mo-140363/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030021/results/mo-140363/proof.lean).
