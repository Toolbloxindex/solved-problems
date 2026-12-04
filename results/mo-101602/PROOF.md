# A counterexample to the claim that every scheme’s absolute diagonal is a strong immersion

## Source and exact scope

Martin Brandenburg's MathOverflow problem asks whether the diagonal of every scheme is a strong immersion. Here a strong immersion means an open immersion followed by a closed immersion. The product in the problem is the absolute product of schemes, taken over the terminal scheme $\operatorname{Spec}\mathbb Z$. [MathOverflow problem 101602](https://mathoverflow.net/questions/101602)

The Lean declaration expresses the statement from LeftToSolve's open-math-agents repository (commit ef7173b4423fb9883988745e598c41ca84451c7a). The construction answers the problem in full. It gives a scheme whose diagonal does not identify it with an open subscheme of any closed subscheme of its absolute square. The construction works in each universe of schemes and rules out intermediate schemes in that universe.

**Counterexample.** In any universe of schemes, there exists a scheme $X$ such that for every scheme $Z$ in that universe and every pair of morphisms $i\colon X\to Z$ and $j\colon Z\to X\times_{\operatorname{Spec}\mathbb Z}X$, if $i$ is an open immersion and $j$ is a closed immersion, then $j\circ i\ne\Delta_X$.

## Proof

### The affine chart and the gluing

For $n\ge 0$, let $R_n=\mathbb Z/(2^{n+1}\mathbb Z)$ and put
$$
R=\prod_{n\ge 0} R_n,\qquad A=R[t],\qquad S=\operatorname{Spec}A.
$$
Write $e_n\in R$ for the element with coordinate $1$ at $n$ and $0$ elsewhere. Regard elements of $R$ as constants in $A$. Let $s\colon S\to S$ be induced by the substitution $t\mapsto -t$ fixing $R$. Applying this substitution twice fixes both the constants and $t$, so $s^2=\operatorname{id}_S$.

Write $D(f)$ for the principal open of primes avoiding $f$. Define the opens
$$
D=D(2),\qquad E=\bigcup_{n\ge 0}D(e_n)
$$
in $S$. The element $2e_n$ has $(n+1)$-st power zero, since its only possibly nonzero coordinate is in $R_n$, where $2^{n+1}=0$. Hence $D(2)\cap D(e_n)=D(2e_n)=\varnothing$, since every prime contains every nilpotent. Thus $D$ and $E$ are disjoint. The involution $s$ preserves each $D(e_n)$ because it fixes $e_n$, so it restricts to an involution of $E$.

Let $W=D\cup E$, and let $\tau\colon W\to W$ equal the identity on $D$ and $s|_E$ on $E$. Each restriction agrees with itself on the corresponding self-overlap, and on the empty mixed overlaps there is a unique morphism to $W$. Thus the restrictions glue to a morphism whose square is the identity on both opens and hence on $W$. Let $u\colon W\hookrightarrow S$ be the inclusion. Since $\tau$ is an isomorphism, both $u$ and $u\circ\tau$ are open immersions. Use these as the two maps from the shared overlap $W$ into the two copies of $S$. The two-chart scheme gluing theorem applies with reverse identification given by the inverse, and the cocycle condition for distinct charts is vacuous. It gives open chart embeddings $a,b\colon S\to X$ with $a\circ u=b\circ u\circ\tau$. In particular, if $\iota_D$ and $\iota_E$ denote the inclusions into $S$, then
$$
a\circ\iota_D=b\circ\iota_D,\qquad
a\circ\iota_E=b\circ s\circ\iota_E.
$$

### Coordinate maps and the dual-number test

For each $n\ge 0$ let $P_n=\operatorname{Spec}(R_n[t])$ and let $p_n\colon P_n\to S$ be induced by applying the $n$-th coordinate projection to every coefficient. These maps jointly detect equality of global sections on $S$. Indeed, global sections on these affine schemes identify naturally with their defining rings, and equality of the projected polynomials for every $n$ gives equality of every coordinate of every coefficient. Also, the projection sends $e_n$ to $1$, so $p_n$ has image in $D(e_n)\subseteq E$. A morphism with image in an open subscheme factors through the open inclusion, by restriction of its underlying map and its map of sheaves. The gluing relation on $E$ therefore gives
$$
a\circ p_n=b\circ s\circ p_n\qquad(n\ge 0).
$$

For every $m\ge 0$, the coordinate of $2^m$ at $m$ is nonzero in $R_m$, since $0<2^m<2^{m+1}$. Thus $2$ is nonnilpotent in $R$. Since the nilradical is the intersection of the prime ideals, there is a prime $\mathfrak p$ of $R$ avoiding $2$. Take $K=\operatorname{Frac}(R/\mathfrak p)$ and let $f\colon R\to K$ be the quotient map followed by the inclusion into the fraction field. The quotient is a domain and the inclusion is injective, so $f(2)\ne 0$.

Let $B=K[\varepsilon]/(\varepsilon^2)$, with $\varepsilon$ also denoting the class in $B$. Set $T=\operatorname{Spec}B$ and $T_0=\operatorname{Spec}K$. Let $q\colon T\to S$ be induced by evaluating polynomials at $\varepsilon$ with coefficients mapped by $f$ into the constants of $B$. Let $r\colon T_0\to T$ be induced by the quotient that sends $\varepsilon$ to zero. The spectrum of $B$ has one point. Every prime contains the nilpotent $\varepsilon$, and an element with nonzero constant term is a unit, so every prime is exactly $(\varepsilon)$, which is prime because its quotient is the field $K$. Also, $T_0$ has a point since $K$ is a field.

The map defining $q$ sends $2$ to the unit $f(2)$, so $q$ lands in $D$ and the gluing relation on $D$ gives $a\circ q=b\circ q$. The two ring maps defining $q$ and $s\circ q$ agree on constants and send $t$ to $\varepsilon$ and $-\varepsilon$, respectively. Both give zero on $t$ after the quotient defining $r$. Consequently
$$
s\circ q\circ r=q\circ r,\qquad s\circ q\ne q.
$$
For the inequality, equality of the scheme morphisms would imply equality of the ring maps, by faithfulness of the affine spectrum construction. Comparing the coefficients of $\varepsilon$ in their values on $t$ would give $-1=1$ in $K$, and adding $1$ would give $f(2)=0$. The numerical normalization in Lean checks the single equality $(2 : K)=1+1$ for the arbitrary field $K$ used in this calculation.

### Obstruction to a strong factorization

Suppose $\Delta_X=j\circ i$, with $i\colon X\to Z$ an open immersion and $j\colon Z\to X\times X$ a closed immersion. Form the morphism $g=(a,b\circ s)\colon S\to X\times X$ and the pullback $Y=S\times_{X\times X}Z$. The projection $c\colon Y\to S$ is a closed immersion by stability under base change.

For every $n$, the relation on $P_n$ gives $g\circ p_n=\Delta_X\circ a\circ p_n$. Therefore the pair of maps $p_n$ and $i\circ a\circ p_n$ defines a map $\ell_n\colon P_n\to Y$ by the pullback property, with $c\circ\ell_n=p_n$. If two global sections on $S$ agree after pulling back to $Y$, they agree on every $P_n$ after further pullback along $\ell_n$. The coordinate argument then gives equality on $S$. Thus the pullback map $c^*\colon\Gamma(S,\mathcal O_S)\to\Gamma(Y,\mathcal O_Y)$ is injective. A closed immersion into an affine scheme has affine source and induces a surjection on global sections. Here $S$ is affine, so both schemes are affine and $c^*$ is an isomorphism. The natural identification of an affine scheme with the spectrum of its global sections now makes $c$ an isomorphism. Composing $c^{-1}$ with the other projection gives $k\colon S\to Z$ with $j\circ k=g$.

On $T_0$, the maps $k\circ q\circ r$ and $i\circ a\circ q\circ r$ to $Z$ have the same composite with $j$. For the first map the composite has product components $a\circ q\circ r$ and $b\circ s\circ q\circ r$. The second component equals $a\circ q\circ r$ by $s\circ q\circ r=q\circ r$ and $b\circ q=a\circ q$. The composite for the second map is $\Delta_X\circ a\circ q\circ r$, with both components equal to $a\circ q\circ r$. Since a closed immersion is a monomorphism, $k\circ q\circ r=i\circ a\circ q\circ r$.

The unique point of $T$ is the image under $r$ of the point of $T_0$. The preceding equality therefore puts the entire point image of $k\circ q$ inside the open image of $i$. The open immersion property gives a factorization $k\circ q=i\circ m$ for a morphism $m\colon T\to X$. Composing with $j$ gives $g\circ q=\Delta_X\circ m$. Its components yield
$$
a\circ q=m=b\circ s\circ q.
$$
Since $a\circ q=b\circ q$, we get $b\circ s\circ q=b\circ q$. The chart map $b$ is an open immersion and hence a monomorphism, so $s\circ q=q$. This contradicts the dual-number computation, proving that the displayed gluing gives a scheme whose diagonal admits no strong factorization.

## Lean statements

- `OMA.S_mo_101602.IsStrongImmersion` defines the open-then-closed factorization property. `OMA.S_mo_101602.main` states that every absolute diagonal has this property. [Lean statement](statement.lean)
- `mo101602_pair'` and `mo101602_pair` package the two-chart gluing data, and `mo101602_pair_condition` gives the overlap equality. `mo101602_empty_hom` gives uniqueness of a morphism from an empty scheme to a fixed target, used for the compatibility on the mixed overlaps of $D$ and $E$. `mo101602_glue` constructs the scheme and its chart relations from the disjoint opens and the involution.
- `mo101602_coord_inj` shows that the coordinate projections detect equality of polynomials, and `mo101602_appTop_inj` transfers this to global sections. `mo101602_neg_invol` and `mo101602_s_sq` verify the involution on rings and schemes. `mo101602_component_nil` and `mo101602_DE` give nilpotence of $2e_n$ and disjointness of the opens. `mo101602_s_mem` gives invariance of $E$, and `mo101602_p_mem` puts each coordinate spectrum in $E$.
- `mo101602_two_non_nilpotent` shows that $2$ is nonnilpotent in the product ring. `mo101602_exists_field` gives a field receiving a map from that ring with nonzero image of $2$. `mo101602_dual_subsingleton` shows that the spectrum of the dual numbers has at most one point. `mo101602_test` constructs the test maps, verifies that $q$ lands in $D$, and establishes agreement after $r$ and disagreement on $T$.
- `mo101602_obstruction` rules out a strong factorization under the affine chart, coordinate detection, and test-map hypotheses. `OMA.disproof` verifies these hypotheses for the glued scheme and proves the negation of the proposition stated by `OMA.S_mo_101602.main`. [Lean proof](proof.lean)
