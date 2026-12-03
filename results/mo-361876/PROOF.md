# Torsion grade bounds characterize the existence of finite flat injective chains from the left regular module

## Source and exact scope

Mare’s MathOverflow problem asks whether, for a two-sided Noetherian ring and each natural number $n\ge 2$, dominant dimension at least $n$ is equivalent to grade at least $n$ for the torsion submodule of every finitely generated module. The problem measures dominant dimension by the index of the first nonflat term in a minimal injective coresolution of the **right** regular module, starting at index zero and taking the dimension to be infinite if every term is flat. [MathOverflow problem 361876](https://mathoverflow.net/questions/361876)

Statement credited to @scipher888. The Lean statement comes from the upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`.

The theorem is a supporting result for the problem. Over a two-sided Noetherian ring, for each natural number $n\ge 2$, the torsion submodule of every finitely generated left module has vanishing Ext into the left regular module in degrees $0$ through $n-1$ exactly when the left regular module starts a chain of $n$ short exact sequences with flat injective middle terms. The chain condition permits any middle terms with those properties. Relating it to the right-sided minimal coresolution in the problem requires a separate comparison.

The theorem uses left $A$-modules, including the regular module used as the second argument of $\operatorname{Ext}_A$. The torsion submodule is

$$
t(M)=\bigcap_{f\in\operatorname{Hom}_A(M,A)}\ker f.
$$

This is the kernel of evaluation into the double dual, since evaluation at $x$ sends each $f$ to $f(x)$. The grade of $N$ is the infimum of the nonnegative degrees $k$ with $\operatorname{Ext}_A^k(N,A)\ne 0$, with the empty infimum equal to $\infty$. Flatness of a left module $I$ is expressed by the equational criterion. For any finite lists $a_j\in A$ and $x_j\in I$ with $\sum_j a_jx_j=0$, there must be a finite list $y_\ell\in I$ and coefficients $b_{j\ell}\in A$ such that

$$
x_j=\sum_\ell b_{j\ell}y_\ell\quad\text{for every }j,
\qquad
\sum_j a_j b_{j\ell}=0\quad\text{for every }\ell.
$$

**Theorem.** Let $A$ be a left and right Noetherian ring, and let $n\ge 2$ be a natural number. Take the ring and module types in Lean’s base universe `Type`. The following are equivalent.

1. There exist left $A$-modules $K_0,\ldots,K_n$ and $I_0,\ldots,I_{n-1}$, with $K_0\cong {}_A A$, and for each $0\le i<n$ a short exact sequence $0\to K_i\to I_i\to K_{i+1}\to 0$ in which $I_i$ is injective and satisfies the equational criterion for flatness.
2. For every finitely generated left $A$-module $M$, $\operatorname{grade}_A(t(M))\ge n$.

## Proof

We use the identification $\operatorname{Ext}_A^0(T,X)\cong\operatorname{Hom}_A(T,X)$, the vanishing of positive-degree Ext into an injective module, and the long exact Ext sequences associated to short exact sequences of modules. In particular, for a short exact sequence $0\to X\to J\to Y\to 0$, the covariant long exact sequence has the segment

$$
\operatorname{Ext}_A^k(T,J)\longrightarrow
\operatorname{Ext}_A^k(T,Y)\longrightarrow
\operatorname{Ext}_A^{k+1}(T,X)\longrightarrow
\operatorname{Ext}_A^{k+1}(T,J).
$$

Exactness gives vanishing at either interior term if its two neighbors vanish. Also, by the definition of the infimum, grade at least $n$ is equivalent to vanishing in all degrees $0\le k<n$.

### From the injective chain to the grade bound

First, every map from a finitely generated left module $M$ into a flat left module $I$ vanishes on $t(M)$. Choose a surjection $p\colon A^r\to M$ from a finite free left module. Its kernel is finitely generated because $A$ is left Noetherian. For $f\colon M\to I$, the map $fp$ kills the generators of this kernel.

For a map $h\colon A^r\to I$ killing one vector $a=(a_j)$, write $x_j=h(e_j)$ for the images of the standard basis vectors. Apply the flatness criterion to $\sum_j a_jx_j=0$. The resulting coefficients give a map $u\colon A^r\to A^s$ with $u(e_j)=(b_{j\ell})_\ell$, and the $y_\ell$ give a map $v\colon A^s\to I$. The two identities in the criterion give $vu=h$ and $u(a)=0$. For a finite list of relations killed by $h$, apply this factorization successively. At each step the image of the next relation is killed by the current map from a free module to $I$, and composing the maps between free modules preserves the relations already killed. With an empty list one uses the identity as the first map. Thus $fp$ factors through a finite free module by a first map that kills all generators of $\ker p$. This first map descends to a map out of $M$. Its coordinates are maps $M\to A$, so they all vanish on $t(M)$, and hence so does $f$.

Now assume the short exact sequences in condition 1 and fix a finitely generated $M$. Set $T=t(M)$. For each $i<n$, any map $T\to K_i$ becomes a map $T\to I_i$ after composition with the inclusion of $K_i$. By injectivity of $I_i$ this composite extends along $T\subseteq M$. The preceding argument for flat $I_i$ makes the extension zero on $T$, so injectivity of the inclusion $K_i\to I_i$ forces the original map to vanish.

Induct on $k$ to show that $\operatorname{Ext}_A^k(T,K_i)=0$ whenever $i+k<n$. The map argument gives degree zero. If $i+k+1<n$, the induction hypothesis gives $\operatorname{Ext}_A^k(T,K_{i+1})=0$, and injectivity gives $\operatorname{Ext}_A^{k+1}(T,I_i)=0$. The covariant exact sequence gives $\operatorname{Ext}_A^{k+1}(T,K_i)=0$. At $i=0$ the isomorphism $K_0\cong {}_A A$ gives the required vanishings.

### Consequences of the grade bound

Assume condition 2. A module $T$ has zero dual if $\operatorname{Hom}_A(T,A)=0$. For such a module $t(T)=T$, so the grade hypothesis gives $\operatorname{Ext}_A^k(T,A)=0$ for every finitely generated $T$ of zero dual and every $k<n$. For any $m\ge 0$, write $V_m(X)$ for the assertion that $\operatorname{Ext}_A^k(T,X)=0$ for all such $T$ and all $k<m$. We have shown $V_n({}_A A)$.

If $T$ is finitely generated and has zero dual, every submodule $P\subseteq T$ is finitely generated by left Noetherianity and also has zero dual. Indeed, $T/P$ is finitely generated and has zero dual because any map $T/P\to A$ pulls back along the quotient surjection. Since $1<n$, $V_n({}_A A)$ gives $\operatorname{Ext}_A^1(T/P,A)=0$. The contravariant long exact sequence for $0\to P\to T\to T/P\to 0$ makes the restriction $\operatorname{Hom}_A(T,A)\to\operatorname{Hom}_A(P,A)$ surjective. Its domain is zero, proving the assertion.

### Essential embeddings and vanishing of maps into the hull

An inclusion $P\subseteq E$ is essential if for every nonzero $y\in E$ some scalar multiple $ay$ is nonzero and belongs to $P$. By the existence of enough injectives in the category of left modules, embed $X$ into an injective module $B$ and denote its image by $P$. By Zorn’s lemma there is a maximal submodule $E\subseteq B$ in which $P$ is essential. The set of candidates contains $P$, and the union of a nonempty chain is again a candidate since each of its elements lies in a member of the chain. Likewise there is a maximal submodule $D\subseteq B$ with $D\cap E=0$, since zero is a candidate and the union of a nonempty chain remains disjoint from $E$.

The quotient map induces an embedding $j\colon E\to B/D$. Its image is essential. If $y+D\ne 0$, then $D+Ay$ strictly contains $D$, so maximality supplies a nonzero element $w=d+ay$ in $(D+Ay)\cap E$. The element $j(w)=a(y+D)$ is nonzero by injectivity of $j$. By injectivity of $B$, the inclusion of $E$ into $B$ extends across $j$ to a map $g\colon B/D\to B$. Its image contains $E$. For any nonzero $g(z)$, essentiality gives $az=j(e)\ne 0$ for some $e\in E$, so $ag(z)=e\ne 0$. Essentiality of $P\subseteq E$ then gives $b e\in P$ nonzero for some $b\in A$. Thus $P$ is essential in the image of $g$, and maximality gives $\operatorname{im}g=E$. The map $B\to E$ given by $b\mapsto g(b+D)$ fixes $E$. Hence $E$ is injective, since any extension into $B$ of a map into $E$ can be composed with this retraction. This gives an essential embedding $i\colon X\to J$ with $J=E$ injective.

Suppose $V_m(X)$ holds for some $m>0$ and take this essential embedding. Every map $f\colon T\to J$ from a finitely generated $T$ of zero dual vanishes. If $f(t)\ne 0$, essentiality gives a nonzero $af(t)$ in $i(X)$. The submodule $P=f^{-1}(i(X))$ is finitely generated and has zero dual by the preceding submodule argument. The map $P\to X$ obtained from $f|_P$ by inverting $i$ on its image is nonzero at $at$. But $V_m(X)$ makes $\operatorname{Hom}_A(P,X)=0$, a contradiction.

### Flatness of the hull and construction of the chain

Under condition 2, any injective $J$ that receives only zero maps from finitely generated modules of zero dual satisfies the equational criterion. To prove this, fix a relation $\sum_j a_jx_j=0$ in $J$ with $r$ terms. Form the right submodule

$$
W=\{c\in A^r : \textstyle\sum_j a_jc_j=0\}
$$

of the finite free **right** module, and choose a finite right generating family $b^1,\ldots,b^s$ of $W$ by right Noetherianity. On the finite free **left** module $F=A^r$, define left-linear maps

$$
u\colon F\to A^s,\qquad u(z)_\ell=\sum_j z_j b_j^\ell,
\qquad
f\colon F\to J,\qquad f(z)=\sum_j z_j x_j.
$$

Both maps kill the vector $a=(a_j)$. Write $M=F/Aa$, which is finitely generated, and let $\bar f\colon M\to J$ be induced by $f$.

Every map $h\colon M\to A$ is represented on $F$ by its values $c_j=h(e_j+Aa)$, with $c\in W$ because $h(a+Aa)=0$. If $u(z)=0$, then the map $c\mapsto\sum_j z_jc_j$ vanishes on all $b^\ell$. It is right-linear, so it vanishes on $W$. Therefore $h(z+Aa)=0$ for every $h$, giving $z+Aa\in t(M)$. The module $t(M)$ is finitely generated by left Noetherianity and has zero dual by the grade hypothesis in degree zero. The restriction of $\bar f$ to $t(M)$ is therefore zero by the assumed property of $J$. We conclude that $\ker u\subseteq\ker f$.

It follows that $u(z)\mapsto f(z)$ is a well-defined left-linear map on $\operatorname{im}u$. Injectivity of $J$ extends it to a map $v\colon A^s\to J$. Set $y_\ell=v(e_\ell)$. Evaluating $vu=f$ at $e_j$ gives $x_j=\sum_\ell b_j^\ell y_\ell$, and membership $b^\ell\in W$ gives $\sum_j a_j b_j^\ell=0$. These are the required equations.

Finally, by induction on $m$, any $X$ with $V_m(X)$ starts a chain of $m$ short exact sequences of the required form. The case $m=0$ needs only $X$ itself. If $V_{m+1}(X)$ holds, take the essential embedding $X\to J$ above. The vanishing of maps into $J$ and the flatness argument give an injective flat middle term. Put $Y=J/i(X)$, giving a short exact sequence $0\to X\to J\to Y\to 0$. For a finitely generated $T$ of zero dual and $k<m$, the groups $\operatorname{Ext}_A^k(T,J)$ and $\operatorname{Ext}_A^{k+1}(T,X)$ vanish. The first uses the vanishing of maps into $J$ in degree zero and injectivity in positive degrees. The second uses $k+1<m+1$. The covariant exact sequence now gives $V_m(Y)$, so the induction hypothesis supplies the remaining sequences. Start with $V_n({}_A A)$ to obtain condition 1.

## Lean statements

- In the namespace `OMA.S_mo_361876`, `IsFlatLeftModule` states the equational criterion, `HasFlatInjDomDimGe` asserts the existence of the short exact sequences, `torsionSubmodule` is the intersection of kernels, and `grade` is the infimum of degrees with nonzero Ext. The declaration `OMA.S_mo_361876.main` states the equivalence. [Lean statement](statement.lean)
- In `OMA.GradeTorsion`, `grade_iff` expresses the grade bound as Ext vanishing. `flat_one` and `flat_many` factor maps while killing prescribed relations, and `flat_kills` derives vanishing on the torsion submodule. `ext_from_chain` proves vanishing in degree $k$ at stage $i$ for $i+k<n$, and `grade_of_target` obtains the grade bound from the chain. [Lean proof](proof.lean)
- In the same namespace, `as_vanishing` specializes the grade hypothesis to finitely generated modules of zero dual. `submodule_torsion` shows their submodules have zero dual and `injective_hull` constructs the essential injective extension. `hull_kills` proves vanishing of maps into that extension and `flat_of_kills` deduces the flatness criterion. `shift_up` and `shift_down` are the two covariant exactness steps. `chain_of_vanishing` constructs the chain and `target_of_chain` puts it in the form required by the statement. `OMA.solution` takes the type of `OMA.S_mo_361876.main` as its statement and proves each direction of the equivalence. [Lean proof](proof.lean)
