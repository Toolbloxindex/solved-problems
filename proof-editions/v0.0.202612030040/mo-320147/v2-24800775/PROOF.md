# A counterexample to Baireness of extensions with Baire kernel and countably cellular Baire quotient

## Source and exact scope

Taras Banakh's problem asks whether a topological group $G$ is Baire whenever a closed normal subgroup $H$ and the quotient $G/H$ are both Baire and at least one of them is countably cellular. [MathOverflow problem](https://mathoverflow.net/questions/320147)

The Lean statement comes from the upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6` (statement credited to @jeremyfo). The formal implication ranges over arbitrary topological groups and uses the subspace topology on the subgroup and the quotient topology on the quotient group. A space is Baire if every countable intersection of dense open sets is dense. It is countably cellular if every pairwise disjoint family of nonempty open sets is countable.

The example gives a full negative answer to the group problem. Its closed normal subgroup and its quotient are both Baire. The quotient is homeomorphic to the usual real line and supplies the countable cellularity hypothesis. The ambient group is Hausdorff and fails to be Baire.

**Counterexample.** There exist a topological group $G$ and a closed normal subgroup $H$ such that $H$ and $G/H$ are Baire, at least one of $H$ and $G/H$ is countably cellular, and $G$ is not Baire.

## Proof

### The group and its quotient

Let $F$ be an ultrafilter on $\mathbb N=\{0,1,2,\ldots\}$ extending the cofinite filter. Such an ultrafilter exists by the ultrafilter extension theorem, since the cofinite filter on $\mathbb N$ is proper. Call a subset of $\mathbb N$ large if it belongs to $F$. Every tail $\{j:j\ge n\}$ is large. Every large set is nonempty. Finite intersections and supersets of large sets are large. If a union of two sets is large, at least one of the two is large, since otherwise both complements would be large.

Write $\mathbb R_d$ for the additive group of reals with the discrete topology and $\mathbb R$ for the same group with its usual topology. Use the product topology on $X=\mathbb R_d^{\mathbb N}$. Define

$$
G=\{(a,r)\in X\times\mathbb R:\{j:a(j)=r\}\in F\},
\qquad
H=\{(a,r)\in G:r=0\}.
$$

Here and below, equality between a discrete coordinate and a usual real means equality of the underlying real numbers. The zero pair belongs to $G$. For two pairs in $G$, on the intersection of their large equality sets the sum of their coordinates equals the sum of the recorded values. Taking negatives preserves the equality set. Thus $G$ is a subgroup of the product group and is a Hausdorff topological group in the subspace topology. The second projection $p:G\to\mathbb R$ is a continuous homomorphism, and $H=\ker p$ is normal and closed because $\{0\}$ is closed in $\mathbb R$.

For $a\in X$ and $n\in\mathbb N$, the cylinder $C(a,n)$ consists of all $b\in X$ with $b(j)=a(j)$ for $j<n$. It is open because it imposes finitely many conditions on discrete coordinates. Every open neighborhood of $a$ contains one of these cylinders, since basic product neighborhoods constrain finitely many coordinates, all below some $n$. Consequently an ambient open neighborhood of $(a,r)$ contains a rectangle $C(a,n)\times V$, with $V$ open in $\mathbb R$ and $r\in V$.

For any $q\in\mathbb R$, the sequence $b$ that matches $a$ below $n$ and equals $q$ from $n$ onward satisfies $(b,q)\in G$, by the large tail property. Taking $n=0$ proves that $p$ is onto. To see that $p$ is open, take $(a,r)$ in a relatively open subset $U$ of $G$. Write $U=G\cap O$ for $O$ open in the product and choose a rectangle $C(a,n)\times V$ about $(a,r)$ inside $O$. For every $q\in V$ the sequence just constructed gives a pair in $U$ with projection $q$. Thus every point of $p(U)$ has an open neighborhood contained in $p(U)$.

The first isomorphism theorem gives a bijection $\bar p:G/H\to\mathbb R$ induced by $p$. It is continuous by the defining property of the quotient topology. For any open subset of $G/H$, its inverse image in $G$ is open and its image under $\bar p$ equals the image of that inverse image under $p$. Hence $\bar p$ is open and is a homeomorphism. The real line is Baire by the Baire category theorem for complete metric spaces. It also has a countable base of rational intervals. In any second-countable space, choosing a nonempty basis element inside each member of a pairwise disjoint family of nonempty open sets gives an injection into the countable base, since distinct members cannot contain the same nonempty set. Therefore $G/H$ is Baire and countably cellular.

### The kernel is Baire

The maps $(a,0)\mapsto a$ and $a\mapsto(a,0)$ are continuous inverse maps between $H$ and the subspace

$$
K=\{a\in X:\{j:a(j)=0\}\in F\}.
$$

The space $K$ is dense in $X$ because every cylinder contains a sequence with the prescribed prefix and a zero tail. Let $(D_m)_{m\in\mathbb N}$ be any sequence of dense open subsets of $K$. Write $D_m=K\cap E_m$ with $E_m$ open in $X$. Each $E_m$ is dense in $X$. Indeed, a nonempty open subset of $X$ meets $K$ in a nonempty relatively open set, which meets $D_m$ by density.

Take a nonempty relatively open set $U=K\cap O$ with $O$ open in $X$. Choose $a\in U$ and $n$ with $C(a,n)\subseteq O$. Start two prefixes with the same entries as $a$ below $n$. At stage $m$, suppose the current prefixes have common length $t$. Choose $s\in E_m$ extending the left prefix, using the density of $E_m$ and the fact that the left cylinder is nonempty and open. Since $E_m$ is open, choose $k>t$ large enough that $C(s,k)\subseteq E_m$. Extend the right prefix provisionally to length $k$ by setting the coordinates $t\le j<k$ to zero. Its cylinder is again nonempty and open, so choose $b\in E_m$ extending that provisional prefix. Choose $\ell\ge k$ with $C(b,\ell)\subseteq E_m$.

The new right prefix is the prefix of $b$ of length $\ell$. The new left prefix follows $s$ below $k$ and is zero for $k\le j<\ell$. Both extend their respective old prefixes. The new left cylinder lies inside $C(s,k)$ and the new right cylinder is $C(b,\ell)$, so both lie inside $E_m$. At every new coordinate $t\le j<\ell$, the right entry is zero if $j<k$, and the left entry is zero if $j\ge k$.

The lengths increase strictly, so these compatible prefixes define two sequences $x,y\in X$. More explicitly, numbering the initial prefixes as stage $0$ and each successive pair as the next stage, stage $j+1$ has length at least $j+1$ and already determines coordinate $j$. Every subsequent extension preserves that coordinate. The two sequences extend the initial prefix, so both belong to $O$, and each lies in every $E_m$ by the cylinder condition after stage $m$. Every coordinate $j\ge n$ eventually enters one of the new blocks, so at least one of $x(j)$ and $y(j)$ is zero. Thus

$$
\{j:x(j)=0\}\cup\{j:y(j)=0\}\in F.
$$

The ultrafilter property puts at least one of the two zero sets in $F$. The corresponding sequence lies in $K$, and therefore in $U\cap\bigcap_m D_m$. This works for every nonempty relatively open $U$, so $K$ is Baire. The homeomorphism gives the same property for $H$.

### The whole group is not Baire

For each $i\in\mathbb N$, let $W_i=\{(a,r)\in G:a(i)\ne r\}$. This is open in $G$. The coordinate map to $\mathbb R_d$ is continuous, and the identity map from $\mathbb R_d$ to the usual real line is continuous because its domain is discrete. Thus the usual-real coordinate map and $p$ are continuous, and their equality set is closed because the real line is Hausdorff.

To prove density, take any nonempty relatively open subset $U=G\cap O$ and a point $(a,r)\in U$. Choose $C(a,k)\times V$ about $(a,r)$ inside $O$. The nonempty open set $V$ contains some $q\ne a(i)$, since the complement of any singleton is dense in the usual real line. Put $m=\max(k,i+1)$ and take the sequence $b$ that agrees with $a$ below $m$ and equals $q$ thereafter. Then $(b,q)\in G$ by the large tail property, and it lies in $U$ because $m\ge k$ and $q\in V$. It lies in $W_i$ because $m>i$ gives $b(i)=a(i)\ne q$. Hence each $W_i$ is dense.

Every $(a,r)\in G$ has a large, hence nonempty, set of coordinates with $a(i)=r$. It follows that $\bigcap_i W_i$ is empty. As $G$ contains the zero pair, this intersection is not dense. Thus $G$ is not Baire, completing the counterexample.

## Lean statements

- `OMA.S_mo_320147.CountablyCellular` defines countable cellularity for families of pairwise disjoint nonempty open sets. `OMA.S_mo_320147.main` states the universal positive implication posed by the problem. `OMA.disproof` proves its negation.
- In `OMA.Mo320147`, `cylinder` and `pad` give the prefix cylinder and the sequence padded with the identity. `cylinder_open`, `cylinder_subset_open`, `pad_mem_cylinder`, `tail_mem`, and `pad_mem_restricted` provide their openness, neighborhood, and membership properties. `restricted` is the space of sequences equal to the identity on a large set, and `restricted_dense` proves its density in the sequence space.
- `PairPrefix.Extends` records preservation of both prefixes. `PairPrefix.extends_refl` and `PairPrefix.extends_trans` give reflexivity and transitivity, and `PairPrefix.extend_dense` gives the simultaneous extension into an open dense set with at least one identity entry at each new coordinate. `baire_restricted` uses these extensions to prove Baireness of `restricted` for a discrete coordinate space with a distinguished identity element.
- `Q`, `Disc`, and `discOf` represent the usual and discrete real groups in multiplicative notation and identify their underlying groups. `graph` defines the subgroup $G$, `Bad` is its underlying type, `project` is the second projection, `lift` constructs a sequence with a prescribed prefix and constant tail, and `rectangle` gives the product neighborhoods used in the proof. `project_continuous`, `project_surjective`, and `project_open` establish the projection properties.
- `Kernel` is the subgroup $H$. `kernel_closed` proves it is closed, `kernel_homeo` identifies it with `restricted`, and `quotient_homeo` gives the homeomorphism of the quotient with the usual real line. `countablyCellular_of_secondCountable` gives the countable cellularity implication, and `not_baire_graph` proves that $G$ fails to be Baire.

[Lean statement](statement.lean) · [Lean proof](proof.lean)
