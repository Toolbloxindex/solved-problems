# A counterexample to the closure of locally Borel sets under products

## Source and exact scope

Andromeda's May 2023 MathOverflow problem asks whether the product of two locally Borel sets is locally Borel for the product Radon measure. The problem singles out the case of the same Haar measure on both factors as being of particular interest. [MathOverflow problem 446786](https://mathoverflow.net/questions/446786)

Statement from LeftToSolve's open-math-agents repository (commit 7f5e0bbdd1037c502ba75c1568f45719830447b6).

A set $E$ is locally Borel for a Borel measure $\mu$ if $E\cap A$ is Borel for every Borel set $A$ with $\mu(A)<\infty$. The source's Radon convention requires finiteness on compact sets, inner regularity on open sets, and outer regularity on Borel sets. The Lean statement uses regular Borel measures in this sense, takes the Borel sets of the product topology, and specifies the product measure by its values on compact rectangles.

A set in each factor can have Borel intersections with all finite-measure Borel test sets in its own space while the product of the two sets fails that test in the product space. The example uses Haar measure on the first factor and the zero measure on the second, so the whole product space is a finite-measure test set. This answers the general Radon-measure question in the negative and leaves the case of the same Haar measure on both factors undecided.

**Counterexample.** There exist locally compact Hausdorff spaces $X$ and $Y$, regular Borel measures $\mu$ on $X$, $\nu$ on $Y$, and $\rho$ on $X\times Y$ with its product topology, and sets $E\subseteq X$ and $F\subseteq Y$ such that
$$
\rho(K\times L)=\mu(K)\nu(L)
\qquad\text{for every compact }K\subseteq X\text{ and }L\subseteq Y.
$$
The sets $E$ and $F$ are locally Borel for $\mu$ and $\nu$, respectively, and there is a Borel set $A\subseteq X\times Y$ with $\rho(A)<\infty$ for which $(E\times F)\cap A$ fails to be Borel.

## Proof

### Coding the sections of a Borel set

Let $D$ be the discrete two-element group, written multiplicatively, with identity $1$ and other element $d$. Put $C=D^{\mathbb N}$ with the product topology. Finite-coordinate cylinders give a countable base for $C$. By compactness of products of compact spaces, $C$ is compact. It is also Hausdorff and is a topological group under coordinatewise multiplication.

For any topological space $I$ and any Borel set $S\subseteq I\times C$, we claim that there are a Borel relation $U\subseteq C\times C$ and a function $f\colon I\to C$ such that
$$
(i,x)\in S\quad\Longleftrightarrow\quad(f(i),x)\in U
\qquad(i\in I,\ x\in C).
$$
The function $f$ serves only to index the sections.

First suppose $S$ is open. Enumerate a countable base of $C$ as $(W_n)_{n\in\mathbb N}$, allowing repetitions. The section $S_i=\{x:(i,x)\in S\}$ is open by continuity of $x\mapsto(i,x)$. Define $f(i)(n)=d$ if $W_n\subseteq S_i$, and $f(i)(n)=1$ otherwise. Take
$$
U=\bigcup_{n\in\mathbb N}\{a\in C:a(n)\ne 1\}\times W_n.
$$
This set is open by continuity of coordinate evaluation and discreteness of $D$. Membership of $(f(i),x)$ means that $x$ belongs to some basis element contained in $S_i$. This is equivalent to $x\in S_i$ by the basis property.

The empty set is represented by the empty relation and the constant code with every coordinate equal to $1$. Complementing $S$ complements $U$ and keeps $f$. For a countable family of represented sets $S_n$, write their relations and functions as $U_n$ and $f_n$. Use the natural-number pairing bijection $(n,k)\mapsto\langle n,k\rangle$ to set
$$
f(i)(\langle n,k\rangle)=f_n(i)(k),
\qquad r_n(a)(k)=a(\langle n,k\rangle).
$$
Each $r_n$ is continuous because each of its coordinates is a coordinate projection. Thus
$$
U=\bigcup_{n\in\mathbb N}\{(a,x):(r_n(a),x)\in U_n\}
$$
is Borel by continuity of $(a,x)\mapsto(r_n(a),x)$ and closure under countable unions. Since $r_n(f(i))=f_n(i)$, this relation represents $\bigcup_n S_n$. These are the generating and closure steps for the Borel sigma-algebra, proving the claim.

### A non-Borel set with Borel sections

Let $\mathcal R$ be the set of all Borel subsets of $C\times C$, and let $I$ be the free group on $\mathcal R$, with the discrete topology. The canonical map $e\colon\mathcal R\to I$ is injective by the free-group generator theorem. Define
$$
E=\{(i,x)\in I\times C:\text{ there exists }U\in\mathcal R
\text{ with }e(U)=i\text{ and }(x,x)\notin U\}.
$$
If $i=e(U)$, injectivity gives $E_i=\{x:(x,x)\notin U\}$. This is Borel as the preimage of $U^c$ under the continuous diagonal map. For $i$ outside the image of $e$, the section is empty, hence Borel.

If $E$ were Borel, the coding claim would represent it by some $U\in\mathcal R$ and $f\colon I\to C$. Set $x=f(e(U))$. The representation gives $(e(U),x)\in E$ exactly when $(x,x)\in U$, while the definition of $E$ gives $(e(U),x)\in E$ exactly when $(x,x)\notin U$. This contradiction proves that $E$ is not Borel.

### Local Borelness for Haar measure

Take $X=I\times C$. This is a Hausdorff topological group, and each open fiber $\{i\}\times C$ is compact, so $X$ is locally compact. The Haar measure results used in Lean give a regular Borel measure $\mu$ on this group that is positive on every nonempty open set.

Let $A\subseteq X$ be Borel with $\mu(A)<\infty$. Outer regularity gives an open $O\supseteq A$ with $\mu(O)<\infty$. For each $i\in I$, let $P_i=O\cap(\{i\}\times C)$. These sets are open and pairwise disjoint, and their union has finite measure because it lies in $O$. Only countably many $P_i$ have positive measure. Indeed, for each positive integer $m$, finite additivity and the bound $\mu(O)$ give a uniform bound on the size of any finite subfamily with every member of measure at least $1/m$. Thus there are finitely many such members for each $m$, and their countable union includes every positive-measure member. Each nonempty $P_i$ is open and therefore has positive measure by the Haar property. Hence the set $J$ of first coordinates of points of $O$ is countable.

Writing $\pi_2\colon X\to C$ for the second projection, we have
$$
E\cap A
=\bigcup_{i\in J}\bigl(\pi_2^{-1}(E_i)\cap A\cap(\{i\}\times C)\bigr).
$$
Every point of $A$ has first coordinate in $J$, and on a fiber with first coordinate $i$, membership in $E$ is exactly membership of the second coordinate in $E_i$. Each piece is Borel because $E_i$ is Borel, $\pi_2$ is continuous, $A$ is Borel, and the fiber is open. The countable union is Borel. Since $A$ was arbitrary, $E$ is locally Borel for $\mu$.

### The product fails the full-space test

Take $Y=\{*\}$, $F=Y$, and set $\nu=0$ and $\rho=0$ on $Y$ and $X\times Y$, respectively. The one-point space is locally compact Hausdorff. Both zero measures are finite on compact sets. Inner regularity on open sets follows by taking the empty compact subset, and outer regularity on Borel sets follows by taking the whole space as an open superset. For every compact $K\subseteq X$ and $L\subseteq Y$, the compact-rectangle identity holds because $\rho(K\times L)=0=\mu(K)\nu(L)$. Every compact subset of $X\times Y$ lies in the rectangle given by its compact projections, so any regular measure satisfying the identity vanishes on compact sets. Inner regularity on the whole space and monotonicity on its Borel subsets then force that measure to be zero. The set $F$ is locally Borel since its intersection with any Borel subset of $Y$ is that subset.

The whole product $X\times Y$ is a Borel test set of finite $\rho$-measure. If $E\times F$ were locally Borel for $\rho$, this test would make $E\times F$ Borel. Its preimage under the continuous map $x\mapsto(x,*)$ is $E$, which was shown to be non-Borel. Thus $E\times F$ fails local Borelness.

## Lean statements

- `OMA.S_mo_446786.LocallyBorel` defines local Borelness by testing intersections with every finite-measure Borel set. `OMA.S_mo_446786.main` is the universal assertion with regular measures and the compact-rectangle hypothesis. [Lean statement](statement.lean)
- `sections_parametrized` represents the sections of any Borel set by one Borel relation on $C\times C$. `diagonalSet` defines $E$ from an indexing map, `diagonal_section` identifies its sections at indexed relations, and `diagonal_sections_borel` and `diagonal_not_borel` establish the two Borel properties used in the example. [Lean proof](proof.lean)
- `locallyBorel_of_sections` proves local Borelness for Borel sections over a discrete index space when the measure is outer regular and positive on nonempty open sets. `embed_injective` verifies that the free-group indexing map is injective. `OMA.disproof` uses these results with Haar measure and the zero measures to prove the negation of the proposition stated by `OMA.S_mo_446786.main`. [Lean proof](proof.lean)
