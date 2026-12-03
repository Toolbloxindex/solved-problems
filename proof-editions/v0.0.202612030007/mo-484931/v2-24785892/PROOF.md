# A counterexample to preservation of universal measurability under measurable images

## Source and exact scope

The 2024 MathOverflow problem asks whether a measurable function on a universally measurable subset of the real line must have universally measurable range. A subset of $\mathbb R$ is universally measurable if it belongs to the completion of every finite Borel measure. The domain of the function carries the trace of the Borel $\sigma$-algebra of $\mathbb R$. These are the conventions of the checked statement. [MathOverflow 484931](https://mathoverflow.net/questions/484931)

**Counterexample.** There are $Y\subseteq\mathbb R$ and a Borel measurable map $f:Y\to\mathbb R$ such that $Y$ is universally measurable and $f(Y)$ fails to be measurable in the completion of some finite Borel measure on $\mathbb R$.

## Proof

Write $\mu(A)$ for the outer measure of an arbitrary set $A$ when $\mu$ is a Borel measure. We will use the two orders of integration in Tonelli's theorem. For a Borel relation $R\subseteq E\times F$ and finite measures $\mu,\sigma$, if every section $R^c=\{x:(x,c)\in R\}$ has $\mu$-measure zero, then $(\mu\times\sigma)(R)=0$. Conversely, product measure zero implies that $R_x=\{c:(x,c)\in R\}$ is $\sigma$-null for $\mu$-almost every $x$. In particular, some $x$ in any set of positive $\mu$-outer measure has a null section. We also use the standard Borel embedding theorem in the form that each of $\mathbb R^2$ and $\mathbb R\times\{0,1\}^{\mathbb N\times\mathbb N}$ admits a Borel injection into $\mathbb R$ with Borel image and Borel inverse on that image.

### A set of least nonuniversally measurable cardinality

First, there is a set of reals that fails universal measurability. To see this in the form used in Lean, take $\mu_0$ to be Lebesgue measure restricted to $[0,1]$ and well-order $\mathbb R$ by $\prec$. The total mass of $\mu_0$ is the length of $[0,1]$, namely $1$, as checked in Lean. If some strict initial segment has positive outer measure, let $S_0$ be the initial segment of the first point with that property. If there is no such point, set $S_0=\mathbb R$. In either case $\mu_0(S_0)>0$, and the strict initial segment at each $y\in S_0$ is null.

Suppose all subsets of $\mathbb R$ were universally measurable. The relation
$$
T=\{(x,y)\in S_0\times S_0:x\prec y\}
$$
would be measurable in the completion of $\mu_0\times\mu_0$. Indeed, push this product measure forward along the Borel embedding of $\mathbb R^2$ and pull back the completed-measurable image of $T$. Choose a Borel subset $T_0\subseteq T$ agreeing with $T$ up to a null set. Every section of $T_0$ at fixed $y$ is null, by the initial-segment property for $y\in S_0$ and emptiness for other $y$. Tonelli gives $(\mu_0\times\mu_0)(T_0)=0$. Thus $T$ itself lies in a product-null Borel set $T_1$. Choose $a\in S_0$ with a null section $(T_1)_a$ by the section property above. Every $y\in S_0$ lies in that section, in the strict initial segment at $a$, or in $\{a\}$. All three sets are null, contradicting $\mu_0(S_0)>0$.

Let $\kappa$ be the least cardinality of a nonuniversally measurable subset of $\mathbb R$. Choose such a set $A$ of cardinality $\kappa$ and a finite Borel measure $\mu$ witnessing failure of measurability in its completion. Take a Borel hull $B\supseteq A^c$ with $\mu(B)=\mu(A^c)$ and put $S=A\cap B$. Since $A=B^c\cup S$, the set $S$ still fails measurability in the completion of $\mu$. If $W\subseteq S$ is measurable in the completion, it contains a Borel subset $K$ with $\mu(K)=\mu(W)$. Now $B\setminus K$ contains $A^c$ and lies in $B$, so $\mu(B\setminus K)=\mu(B)$. Finiteness and disjoint additivity give $\mu(K)=0$. Consequently every completed-measurable subset of $S$ is null. The set $S$ has positive outer measure and, by minimality and $S\subseteq A$, cardinality $\kappa$.

### Borel codes for null covers

Let $C=\{0,1\}^{\mathbb N\times\mathbb N}$ with its product Borel structure. Fix a countable open basis $(U_k)_{k\ge0}$ for $\mathbb R$. For $c\in C$, let its $n$th row select the open set $\bigcup_{k:c_{nk}=1}U_k$. Form the relation
$$
R_0=\bigcap_{n\ge0}\bigcup_{k\ge0} U_k\times\{c:c_{nk}=1\}.
$$
It is Borel by the countable operations displayed. The map $c\mapsto\mu(R_0^c)$ is measurable by measurability of section measures for Borel sets. Keep only the codes with section measure zero, obtaining the Borel relation $R=R_0\cap(\mathbb R\times\{c:\mu(R_0^c)=0\})$. Every section at fixed code is null. Every $\mu$-null set lies in one such section, since it is contained for each $n$ in an open set of measure less than $1/(n+1)$ by outer regularity. Coding those open sets gives a section containing the set, of measure at most $1/(n+1)$ for every $n$.

### A universally measurable domain with range $S$

Enumerate $S$ without repetition as $(x_i)_{i<\kappa}$ using the initial ordinal of cardinality $\kappa$. Each strict initial segment has cardinality less than $\kappa$, hence is universally measurable and therefore $\mu$-null by the property of $S$. The singleton $\{x_i\}$ is also a completed-measurable subset of $S$ and is null. Choose $c_i\in C$ so that $(x_j,c_i)\in R$ whenever $j\le i$. Let $e:\mathbb R\times C\to\mathbb R$ be the Borel embedding above, and put $Y=\{e(x_i,c_i):i<\kappa\}$.

Fix an arbitrary finite Borel measure $\nu$ on $\mathbb R$. Pull it back along $e$, assigning a Borel set $D\subseteq\mathbb R\times C$ the measure $\nu(e(D))$, and let $\sigma$ be the marginal of this measure on $C$. All the sections $R^c$ are $\mu$-null. The section property therefore gives an $x_i\in S$ for which $R_{x_i}$ is $\sigma$-null. For each $j\ge i$, the code $c_j$ belongs to $R_{x_i}$. It follows that the tail of $Y$ lies in the Borel set $e(\mathbb R\times R_{x_i})$, whose $\nu$-measure is $\sigma(R_{x_i})=0$. The part indexed by $j<i$ has cardinality less than $\kappa$, and thus is universally measurable. The union is measurable in the completion of $\nu$, proving universal measurability of $Y$.

Define $f:Y\to\mathbb R$ by taking the first coordinate of the Borel inverse of $e$. This restriction is measurable for the trace Borel structure of $Y$. It sends $e(x_i,c_i)$ to $x_i$, so its range is exactly $S$, which fails measurability in the completion of $\mu$.

## Lean statements

`OMA.S_mo_484931.UniversallyMeasurable` defines universal measurability for subsets of the real line. `OMA.S_mo_484931.main` states the proposed closure under measurable images. `mo484931_exists_nonuniversal` gives the first existence argument, `mo484931_remove_interior` gives the set with all completed-measurable subsets null, and `mo484931_null_codes` and `mo484931_null_section` supply the coding and section results. `OMA.disproof` constructs $Y$ and $f$ and refutes the proposed closure. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030007/results/mo-484931/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030007/results/mo-484931/proof.lean)
