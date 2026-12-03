# A measurable image of a universally measurable set need not be universally measurable

There is a universally measurable subset $Y\subseteq\mathbb R$ and a measurable map $f:Y\to\mathbb R$, for the induced Borel structure on $Y$, whose range is not universally measurable. Here universal measurability means measurability in the completion of every finite Borel measure. The official LeftToSolve checker verified the construction in Lean 4. [Original MathOverflow problem](https://mathoverflow.net/questions/484931)

## A smallest nonmeasurable cardinality

There are subsets that are not universally measurable, for instance a non-Lebesgue-measurable subset of $[0,1]$ using the finite measure obtained by restricting Lebesgue measure to that interval. Let $\kappa$ be the least cardinality of a nonuniversally measurable set of reals. Fix a set $A$ of that size and a finite Borel measure $\mu$ in whose completion it is not measurable.

Take a Borel hull $B$ of $A^c$ with the same outer measure, and put $S=A\cap B$. Since $B^c$ is measurable and $A=B^c\cup S$, the set $S$ remains nonmeasurable. Every completed-measurable subset of $S$ has measure zero. Indeed, any such subset with positive measure contains a Borel subset $C$ of the same positive measure, and $B\setminus C$ would still cover $A^c$ while having smaller measure. Thus $S$ has positive outer measure and cardinality $\kappa$. Enumerate it as $(x_i)_{i<\kappa}$ by the initial ordinal; each inclusive proper initial segment has measure zero by minimality of $\kappa$ and the preceding property.

## The graph of a choice of null covers

Let $C$ be the standard Borel space of arrays of bits indexing sequences of open sets in a fixed countable basis of $\mathbb R$. Each code describes the intersection of those open sets. There is a Borel relation $R\subseteq\mathbb R\times C$ whose vertical sections are $\mu$-null and cover all $\mu$-null sets in the following sense: every null set is contained in at least one vertical section. To construct it, take the coded intersections and restrict to the codes for which the section has measure zero, a Borel condition by measurability of section measures. Outer regularity gives each null set a sequence of open covers of arbitrarily small measure.

For each $i<\kappa$, choose a code $c_i$ whose null section contains every $x_j$ with $j\le i$. Let $G=\{(x_i,c_i):i<\kappa\}$ and choose a Borel embedding $e:\mathbb R\times C\to\mathbb R$ with Borel image. Set $Y=e(G)$.

To see that $Y$ is universally measurable, let $\nu$ be any finite Borel measure on $\mathbb R$. Pull it back along $e$ and let $\sigma$ be its marginal on $C$. Every vertical section of $R$ is $\mu$-null, so Tonelli's theorem gives $(\mu\times\sigma)(R)=0$. Thus for $\mu$-almost every $x$ the horizontal section $R_x$ is $\sigma$-null. Since $S$ has positive outer measure, choose $x_i\in S$ with this property. Every $c_j$ for $j\ge i$ then belongs to $R_{x_i}$, making this tail of $Y$ contained in a $\nu$-null Borel set. The earlier part has cardinality less than $\kappa$ and so is universally measurable. Their union is measurable in the completion of $\nu$. Finally, the first projection after applying the Borel inverse of $e$ gives a measurable map on $Y$ with range $S$, the required counterexample.
