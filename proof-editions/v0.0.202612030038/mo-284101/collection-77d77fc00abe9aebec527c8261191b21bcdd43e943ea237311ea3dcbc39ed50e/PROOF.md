# A counterexample to the positive-distance characterization of non-Cauchy analytic filters

## Source and exact scope

Taras Banakh's MathOverflow problem proposes Conjecture M as a metric counterpart to characterizations of non-ultrafilters and divergent analytic filters. The available source excerpt ends with the words “contains two sets” and leaves their required relationship unspecified. This supporting result refutes the positive-distance formulation in the upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6` (statement credited to @matteson). [MathOverflow problem](https://mathoverflow.net/questions/284101)

For a proper filter $\mathcal F$ on $X$, a set $A\subseteq X$ is $\mathcal F$-positive if it meets every member of $\mathcal F$. The filter is analytic if the characteristic functions of its members form an analytic subset of $\{0,1\}^X$, with the product topology of the discrete two-point space. This topology is independent of the metric on $X$. A proper filter on a metric space is Cauchy if for every $\delta>0$ it has a member whose points have all pairwise distances less than $\delta$. Two positive sets have positive distance if all their cross-distances have a common strictly positive lower bound. Since positive sets are nonempty, this is equivalent to their infimum cross-distance being positive.

The witness is a proper analytic filter on a countable metric space that fails the Cauchy criterion. For any two sets that each meet every filter member and any positive tolerance, one can find a point from each set at distance less than that tolerance.

**Counterexample.** There exist a countable metric space $(X,d)$ and a proper analytic filter $\mathcal F$ on $X$ for which the following equivalence fails.
$$
\neg\operatorname{Cauchy}(\mathcal F)
\quad\Longleftrightarrow\quad
\exists A,B\subseteq X\;\bigl(A,B\in\mathcal F^+\ \land\
\exists\varepsilon>0\;\forall a\in A\;\forall b\in B\;\varepsilon\le d(a,b)\bigr),
$$
where $\mathcal F^+$ is the family of $\mathcal F$-positive sets.

## Proof

### Iterated quantifiers on samples

For a predicate $P$ on finite lists of natural numbers, write $\operatorname{Good}_k(P)$ if $P(n_1,\ldots,n_k)$ holds under $k$ successive “for all sufficiently large” quantifiers, starting with $n_1$. Each threshold may depend on the entries already chosen. Write $\operatorname{Rich}_k(P)$ for the corresponding assertion with $k$ successive “for arbitrarily large” quantifiers. At $k=0$ both assertions mean $P([])$. List lengths and counts include repeated entries.

The good assertion is preserved under implication and conjunction, by induction on $k$ and the fact that the intersection of two tails contains a tail. The same induction shows that the always true predicate is good. Negating the two kinds of quantifier gives
$$
\operatorname{Rich}_k(P)\quad\Longleftrightarrow\quad
\neg\operatorname{Good}_k(\neg P).
$$
Indeed, the assertion at length zero is double negation, and at each subsequent step “arbitrarily large” is the negation of “eventually not.” A good predicate is also rich, by induction using that a tail of $\mathbb N$ is unbounded. In particular, the always true predicate is rich and the always false predicate cannot be good.

We use the following consequence of richness. If $\operatorname{Rich}_{k+\ell}(P)$ and $M\in\mathbb N$, we can choose a list $s$ of length $k$ and $N\ge M$ such that all entries of $s$ lie in $[M,N)$ and $\operatorname{Rich}_\ell(t\mapsto P(s\mathbin{\smallfrown}t))$, where $\smallfrown$ denotes concatenation. At $k=0$ take $s=[]$ and $N=M$. For $k>0$, choose the first entry $x\ge M$ using the outer unbounded quantifier. Apply the induction to the remaining predicate with lower bound $x+1$, which leaves $\ell$ rich choices after the prefix and gives an upper bound $N\ge x+1$ for the whole prefix.

### The space and its filter

For a finite list $s$ and $t\in\mathbb N$, let $C_s(t)$ count the entries of $s$ at most $t$. For each $n\in\mathbb N$ and each finite list $s$, define
$$
p_{n,s}(t)=\min\{1,C_s(t)/2^n\}.
$$
Let $X$ be the set of all these functions with the supremum metric. The functions take values in $[0,1]$ and are continuous on the discrete domain $\mathbb N$, so this is a subspace of the metric space of bounded continuous real functions. It is countable because the pairs $(n,s)$ form a countable set. If $s$ has length $2^n$, then $C_s(t)\le 2^n$, and the displayed value is just $C_s(t)/2^n$.

Put $U\subseteq X$ in $\mathcal F$ if for all sufficiently large $n$,
$$
\operatorname{Good}_{2^n}(s\mapsto p_{n,s}\in U)
$$
holds. The properties of the good quantifiers show that $X$ belongs to $\mathcal F$ and that $\mathcal F$ is closed under supersets and binary intersections. The empty set cannot belong to it, since this would require an always false predicate to be good at some length. Thus $\mathcal F$ is proper.

To see that $\mathcal F$ is analytic, work in the countable product $\{0,1\}^X$, which is Polish. For each fixed $n,s$, the condition $f(p_{n,s})=1$ defines a closed set because coordinate evaluation is continuous and $\{1\}$ is closed in the discrete two-point space. If $E_m$ are Borel sets, the condition that $f\in E_m$ for all sufficiently large $m$ defines the Borel set $\bigcup_{N\in\mathbb N}\bigcap_{m\ge N}E_m$. Applying this operation inductively to the $2^n$ good quantifiers for each $n$, then once to the outer quantifier over $n$, shows that the characteristic functions of the members of $\mathcal F$ form a Borel set. The proof uses the result that every Borel subset of a Polish space is analytic.

### Failure of the Cauchy criterion

For any $U\in\mathcal F$, choose $n$ for which its defining good assertion holds, and hence the corresponding rich assertion holds. Apply the prefix construction with $k=2^n$, $\ell=0$ and $M=0$. It gives a list $a$ of length $2^n$, with all entries below some $N$, such that $p_{n,a}\in U$. Apply it again to the same rich assertion with $M=N+1$ to obtain $b$ of the same length with every entry above $N$ and $p_{n,b}\in U$. At coordinate $N$, the first profile equals $1$ and the second equals $0$. The supremum distance is therefore at least $1$, so no $U\in\mathcal F$ has all pairwise distances less than $1$. The metric Cauchy criterion fails at $\delta=1$.

### Arbitrarily close points in positive sets

If $A$ is $\mathcal F$-positive, then $\operatorname{Rich}_{2^n}(s\mapsto p_{n,s}\in A)$ holds for arbitrarily large $n$. Otherwise, for all sufficiently large $n$ the duality gives $\operatorname{Good}_{2^n}(s\mapsto p_{n,s}\in X\setminus A)$. This puts $X\setminus A$ in $\mathcal F$, contradicting positivity.

To compare profiles from two rich predicates, suppose $\operatorname{Rich}_k(P)$ and $\operatorname{Rich}_{kr}(Q)$ for natural numbers $k,r$. For any starting lower bound $M$, one can choose lists $a,b$ of lengths $k,kr$ satisfying $P(a)$ and $Q(b)$, with entries at least $M$, such that for every $t$,
$$
C_b(t)\le r C_a(t)\le C_b(t)+r.
$$
For $k=0$, both lists are empty and both counts vanish. For $k>0$, choose the first entry $x\ge M$ for $a$, leaving a rich predicate on its remaining $k-1$ entries. From the rich predicate for $b$, choose a block of $r$ entries in $[x+1,N)$ by the prefix construction, leaving a rich predicate on the remaining $(k-1)r$ entries. The bound $N$ is at least $x+1$. Apply induction to the remaining predicates with lower bound $N$ and concatenate the chosen prefixes with the resulting lists. For $t\ge N$, the first entry and its full block contribute equally to $r C_a(t)$ and $C_b(t)$, namely $r$ each, so the inequalities follow from induction on the tails. For $t<N$, neither tail contributes. If $t<x$, both counts vanish. If $x\le t<N$, the contribution to $r C_a(t)$ is $r$ and the contribution to $C_b(t)$ lies between $0$ and $r$.

Now let $A,B$ be $\mathcal F$-positive and let $\varepsilon>0$. Choose $n$ with $2^n>1/\varepsilon$ by unboundedness of the powers of a real number greater than $1$. Choose $i\ge n$ for which the predicate for $A$ is rich and $j\ge i$ for which the predicate for $B$ is rich. With $k=2^i$ and $r=2^{j-i}$, we have $kr=2^j$. Apply the list construction with $M=0$ to obtain $p_{i,a}\in A$ and $p_{j,b}\in B$. Their lists have lengths $k$ and $kr$, respectively. Dividing the count inequalities by $kr>0$ gives, at every coordinate,
$$
0\le p_{i,a}(t)-p_{j,b}(t)\le \frac{1}{k}.
$$
The supremum distance is at most $1/k$, and $1/k<\varepsilon$ because $2^i\ge 2^n>1/\varepsilon$. Thus every proposed strictly positive lower bound for the cross-distances fails. Together with the failure of the Cauchy criterion, this contradicts the forward implication of the universal assertion.

## Lean statements

- `OMA.S_mo_284101.main` is the proposed equivalence for all countable metric spaces and proper analytic filters. Its definitions `representedSet`, `IsAnalyticFilter` and `IsPositive` specify the characteristic-function representation, analyticity and positivity. [Lean statement](statement.lean)
- In the namespace `OMA.Mo284101`, `Good` and `Rich` define the iterated quantifiers, `rich_dual` gives their duality, and `rich_split` gives the bounded prefix construction. `close_samples` proves the count inequalities and `close_points` turns them into a distance bound.
- In the same namespace, `Sample` and `sampleFilter` define the witness space and filter. `sample_neBot` proves properness, `sample_analytic` proves analyticity, and `sample_not_cauchy` proves failure of the Cauchy criterion. `positive_rich` gives unbounded indices for a positive set, and `sample_no_separation` gives a pair of points at distance below any prescribed positive tolerance.
- `OMA.disproof` negates the type of `OMA.S_mo_284101.main` using this witness. [Lean proof](proof.lean)
