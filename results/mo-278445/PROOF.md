# Nonconstant polynomials over characteristic-zero fields with a chosen complex embedding admit arbitrarily close distinct rational translates preserving the Galois root action, and distinct integer polynomials differ by at least one in some coefficient

## Source and exact scope

The 2017 MathOverflow problem, credited in the catalogue to Jacob Bond, asks whether degree-$n$ polynomials over $\mathbb Z$, $\mathbb Q$, or a number field with a prescribed Galois group other than $S_n$ and $A_n$ form a discrete set. It also asks about taking all groups outside the excluded list or excluding only $S_n$. The edit observes discreteness over $\mathbb Z$ and asks how close polynomials with the same or different exceptional groups can get. [MathOverflow problem](https://mathoverflow.net/questions/278445)

The 2017 comments already establish nondiscreteness of nonempty prescribed Galois group classes over $\mathbb Q$ in the usual real coefficient topology by scaling the variable by rational numbers tending to one. The discussion also notes that affine substitutions preserve the Galois group and that discreteness depends on the choice of topology. [Scaling argument](https://mathoverflow.net/questions/278445#comment686129_278445) · [Convergence clarification](https://mathoverflow.net/questions/278445#comment686146_278445) · [Topology comment](https://mathoverflow.net/questions/278445#comment686185_278445) · [Affine-invariance comment](https://mathoverflow.net/questions/278445#comment686186_278445)

The upstream Lean statement comes from repository commit `a2011633d724f6eefbb1d3e41ae2822ffe26b423` (statement credited to @romechenko).

For a nonconstant polynomial over a characteristic-zero field with a chosen complex embedding, one can choose a nonzero rational shift that produces a different polynomial within any prescribed positive tolerance in every embedded coefficient. The shift keeps the degree and leading coefficient fixed. An isomorphism over the coefficient field identifies the splitting fields and, followed by subtraction of the shift, matches their root sets. Any two distinct integer polynomials have corresponding coefficients that differ by at least one at some index.

This answers the positive-degree discreteness questions over $\mathbb Q$ and number fields in the coefficient topology from one chosen embedding into $\mathbb C$. At a fixed positive degree, every nonempty prescribed group class and every nonempty union of such classes has no isolated points, for either exclusion list. The integer bound gives discreteness and supplies a uniform lower bound of one for the source edit's question about coefficient gaps within and across exceptional Galois group classes.

Write $f_i$ for the coefficient of $X^i$ in $f$, and write $F_f$ for a splitting field of $f$ over its coefficient field. Root sets consist of distinct roots. At degree $n$, the topology from a chosen embedding $\iota\colon K\to\mathbb C$ uses the complex absolute value on each of the $n+1$ embedded coefficients.

**Theorem.** Let $K$ be any field of characteristic zero, let $\iota\colon K\to\mathbb C$ be a field embedding, and let $f\in K[X]$ have degree $n>0$. For every real $\varepsilon>0$ there is an $a\in\mathbb Q\setminus\{0\}$ such that, writing $a_K$ for its image in $K$ and $g(X)=f(X+a_K)$,

- $g\ne f$, $\deg g=n$, and $g$ and $f$ have the same leading coefficient.
- For every $i\ge 0$, $|\iota(g_i)-\iota(f_i)|<\varepsilon$.
- There is a $K$-algebra isomorphism $e\colon F_f\to F_g$ such that, for every $r\in F_f$, $r$ is a root of $f$ if and only if $e(r)-a_K$ is a root of $g$, with $a_K$ viewed in $F_g$.

Also, for all distinct $f,g\in\mathbb Z[X]$, there exists an index $i\ge 0$ such that $|f_i-g_i|\ge 1$.

## Proof

### Coefficients of a translate

For a polynomial $p\in R[X]$ over a commutative semiring $R$, put $d=\deg p$, using $d=0$ for the zero polynomial. Expand $p(X+z)=\sum_{j=0}^d p_j(X+z)^j$ by the binomial theorem. For every $i\ge 0$ this gives

$$
[X^i]p(X+z)=\sum_{j=i}^d p_j\binom ji z^{j-i}.
$$

The sum is empty if $i>d$, since the terms with $j<i$ cannot contribute to $X^i$. For $f$ of degree $n>0$ over $K$, the coefficient of $X^n$ in $f(X+a_K)$ is $f_n\ne 0$, and higher coefficients vanish. The coefficient of $X^{n-1}$ is $f_{n-1}+nf_na_K$. If $a\ne 0$, then $a_K\ne 0$ by injectivity of the rational embedding into $K$. Characteristic zero also gives $n\ne 0$ in $K$, so $nf_na_K\ne 0$. The translate therefore has the same degree and leading coefficient as $f$ and is distinct from it.

### A single small rational shift

Apply $\iota$ to the coefficients of $f$ to obtain $p\in\mathbb C[X]$. For each $0\le i\le n$, the coefficient $[X^i]p(X+z)$ is continuous in $z$ by the displayed formula, which is a finite sum of constant multiples of powers of $z$. At $z=0$ this coefficient is $p_i$. Consequently each continuous function $z\mapsto |[X^i]p(X+z)-p_i|$ has value zero at zero. Since $\varepsilon>0$, each function is less than $\varepsilon$ on a neighborhood of zero. Intersect these neighborhoods for $i=0,\ldots,n$ and choose a disk of radius $\delta>0$ about zero inside the intersection.

By density of the rationals in the reals, choose $a\in\mathbb Q$ with $0<a<\delta$. Its complex image has absolute value $a$, so it lies in the disk of radius $\delta$. The field embedding respects the rational casts and commutes with polynomial substitution, so $p(X+a)$ is obtained by applying $\iota$ to the coefficients of $g$. This gives the required bound through degree $n$. Above degree $n$, both coefficients vanish and the bound follows from $\varepsilon>0$.

### Splitting fields and the root action

In any extension field $L$ of $K$, evaluation gives $g(t)=f(t+a_K)$. Both polynomials are nonzero by their positive degrees. Hence $r$ belongs to the root set of $f$ in $L$ exactly when $r-a_K$ belongs to the root set of $g$ there.

Take $L=F_f$. The factorization of $f$ into linear factors over $F_f$ gives a linear factorization of $g$ there by replacing each factor $X-r$ by $X-(r-a_K)$ and retaining the leading coefficient. The $K$-subalgebra of $F_f$ generated by the roots of $g$ contains every root $r$ of $f$, since it contains both $r-a_K$ and the scalar $a_K$. The roots of $f$ generate all of $F_f$ as a $K$-algebra by the splitting-field property. Thus $g$ splits over $F_f$ and its roots generate $F_f$, so $F_f$ is also a splitting field of $g$.

By uniqueness of splitting fields up to $K$-algebra isomorphism, there is an isomorphism $e\colon F_f\to F_g$. It fixes the coefficients of $f$, so $f(e(r))=e(f(r))$ for every $r\in F_f$. Injectivity of $e$ and the evaluation identity now give

$$
f(r)=0\quad\Longleftrightarrow\quad f(e(r))=0
\quad\Longleftrightarrow\quad g(e(r)-a_K)=0.
$$

The root correspondence is bijective because $e$ and translation are bijective on the fields. It intertwines the automorphism actions under the group isomorphism $\sigma\mapsto e\sigma e^{-1}$, since these automorphisms fix $a_K$. Thus every coefficient neighborhood of $f$ contains a distinct $g$ with the same degree and Galois permutation group on the roots, up to relabeling.

### Integer coefficients

Polynomials are determined by all their coefficients, so distinct integer polynomials differ at some index $i$. The difference $f_i-g_i$ is a nonzero integer, whose absolute value is at least one.

## Lean statements

- `OMA.S_mo_278445.main` states the rational translation result and the integer coefficient bound as a conjunction. [Lean statement](statement.lean)
- `mo278445_coeff_translate` gives the binomial coefficient formula over a commutative semiring. `mo278445_translate_ne` uses the coefficient immediately below the leading one to show that a nonzero translation changes a positive-degree polynomial in characteristic zero. `mo278445_continuous_coeff` establishes continuity in the complex shift for each coefficient. [Lean proof](proof.lean)
- `mo278445_root_translate` gives the root membership equivalence in an extension field when both polynomials are nonzero. `mo278445_splitting_equiv` uses splitting and generation by the roots to produce the splitting-field isomorphism with the specified root correspondence. [Lean proof](proof.lean)
- `OMA.solution` proves the conjunction. It combines the finitely many coefficient neighborhoods, chooses a rational in the resulting interval, verifies the translation properties, and proves the coefficient bound over the integers by polynomial extensionality. [Lean proof](proof.lean)
