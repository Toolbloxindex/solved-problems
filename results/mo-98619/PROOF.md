# A nonrational subfield of the same uncountable cardinality

Let $F$ be any prime field and $X$ an uncountable set of independent indeterminates. The rational function field $F(X)$ has a subfield of cardinality $|X|$ that is not isomorphic to $F(X)$. The official LeftToSolve checker verified the construction in Lean 4. [Original MathOverflow problem](https://mathoverflow.net/questions/98619)

## A family of fixed fields and their norm equations

Use independent variables $b,s,z_n$ for $n\ge0$, with additional variables $z_x$ for $x\in X$. This still gives a rational function field of cardinality $|X|$ which embeds into $F(X)$ by renaming variables. Put $a=s(1-s)$ and $c_n=b-a^n$. For a subset $P$ of the natural numbers define an involution $\sigma_P$ by fixing $b$ and all $z_x$, sending $s$ to $1-s$, and sending $z_n$ to $c_n/z_n$ for $n\in P$. All other $z_n$ are fixed. The $c_n$ are invariant, so applying this substitution twice is the identity. Write $E_P$ for the fixed field.

For $n\in P$, define $v=(z_n-\sigma_P z_n)/(2s-1)$ and $u=z_n-sv$. These belong to $E_P$ and satisfy

$$
u^2+uv+a v^2=(u+sv)(u+(1-s)v)=c_n.
$$

The denominator is nonzero also in characteristic two. For $n\notin P$ no such solution exists in $E_P$. In the polynomial ring $c_n$ is prime since it is linear and monic in $b$. Localize by all $z_j,z_x$ and by $c_j$ for $j\in P$. These elements are not divisible by $c_n$. The involution is an automorphism of the localized ring fixing $c_n$, so the valuation at $c_n$ is invariant under it. A norm $w\sigma_P(w)$ has even valuation there, while $c_n$ has valuation one. The displayed equation would express $c_n$ as such a norm.

## Why the largest fixed field is not rational

Take $E=E_{\mathbb N}$. Suppose $E$ were rational over the prime field. In a rational transcendence basis, $a$ and $b$ involve only finitely many basis elements. As rational expressions in the original variables, those finitely many elements involve only finitely many of the $z_n$. Choose an unused index $n$. The involution with just that index omitted agrees with the full involution on all the selected basis elements, so they lie in $S=E\cap E_{\mathbb N\setminus\{n\}}$. This field is infinite because it contains $b$.

The norm equation at $n$ has a solution in $E$. Express this solution using the rational transcendence basis. Keeping the finitely many basis elements needed for $a,b$, specialize all other variables appearing in the solution to constants in $S$, avoiding the zeros of its finitely many denominator polynomials. This is possible over the infinite field $S$, and the specialized equation gives a solution in $S$. That contradicts the valuation obstruction in $E_{\mathbb N\setminus\{n\}}$. Any abstract isomorphism of fields fixes the prime field, so this rules out the stated isomorphism. The fixed variables $z_x$ give $|E|\ge|X|$, and the ambient rational field has cardinality $|X|$. Embedding $E$ by renaming variables completes the construction.
