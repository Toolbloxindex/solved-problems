# A linear injection and surjection from a common finite-dimensional space are bijective when their targets have equal dimension

## Source and exact scope

The problem, credited to curious math guy, asks whether subquotient inclusion between two semisimple representations $G\to\mathrm{GL}_n(K)$ can be tested by a partial order on their character functions. Here $G$ is a group, $K$ is algebraically closed of characteristic zero, and the character of a representation $\rho$ is the function $g\mapsto\operatorname{tr}(\rho(g))$. Both representations in the problem have dimension $n$. [MathOverflow problem](https://mathoverflow.net/questions/415474)

The formalization uses the statement from LeftToSolve's open-math-agents repository (commit 7f5e0bbdd1037c502ba75c1568f45719830447b6).

Suppose a finite-dimensional vector space embeds linearly into one space and maps linearly onto another. If the two target spaces have the same finite dimension, the given embedding and surjection each have a linear inverse. This holds over any field.

This is a supporting result for the problem. If the representation on $W$ is a subquotient of the representation on $V$, some invariant subspace $U$ of $V$ admits a surjective equivariant map onto $W$. In the problem, $V$ and $W$ have the same dimension, so the theorem applies to the inclusion of $U$ into $V$ and the map onto $W$. Both maps and their inverses are equivariant, which gives an isomorphism between the representations on $V$ and $W$. Conversely, an equivariant isomorphism exhibits a subquotient by taking $U=V$. This reduction explains how the checked bijectivity result supports the problem's question about a character-based partial order.

**Theorem.** Let $K$ be any field and let $U,V,W$ be finite-dimensional vector spaces over $K$. For every pair of $K$-linear maps $f\colon U\to V$ and $g\colon U\to W$, if $f$ is injective, $g$ is surjective, and $\dim_K V=\dim_K W$, then $f$ and $g$ are both bijective.

## Proof

Write $d_X=\dim_K X$ for a finite-dimensional $K$-vector space $X$. For a linear map $T\colon A\to B$ between such spaces, rank–nullity gives
$$
d_A=\dim_K\ker T+\dim_K\operatorname{im} T.
$$
Since $\operatorname{im} T$ is a subspace of $B$, its dimension is at most $d_B$, with equality exactly when it is all of $B$. This follows by extending a basis of the image to a basis of $B$. Likewise, the kernel has dimension zero exactly when it is the zero subspace. Thus injectivity gives $d_A=\dim_K\operatorname{im} T\le d_B$, and surjectivity gives $d_B=\dim_K\operatorname{im} T\le d_A$. When $d_A=d_B$, rank–nullity also shows that the kernel is zero exactly when the image is all of $B$. Hence in equal finite dimensions, injectivity and surjectivity are equivalent.

Apply the injective dimension bound to $f$ and the surjective dimension bound to $g$. They give
$$
d_W\le d_U\le d_V.
$$
The hypothesis $d_V=d_W$ now gives $d_V\le d_U$ as well, so $d_U=d_V$ by antisymmetry, and therefore $d_U=d_W$. Apply the equal-dimension equivalence first to $f$, whose injectivity is given, to obtain surjectivity. Apply it next to $g$, whose surjectivity is given, to obtain injectivity. This proves both bijectivity claims.

## Lean statements

- `OMA.S_mo_415474.main` states the theorem for finite-dimensional modules over a field. It concludes the conjunction of the two bijectivity assertions. [Lean statement](statement.lean)
- `OMA.solution` proves that same proposition. It uses `LinearMap.finrank_le_finrank_of_injective` for $f$, `LinearMap.finrank_le_finrank_of_surjective` for $g$, and the two directions of `LinearMap.injective_iff_surjective_of_finrank_eq_finrank` to complete the bijectivity assertions. [Lean proof](proof.lean)
