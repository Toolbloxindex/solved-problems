# Good choice of extension of equivariant map: formal statement

[Source problem](https://mathoverflow.net/questions/220468) (2015)

For a compact Lie group $K$ and a $K$-space $Y$ whose proper closed subgroup fixed spaces are contractible and whose $K$-fixed space is empty, the problem asks for continuous and strictly functorial choices of extensions. “I wonder whether there is any specific construction of the extension $\widetilde{f}$ such that we have a covariant functor from $C_K$ to the category of topological spaces, sending $G$ to $Map_K(G, Y)$, and a morphism $H\hookrightarrow G$ to $f\mapsto \widetilde{f}$.

## What the formal statement says

Let $K$ be a compact Lie group acting continuously on a space $Y$, with $Y^K$ empty and $Y^L$ contractible for every proper closed subgroup $L$ of $K$. Among compact Lie groups containing $K$ in a fixed set-theoretic universe, one can simultaneously assign to each literal subgroup inclusion $H\hookrightarrow G$ a continuous extension operator from the compact-open space of $K$-equivariant maps $H\to Y$ to that of maps $G\to Y$, using left translation on the domains. Each extended map agrees with the original on $H$, and the operators preserve identities and composition exactly.

## Scope notes

Groups have carriers in a fixed universe of ZFSets so the category uses literal subgroup inclusions with the subgroup topology. Compact Lie groups are compact Hausdorff groups admitting a smooth real manifold structure without boundary, modelled on `Euclidean space ℝ (the n indices starting at zero) for some n : ℕ, with compatible manifold charts and lie group` conditions. The domains carry the left translation action of $K$. The target has a a group or monoid action and a continuous scalar action, and its fixed spaces are the subtypes of fixed points. Equivariant mapping spaces are subspaces of compact-open continuous map spaces. The object assignment of the functor is fixed, so the statement gives its continuous arrow maps and their identity and composition laws directly.

The following material from the source is outside the formal statement. The contextual obstruction-theory claims about individual extensions and uniqueness up to homotopy relative to $H$, and the contravariant restriction functor.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030005/mo-220468) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/182916)

## Verification

Accepted by the official LeftToSolve checker at pin `81c2ea4debbcf9c787d916e2c4abb94f58495a82`. The [Lean statement](statement.lean) has SHA-256 `d172940330bb8199b0bdc2ecf582eefe87bb5295aed8449078b349ad490611db`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-220468)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
