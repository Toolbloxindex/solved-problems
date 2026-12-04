# The embedding of a Banach lattice in an ultrapower: formal statement

[Source problem](https://mathoverflow.net/questions/431661) (2022)

For a Banach lattice, the problem asks whether one can extend the constant-family embedding into a suitable ultrapower to an embedding of the bidual that preserves and reflects order. Is it possible to find $I_0$ and $\mathcal{U}_0$ so that the order in $E_{\mathcal{U}_0}$ induces through $E^{**}\to E_{\mathcal{U}_0}$ the order in $E^{**}$?

## What the formal statement says

For every real Banach lattice $E$, there are an index set $I$, a nonprincipal ultrafilter $\mathcal U$ on $I$, and a linear map $j\colon E^{**}\to E_{\mathcal U}$ that sends the canonical image of each $x\in E$ to the class of its constant family. There are constants $c,C>0$ such that $c\|\xi\|\le\|j(\xi)\|\le C\|\xi\|$ for every $\xi\in E^{**}$. For all $\xi,\eta\in E^{**}$, the inequality $j(\xi)\le j(\eta)$, defined by the norm of the positive part of the coordinatewise difference tending to zero along $\mathcal U$, holds exactly when $\xi(\varphi)\le\eta(\varphi)$ for every positive continuous linear functional $\varphi$ on $E$.

## Scope notes

Banach lattices are real complete normed vector lattices with solid norm, using normed add comm group, normed space over ℝ, Lattice, ordered add monoid, pos s mul mono, has solid norm and complete space. The lattice and the existential index type range over the same arbitrary universe. A non-trivial Ultrafilter contains no singleton. The index type has the discrete topology, so bounded continuous function gives all norm-bounded families. Quot identifies families whose difference tends to zero in norm along the ultrafilter. The quotient norm is the ultrafilter limit of the coordinate norms. Ultrapower order is tested by the norm-nullness of the positive part of the coordinate difference. Both duals are continuous duals (the continuous linear dual), and the bidual order tests against positive continuous linear functionals. An embedding is a linear Banach-space embedding, expressed by positive lower and upper norm bounds. Its restriction along canonical bidual map agrees with the constant-family map.

The following material from the source is outside the formal statement. the general Banach-space ultrapower extension theorem, the Banach lattice structure of ultrapowers, the order embedding of the original lattice into every ultrapower, or an order-sensitive principle of local reflexivity.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030004/mo-431661) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174818)

## Verification

Accepted by the official LeftToSolve checker at pin `97ac413e4af3380c9240bbe7ed9db113943f4391`. The [Lean statement](statement.lean) has SHA-256 `c865b38781267a08fd4d61b161fbeac53877d36bb44b34124ad160141b07214e`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-431661)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
