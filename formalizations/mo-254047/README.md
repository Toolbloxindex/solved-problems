# Descent of flatness from algebras to monoids II: formal statement

[Source problem](https://mathoverflow.net/questions/254047) (2016)

Let the finite-dimensional real vector space carry a lattice and take sharp rational polyhedral cones $\sigma\subseteq\tau$. Let $u$ be the inclusion of the lattice points of the dual of $\tau$ into those of the dual of $\sigma$.

## What the formal statement says

For any finite-dimensional real vector space with a full lattice and any sharp rational polyhedral cones $\sigma\subseteq\tau$, let $u:A\hookrightarrow B$ include the dual-lattice points of $\tau^\vee$ into those of $\sigma^\vee$ as additive monoids. If $R[A]\to R[B]$ is flat for some nonzero commutative ring $R$ with identity, then $u$ is flat for the translation action. Explicitly, any $b,b'\in B$ have a common predecessor $c\in B$ with $b=u(a)+c$ and $b'=u(a')+c$ for some $a,a'\in A$, and any equality $u(a)+b=u(a')+b$ admits $c\in B$ and $d\in A$ with $b=u(d)+c$ and $a+d=a'+d$.

## Scope notes

The space is a finite-dimensional ℝ-module. A real basis indexed by the indices below finite module dimension ℝ V presents the lattice as its `ℤ)-span. The dual lattice consists of real linear forms taking integer values on that basis. Cones use pointed cone ℝ V, and sharpness is salient on the associated convex cone, excluding any nonzero vector together with its negative. Rationality and polyhedrality use finitely many closed half-spaces with normals in the dual lattice. This is the standard toric meaning of the source's “hyperplanes.” dual uses the evaluation pairing with the nonnegative sign. The lattice points of each dual form an additive submonoid of the real dual. The algebra map is induced by the inclusion through add monoid algebra and its flatness is flat. The coefficient ring is commutative with identity and Nontrivial. Monoid flatness is flatness of the target as a set with the source acting by translation. Its two conditions are cofilteredness of the category with arrows b → u a + b labelled by a. The target contains zero, so this category is nonempty.

The following material from the source is outside the formal statement. Steinberg's counterexample for arbitrary monoid morphisms and why it falls outside the sharp cone setting, the torsionfreeness, integral closedness and finite generation of the lattice monoids, and the comments on flatness, localization and intersections of translates.

## Status

LeftToSolve PR · [Proof page](https://www.tomdco.com/research/v0.0.202612030002/mo-254047) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/173708)

## Verification

Accepted by the official LeftToSolve checker at pin `c3b023867efb6cb5c2e0d164c326bec2e7fc8373`. The [Lean statement](statement.lean) has SHA-256 `3b94cf2ac93a13f6bdf88a2dc25ecfc5617c1cf90dadcaa20400cbe6b2788896`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-254047)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
