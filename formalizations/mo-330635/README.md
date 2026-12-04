# CCC forcings and measurable cardinals: formal statement

[Source problem](https://mathoverflow.net/questions/330635) (2019)

Suppose $\kappa$ is measurable with a witnessing normal ultrafilter $U$ and $P$ is a ccc forcing. Let $\langle p_i: i < \kappa \rangle$ be a sequence of conditions in $P$ such that for every $X \in U$, $\{p_i: i \in X\}$ is predense in $P$.

## What the formal statement says

Let $\kappa$ be any measurable cardinal, $U$ a normal measure on $\kappa$, and $P$ a forcing partial order whose antichains are all countable. For any sequence $(p_i)_{i<\kappa}$ in $P$, assume that for every $A\in U$, each condition in $P$ has a common stronger condition with some $p_i$ indexed by $A$. Then there is an infinite $X\subseteq\kappa$ such that $\{p_i:i\in Y\}$ is predense in $P$ for every infinite $Y\subseteq X$.

## Scope notes

The indices form the well-ordered type κ.ord.to type of the initial ordinal of the cardinal κ. A witnessing normal measure is a Ultrafilter on this type, with κ uncountable, no singleton in the ultrafilter, cardinal inter filter completeness for families of size strictly below κ, and normality in the form that a regressive function on a member of the ultrafilter is constant on a member. Forcing conditions form a partial order in an independent universe, with stronger conditions below weaker conditions. Compatibility means having a common stronger condition. The ccc requires every set of pairwise incompatible conditions to be countability, using antichain for the compatibility relation. A set is predense if every condition is compatible with some member of the set. The sequence is a function, its indexed subfamilies give set images, and infinity means infinitude.

The following material from the source is outside the formal statement. The comments' special cases involving small separative posets with a greatest element, Cohen and random forcings, splitting reals, and finite-support iterations, or the variant with uncountable sets in a complete ccc Boolean algebra.

## Status

Open

## Verification

Accepted by the official LeftToSolve checker at pin `7f8a3a31bb0ac41569e2fea42bc25c14c005f654`. The [Lean statement](statement.lean) has SHA-256 `ad75072527fabcf53fb5476604569997a2166839b6fcf32a68c4d94863cdd956`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-330635)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
