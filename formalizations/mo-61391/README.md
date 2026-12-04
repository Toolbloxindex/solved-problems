# Zipper action of a discrete group: formal statement

[Source problem](https://mathoverflow.net/questions/61391) (2011)

Juschenko asks, “Is it true that if $\Gamma$ has zipper action then $\Gamma$ is sofic?” A zipper action is a left action with a subset whose symmetric difference with every translate is finite and for which the elements of the group with difference size at most any positive radius form a finite set.

## What the formal statement says

A discrete group $G$ is sofic if it has a left action on a set with a subset $Z$ such that $gZ\mathbin{\triangle}Z$ is finite for every $g\in G$ and only finitely many $g$ have $|gZ\mathbin{\triangle}Z|\le r$ for each real $r>0$. Thus for every finite $F\subseteq G$ and every $\varepsilon>0$, there is a map $\sigma$ from $G$ to the permutations of a nonempty finite set that sends the identity to the identity, has normalized Hamming distance less than $\varepsilon$ between $\sigma(gh)$ and $\sigma(g)\sigma(h)$ for all $g,h\in F$, and separates the images of distinct elements of $F$ by distance greater than $1-\varepsilon$.

## Scope notes

A discrete group is represented by its underlying Group. The action uses a group or monoid action on an arbitrary type, with universe levels allowing the group and the action set to vary. Subsets and their translates use Set and image. The symmetric difference uses symm diff, with finiteness expressed by finiteness and cardinality by encard. Radii are positive reals. An integer cardinality bound by a positive real is expressed using its natural floor. Soficity uses finite test sets Finset G and positive real tolerances. The approximating maps send the identity to the identity and take values in permutations (the indices below n + 1) for some natural n, ranging over all positive permutation degrees. hamming dist counts disagreements. Its normalized value is rational and is cast to the reals for comparison with the tolerance.

The following material from the source is outside the formal statement. The comments' claim that zipper actions imply the Haagerup property and their discussion of whether the Haagerup property implies soficity.

## Status

Open

## Verification

Accepted by the official LeftToSolve checker at pin `e38b63bd5763876e0cf77cf6c4007c7055d6b241`. The [Lean statement](statement.lean) has SHA-256 `1ae220ddb3ce5ed91e1ab3d5e1e11ead48a54545704793be79d229c0e19ff661`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-61391)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
