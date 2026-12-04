# Alternative parallel paths: formal statement

[Source problem](https://mathoverflow.net/questions/237695) (2016)

The graph is the union of $n$ mutually disjoint strings and one additional string, with a pair of opposite edges for each string at a crossing. The paths in a replacement family must connect the original endpoint pairs, share no edges, and never both go straight through a common vertex.

## What the formal statement says

For each natural number $n$ there is a threshold $N$ depending only on $n$ such that the following holds for any graph made of $n$ mutually disjoint finite simple strings and one additional finite simple string, with distinct ends and more than $N$ crossings, each on the additional string and exactly one original string. There is one simple replacement path per original endpoint pair, with pairwise disjoint edge sets and at least one path using a different edge set from its original string. At each crossing, at most one replacement path uses both incident edges of the same string.

## Scope notes

Counts and thresholds are natural numbers. The original strings are indexed by the n indices starting at zero and are simple finite paths oriented from their first end to their second end. The additional string is also simple and is indexed separately. The crossing vertices are numbered in order along the additional string. Each occurs once on exactly one original string. Original strings with no crossings have empty crossing lists. All ends are distinct. Consecutive vertices on each string determine a separate edge. These edges are each subdivided once in a simple graph to preserve parallel edges. The candidate paths are walks satisfying path, with exactly one path for each original pair of ends. A path uses an edge when it visits its subdivision vertex, and goes straight at a crossing when it uses the two incident edges of the same string there. Edge sets determine the paths with these ends. The model uses the graph and its opposite pairs without an ambient embedding or a monotonicity condition.

The following material from the source is outside the formal statement. The illustrated example and the answer's claims about assembling paths and minimal height.

## Status

Open

## Verification

Accepted by the official LeftToSolve checker at pin `265a623cd4aaaa17e6fb1dfbdce6b8438f0ad188`. The [Lean statement](statement.lean) has SHA-256 `0aeea6fe0dd709450c6c9198c4df412af7023764f305d55abda06aaafb25c2cc`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-237695)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
