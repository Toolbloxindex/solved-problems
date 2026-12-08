# The exact idempotent word diameter of the tournament `π_n`

Let `π_n` have arcs `i → i+1` and `j → i` for `j ≥ i+2` on
`[n]`. The arc `i → j` gives the idempotent that sends `i` to `j`
and fixes the other vertices. We read products from left to right.
Write `ℓ(T,β)` for the shortest arc word for a singular transformation
`β` and `ℓ(T,r)` for the largest such length among maps of rank `r`.
The diameter `ℓ(T)` is the maximum over all singular maps.

Cameron, Castillo-Ramirez, Gadouleau and Mitchell gave quadratic bounds
for the extremal tournament diameter and proposed an exact value
at `π_n`. Their Theorem 3.11 and Conjecture 4.1 give the bounds and
the proposed value. [Journal paper, §§3.2 and 4](https://link.springer.com/article/10.1007/s10801-016-0703-9)

**Theorem 1.** For every `n ≥ 3`, put `α = (n,n−1,…,2,n)` in
one-line notation. Then
$$
\ell(\pi_n,\alpha)=\ell(\pi_n,n-1)=\ell(\pi_n)
=\frac{n^2+3n-6}{2}.
$$
This settles the fixed-tournament diameter and its specified witness
in [Conjecture 4.1, numbered 3.15 in the preprint](https://arxiv.org/pdf/1602.00935#page=16).
The comparison with other tournaments at ranks at least two remains open.

The lower bound counts token inversions after the forced first merge.
For the upper bound we route labels with one vacant vertex by sorting
successively longer prefixes. We then collapse each fibre and apply
the routing bound with temporary labels at all but one of the vacancies.

## The reversal

The rank of `α` is `n−1`, with sole nonsingleton fibre `{1,n}`.
Fibres can only merge as a word is read, so its first letter is
`n → 1`. Every later effective letter moves a token into the unique
vacancy, since a further merge would lower the rank. Label the tokens
by their left-to-right order immediately after the first letter. Their
target order is reversed. The vacancy starts at `n` and ends at `1`.

Write `F` for the number of moves by one vertex to the right, `B`
for the number of jumps to the left, and `S` for the sum of the
distances of the left jumps. Summing token displacements gives
`F−S=n−1`. A right move preserves the token order and a left jump of
distance `d` crosses exactly `d−1` tokens. Thus
`S−B ≥ binom(n−1,2)`. Two tokens that never jump left retain their
relative order, so `B ≥ n−2`. Therefore the word length is at least
$$
1+F+B\ge n+\binom{n-1}{2}+2(n-2)=\frac{n^2+3n-6}{2}.
$$

A word achieving equality starts with the forced merge, then slides
the vacancy from `n` to `1` using right moves. For `i=2,…,n−1`
in order, send token `i` from vertex `i+1` to the vacancy at `1`,
then slide the vacancy from `i+1` back to `1`. Immediately before
this iteration the vacancy is at `1`, the first `i−1` tokens are
in decreasing order, and the remaining tokens are in increasing
order. Each jump extends the decreasing prefix by one and every
crossing introduces an inversion. The resulting map is `α` and
the word attains the bound.

## Routing with one vacancy

Put `D_n = (n²+3n−8)/2`. A placement consists of `n−1` distinct
tokens and one vacancy, and a move follows a tournament arc from a
token to the vacancy.

**Lemma 2.** Any placement can reach any prescribed placement on
`π_n` in at most `D_n` moves.

For `n=3,4,5`, the placement graph diameters are `5,10,16`.
The other finite input to the proof is the following calculation
on six vertices. Its entries bound the distance for any two label
orders with the displayed vacancies.

| Initial vacancy `s` | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Maximum distance to a placement with vacancy 6 | 13 | 14 | 15 | 16 | 17 | 18 |

Both computations use the recurrence in Verification.

Let `n≥6`, and let the initial and target vacancies be `h` and
`t`. Set `s=min(h,6)`. Move the vacancy from `h` down to `s`
with `h−s` right moves. On the first six vertices alone, order the
five tokens by their order in the target placement and put the
vacancy at `6`. The table gives at most `12+s` moves.

At step `i`, for `i=6,…,n−1`, the first `i−1` tokens are in
target order at vertices `1,…,i−1`, the vacancy is at `i`, and the
next token is at `i+1`. Let `k` be the position of that next token
in the desired order among the resulting `i` tokens.

- If `k<i`, slide the vacancy left to `k` and send the new token
  from `i+1` to `k`. The jump spans at least two vertices. This
  costs `i−k+1≤i`.
- If `k=i`, use the directed triangle on `i−1,i,i+1`. Repeatedly
  moving the token at the predecessor of the vacancy into it forms
  a six-step cycle of placements on the triangle. The step from
  the desired placement back to the current one is `i → i+1`,
  so the other five steps reach the desired placement. This costs
  `5≤i`.

Each iteration ends with the vacancy at `i+1` and the enlarged
prefix in target order. Once the vacancy is at `n`, slide it left
to `t`. The final token positions are now prescribed. The cost is
bounded by
$$
(h-s)+(12+s)+\sum_{i=6}^{n-1} i+(n-t)
=\binom{n-1}{2}+2(n-2)+h-t
\le D_n.
$$
The reversal with initial vacancy `n` and final vacancy `1` shows
this diameter bound is sharp.

## Singular transformations of any rank

Let the target map have rank `r<n` and set `d=n−r`. In each fibre,
choose a vertex reachable from every vertex of the fibre in the
induced tournament. Such a vertex exists because the condensation
of a tournament is a totally ordered set of strongly connected
components. A directed spanning tree pointing to that vertex permits
one merge per edge, from leaves toward the root. This gives
`d` merges in total, as in Lemma 3.9(1) of the source. There are now
`r` real tokens representing the fibres and `d` vacant vertices.
[Journal paper, Lemma 3.9](https://link.springer.com/article/10.1007/s10801-016-0703-9)

Add `d−1` temporary labelled tokens at vacancies and mark the last
vacancy. Assign the real tokens to their required images. Assign
the temporary tokens to distinct vertices outside the required
image, so that each temporary token changes position. For `d=1`
there is no temporary token. For `d=2` there are two possible
target positions and at most one is forbidden. For `d≥3`, pick
any `d−1` target vacancies. Start with a bijection from temporary
tokens to those vertices. Swap assigned positions of pairs of
fixed tokens until at most one remains, then swap that token's
assignment with any other assignment if one remains. This leaves
every temporary token with a different target from its start.

Lemma 2 supplies a route of at most `D_n` moves. Project it to a
word on the real tokens by dropping every move of a temporary
token. In the projection, both the marked vacancy and the positions
of the temporary tokens are empty. Each real move is therefore
legal, and at least `d−1` moves have been dropped. The resulting
word including the initial merges has length at most
`d+D_n−(d−1)=D_n+1`, completing Theorem 1.

## Verification

The finite calculation starts from the increasing token order with
a specified vacancy. Renaming tokens sends any starting placement
with that vacancy to this representative and preserves the
transition graph. Each state is a permutation of `0,…,n−1`, with
`0` denoting the vacancy. Each new distance layer is formed by
swapping the vacancy with every position that has an arc into it,
then discarding states in earlier layers.

```text
layer = {canonical starting placement}; seen = layer; depth = 0
while layer is nonempty:
    for each state in layer:
        record depth for the state's current vacancy
    layer = union of legal successor states of states in layer minus seen
    seen = seen union layer
    depth = depth + 1
```

Record the maximum depth per current vacancy. The computation
visits all `n!` placements for every starting vacancy used.
For `n≤5` take the maximum over both initial and final vacancies.
For `n=6` take the column for final vacancy 6. The supplied checker
also forms the backward layers from each fixed target vacancy by
scanning the complete permutation set and compares the two matrices.
Replay with `nice -n 10 python3 -B code/one_hole_base.py`.
The recorded output is in [data/one-hole-base.txt](data/one-hole-base.txt).

Codex (GPT-6, session model) developed the proof, code, and
exposition on 8 December 2026. The all-orders argument uses the
bounded permutation computation above. The proof awaits independent
human review and has no Lean formalization.
