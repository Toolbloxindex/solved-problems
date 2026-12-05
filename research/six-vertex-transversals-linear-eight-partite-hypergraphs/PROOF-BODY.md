## Blocks and pairing

Number the edges by a set $I$ of size $m$. On each of the eight sides, take the nonempty incidence blocks of the vertices, viewed as subsets of $I$. Each side is a partition of $I$. Every pair of indices belongs to exactly one block across the eight partitions by intersection and linearity. Therefore distinct blocks have intersection of size at most one, and their pair contributions sum to $\binom m2$. A cover is a collection of blocks whose union is $I$. All these properties pass to a restriction to a subset of $I$, by intersecting the blocks with that subset and discarding empty intersections.

After choosing $j$ blocks covering $u$ indices, we can cover the remaining indices in pairs and cover a leftover singleton with one block, for a total of at most $j+\lceil(m-u)/2\rceil$. In particular, whenever a restriction to the complement of the chosen blocks has a cover, it lifts to a cover of the corresponding indices in the original instance.

## Two residual bounds for four-block covers

**Nine indices.** A block of size at least three, followed by pairing, gives a cover by at most four blocks. If every block has size at most two, a fixed index must use eight different two-blocks to meet the other eight indices. It belongs to one block on each side, so every block on every side has size two. A partition of nine indices into pairs is impossible.

**Ten indices.** A block of size at least four, or two disjoint triples, gives a cover by at most four blocks after pairing. Assume neither exists. Every index belongs to a triple because it must meet nine other indices across eight sides, and blocks of size at most two would account for at most eight of those meetings. The triples form a nonempty family whose members meet pairwise in exactly one index. If they share a common index, their pairs of other indices are disjoint, and the ten indices allow at most four such pairs. Their union then has size at most nine.

Otherwise, each index is in at most three triples. Indeed, for any index $x$ there is a triple avoiding $x$, and it meets all triples through $x$ at distinct indices. The family has $t\le7$ members because any one triple meets the other $t-1$ and each of its three indices is in at most two other triples. If $d_x$ counts the triples through $x$ and $U$ is their union, pair counting gives

$$
\binom{t}{2}=\sum_{x\in U}\binom{d_x}{2}
\le\frac32\sum_{x\in U}(d_x-1)
=\frac32(3t-|U|).
$$

For $1\le t\le7$ the resulting bound $3t-\lceil t(t-1)/3\rceil$ is at most eight. In both cases the union falls short of ten. This proves the four-block cover bound.

## Residual bounds for five-block covers

At most ten indices can be covered in five blocks by pairing. For $m=11,12,13,14$, suppose no five-block cover exists.

- **Eleven.** A block of size at least three would yield a five-block cover by pairing. Each side can then account for at most five pairs, so all sides account for at most 40, below the required 55.
- **Twelve.** A block of size at least four or two disjoint triples would yield a five-block cover. A side can contain at most one triple and account for at most $3+\lfloor9/2\rfloor=7$ pairs. The eight sides account for at most 56, below 66.
- **Thirteen.** A block of size at least five would yield a five-block cover. Any two 4-blocks would cover at least seven indices by linearity, giving a five-block cover after pairing the remaining at most six. Thus at most one 4-block occurs across all sides. Its side has no triple since a disjoint 4-block and triple also cover seven indices. That side accounts for at most $6+\lfloor9/2\rfloor=10$ pairs. Each other side has at most two triples because three disjoint triples would give a five-block cover after pairing. It accounts for at most $6+\lfloor7/2\rfloor=9$ pairs. The total is at most $10+7\cdot9=73$, below 78. When there is no 4-block the total is at most 72.
- **Fourteen.** A block of size at least six would yield a five-block cover. Removing a 5-block or 4-block leaves nine or ten indices, respectively, and the four-block bounds above give a five-block cover including the removed block. Thus all blocks have size at most three. Four disjoint triples would yield a five-block cover, so each side accounts for at most $9+\lfloor5/2\rfloor=11$ pairs. The total is at most 88, below 91.

## Exhaustion for at most 19 indices

Pairing covers the case $m\le12$. For $13\le m\le19$, consider an instance without a six-block cover. If some block has size at least five, its complement has at most 14 indices and admits a five-block cover by the residual bounds. It therefore suffices to consider block sizes at most four.

On one side let $a$ be the number of 4-blocks and $b$ the number of triples. Since these blocks are disjoint, $a+b\le6$. Selecting them and pairing the remainder shows $2a+b\le m-13$, since a value of at least $m-12$ gives a six-block cover. The number of pairs on that side is at most

$$
6a+3b+\left\lfloor\frac{m-4a-3b}{2}\right\rfloor
=\left\lfloor\frac{m+4(2a+b)-b}{2}\right\rfloor.
$$

For $m=18$, if $2a+b=5$ then $b\ge1$, and if $2a+b<5$ the same pair bound is even smaller. Using this observation for 18 and $b\ge0$ elsewhere gives the following exhaustive comparison.

| Indices $m$ | Upper bound across eight sides | Required $\binom m2$ |
|---:|---:|---:|
| 13 | 48 | 78 |
| 14 | 72 | 91 |
| 15 | 88 | 105 |
| 16 | 112 | 120 |
| 17 | 128 | 136 |
| 18 | 144 | 153 |
| 19 | 168 | 171 |

Each bound is strictly below the required pair count. This gives the six-block cover and proves the theorem.

