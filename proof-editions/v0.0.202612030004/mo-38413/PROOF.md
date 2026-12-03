# Simple torus-bounding loops need not generate the commutator subgroup

For a torus with one open disk removed and basepoint $p$ on the boundary, simple based loops of the prescribed torus-bounding type do not generate the commutator subgroup. In fact there is a character of the commutator subgroup that vanishes on every class with a simple based representative.

## A winding character

Fill the boundary to obtain a torus, and pull its universal cover back to the punctured torus. The covering space is a plane with a periodic family of disjoint open disks omitted. Fix a lift $\widetilde p$ on the rim of one disk. Choose a deck translation $v$ representing one of the torus directions and let $q$ lie in the interior of the translated omitted disk.

Every commutator lifts to a loop based at $\widetilde p$, since the filled torus has abelian fundamental group. Taking the winding number of this lift about $q$ gives a well-defined integer-valued homomorphism on the commutator subgroup, by homotopy invariance and additivity of winding. All curves in the proposed generating set represent elements of the commutator subgroup because they bound an oriented subsurface.

If a class in the commutator subgroup has a simple based representative, its closed lift is a Jordan curve $J$ disjoint from $J+v$. This follows from injectivity of the projected curve away from its identified endpoints, since all pairs of translated points have the same projection. The translated curve lies in the unbounded complement of $J$. Otherwise its Jordan interior would lie inside that of $J$, which is impossible for a nonzero translation of a bounded Jordan domain, as can be seen by taking the supremum of the linear coordinate in the direction $v$. The winding number about $\widetilde p+v\in J+v$ is therefore zero. Move that test point from the translated rim into the corresponding open disk along a path staying in the omitted disk after its start. The path misses $J$, so the winding stays zero at $q$.

## A commutator detected by the character

Choose a loop $a$ whose lift joins $\widetilde p$ to $\widetilde p+v$. Let $b$ be a loop around the original removed disk with winding one there, based at $p$ by going around its boundary. The lift of $aba^{-1}b^{-1}$ first goes to $\widetilde p+v$, circles the translated disk, returns along the joining path, and circles the original disk with reversed orientation. About $q$ the joining paths cancel, the original disk contributes zero, and the translated disk contributes one. Thus the character is nonzero on the commutator subgroup. It annihilates all proposed generators there, proving that they cannot generate it.

[Source problem](https://mathoverflow.net/questions/38413)
