# Two cone-avoidance requirements can conflict

There are binary oracles $a,b_0,b_1,c_0,c_1$ and a nonempty class $X$ that is effectively closed relative to $a$ such that $c_i\nleq_T b_i\oplus a$ for both $i$, but every $y\in X$ satisfies $c_i\le_T b_i\oplus y$ for at least one $i$.

## The oracle data

Use cylinder coordinates on binary sequences, indexed by cells $k\in\mathbb N$. The oracle $a$ records bits $a(i,k,s)$. An entry of one forces cell $k$ to have value $i$ at stage $s$. The oracle $b_i$ records bits $b_i(n,p,k)$, where an entry of one marks cell $k$ as a possible witness that $c_i(n)=p$. Encode the arrays as binary oracles with any fixed computable pairing.

Maintain the following consistency rules. No cell is forced to both values. A cell marked on side $i$ cannot be forced to $1-i$. Whenever a cell is marked on both sides, all its marks give correct values for their respective target bits. These rules are closed conditions on the arrays, since any violation uses only finitely many entries. Start with no marks or forces.

We will further ensure that any incorrect mark on side $i$ has its cell forced to $i$, and that any pair of rows, one from each side, shares a cell with a correct mark from each row. Let $X$ consist of all assignments of bits to the cells that obey the forces. The first consistency rule gives nonemptiness. The forbidden finite prefixes can be enumerated relative to $a$ by listing those that contradict one of its forces, so $X$ is effectively closed relative to $a$.

## Meeting the requirements

Fix any consistent set of arrays and a finite rectangle of entries with indices below $L$ that must be preserved. For an incorrect mark, the cell has no mark on the opposite side by consistency. It also cannot be forced to $1-i$. Add a force to $i$ at a fresh stage and preserve the finitely many entries that guarantee the requirement. If the mark is absent or correct, preserve that situation instead. For two specified rows, initialize a fresh cell with no forces and put a correct mark from each row on it, then preserve the two marks and target values.

It remains to prevent a particular oracle enumeration using $b_i\oplus a$ from enumerating the graph of $c_i$. Use the fresh row $L$ on side $i$. Clear its marks on all cells below $L$, and fix a larger finite rectangle preserving this. If there is no consistent extension of that rectangle in which the test enumerates a bit for row $L$, the graph is already missed at that row. Otherwise choose a consistent extension in which the test enumerates a bit $p$ for row $L$. Preserve $a$ and all marks on side $i$, and delete all opposite-side marks outside the original rectangle. Now row $L$ on side $i$ shares no marked cell with the other side. On old cells its marks were cleared, and on fresh cells the opposite marks were deleted. Set $c_i(L)=1-p$. Consistency is preserved, and the test still enumerates $p$ since its two input oracles have stayed fixed during these changes. A sufficiently large finite rectangle preserves the witnessed test output and the conflicting target bit.

There are countably many mark requirements, row-pair requirements, and oracle enumeration procedures. Iterate the extensions through an enumeration of them, making the rectangles grow without bound. The coordinatewise limit is consistent and meets every requirement because each was secured by finitely many entries. Diagonalizing against all enumeration procedures gives $c_i\nleq_T b_i\oplus a$ for each $i$.

## Every path computes one target

From $b_i\oplus y$, search for a cell marked in row $n$ on side $i$ on which $y(k)=1-i$. Every discovered mark has its correct bit, since an incorrect mark forces $y(k)=i$. If this search succeeds in every row on one side, it computes that target. Otherwise take a row on side zero with no such cell. Every row on side one shares a correctly marked cell with that row. All such shared cells must have value zero, so the search succeeds on every row on side one. This proves that no $y\in X$ avoids both cones.

[Source problem](https://mathoverflow.net/questions/482264)
