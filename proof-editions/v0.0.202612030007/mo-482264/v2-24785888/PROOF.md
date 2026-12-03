# A counterexample to avoiding two Turing cones with different auxiliary oracles

## Source and exact scope

[The MathOverflow problem (2024)](https://mathoverflow.net/questions/482264) asks whether a nonempty effectively closed class relative to $a$ always has a member simultaneously avoiding the cones specified by $b_0,c_0$ and $b_1,c_1$. Oracles are infinite binary sequences. The join interleaves its first sequence at even positions and its second at odd positions. A predicate is enumerable relative to an oracle if positive instances are witnessed by a computable Boolean test with some finite oracle prefix and some natural stage. For a binary sequence, Turing reducibility is relative enumerability of its graph. Effective closedness relative to $a$ means avoiding all forbidden prefixes in a set enumerable relative to $a$.

**Counterexample.** There exist oracles $a,b_0,b_1,c_0,c_1$ and a nonempty class $X$ effectively closed relative to $a$ such that $c_i\nleq_T b_i\oplus a$ for both $i\in\{0,1\}$, yet every $y\in X$ satisfies $c_i\le_T b_i\oplus y$ for at least one $i$.

## Proof

### The arrays

Encode an array $a(i,k,s)$ of force bits into $a$ by a fixed computable tuple code. A value one forces cell $k$ to have value $i$ at stage $s$. Likewise encode an array $b_i(n,p,k)$ of marks into each $b_i$: a value one makes cell $k$ a candidate for witnessing $c_i(n)=p$. Keep three consistency conditions. A cell cannot be forced to two values. A cell marked on side $i$ cannot be forced to $1-i$. Whenever a cell is marked on both sides, all its marks give correct values for their respective target bits. There is a consistent initial assignment with no marks or forces. All three conditions persist under limits of assignments whose entries stabilize, since each violation uses only finitely many entries.

We will ensure that every incorrect mark on side $i$ has a force of value $i$, and that any pair of rows, one from each side, shares a cell having a correct mark from each row. Let $X$ be the assignments to the cells that obey all forces. There is at least one, since the forces cannot conflict. A forbidden prefix is one that at some position $k$ conflicts with $a(i,k,s)=1$ for some $i,s$. Testing a proposed $i,k,s$ against a sufficiently long prefix of $a$ and the supplied string is a computable Boolean test. This gives effective closedness relative to $a$.

### Securing each requirement by a finite agreement

Starting with a consistent assignment, suppose the entries in the rectangle with all natural indices below $L$ must be preserved. For a specified mark, if it is absent or correct we can preserve that fact by enlarging the rectangle. If it is incorrect, the cell has no mark on the opposite side by consistency. It cannot be forced to $1-i$. Add a force of value $i$ at a stage at least $L$ and preserve the entries witnessing the correction. For a specified pair of rows, take a fresh cell $k\ge L$, clear all its existing marks and forces, then put a correct mark from each row on it. The cell now witnesses the sharing requirement without altering the preserved rectangle.

For diagonalization, fix a computable test and a side $i$. Use the fresh row $n=L$ and clear its marks on all cells below $L$. Preserve this by requiring agreement on the enlarged rectangle of indices below $L+1$. If no consistent assignment agreeing on that rectangle makes the test accept any bit at row $L$ with oracle $b_i\oplus a$, then the test cannot enumerate the graph of $c_i$. Otherwise take a consistent assignment in which a bit $p$ at row $L$ is accepted. Keep both $a$ and all marks on side $i$. On the opposite side delete every mark outside the original rectangle. Row $L$ on side $i$ now shares no marked cell with the opposite side: it has no marks on the cells below $L$, and all opposite marks with cell index at least $L$ have been deleted. Set $c_i(L)=1-p$. This change respects consistency and the originally fixed entries, and leaves the test unchanged because its two oracle inputs were kept. The accepted test uses only finitely many oracle entries, so a larger rectangle secures both its acceptance and the disagreement about $c_i(L)$.

There are countably many mark, sharing, and test requirements. The tests are countable because every computable Boolean test has a finite program code. Enumerate the requirements, extending to a strictly larger rectangle at each step as above. Each entry is eventually fixed, giving a consistent limit that meets every requirement. In particular no computable test enumerates the graph of $c_i$ relative to $b_i\oplus a$ on either side.

### Every path supplies one reduction

For $y\in X$, on side $i$ look for a mark $b_i(n,p,k)=1$ with $y(k)=1-i$. Such a mark gives the correct $p$, since an incorrect mark would force $y(k)=i$. If a witness exists in every row, then the graph of $c_i$ is enumerable relative to $b_i\oplus y$: take $k$ as the test stage and check the mark and the cell value in a sufficiently long prefix of the join. If every row has a witness on side zero, this proves the required reduction there. Otherwise take a row on side zero with no witness. Each row on side one shares a correctly marked cell with that row. Any such cell has $y(k)=0$, since $y(k)=1$ would witness the row on side zero. It is therefore a witness on side one. This proves the reduction there and completes the counterexample.

## Lean statements

`OMA.S_mo_482264.main` states simultaneous avoidance. `ConeGrid.configured` constructs the arrays, `ConeGrid.paths_relative` proves effective closedness, and `ConeGrid.either_total` finds a side with a witness in every row. `OMA.disproof` combines these facts with the two failures of relative reducibility. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030014/results/mo-482264/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030014/results/mo-482264/proof.lean)
