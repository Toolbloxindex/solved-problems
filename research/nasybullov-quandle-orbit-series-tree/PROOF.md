# Proof of orbit series tree recognition through order 15

A finite quandle in the trivializing class is recognizable by its orbit series tree through order 15 exactly when it is a trivial quandle or one of the two-orbit cyclic quandles $T_{m,n}$. Recognition is among all quandles in the trivializing class.

For a finite quandle in the trivializing class, each leaf of the orbit series tree represents one element. If two quandles in this class have the same tree, their orders agree.

Li, Nasybullov, and Yan prove the recognition classification for tree height at most two. The remaining trees have at least one root orbit that splits into nonsingleton orbits when regarded as a quandle in its own right. Each root branch is level-regular, so we describe it by its branching tuple. The product of its entries is the orbit size. We enumerate these tuples from the partitions of the order, requiring every prime in a later entry to divide the preceding entry.

The inner group is nilpotent. If the inner group of a root orbit has order divisible by a prime $p$, then another root orbit has size divisible by $p$. This follows by considering the normal Sylow $p$-subgroup and the conjugacy of its projected translations. A second obstruction excludes the case where the only deep branch has two blocks of equal size greater than two. The two block cycles have disjoint supports. A translation exchanging the blocks must commute with its conjugate by a block cycle, forcing both cycles to have order at most two. These obstructions exclude 163 of the 438 candidate trees through order 15. For each of the other 275 trees, two checked operation tables establish nonrecognition.

The paper also constructs two nonisomorphic realizations for each tree with a branch consisting of $r$ stars of size $m$, a separate star of size $s$, and any additional stars or singleton children, when $r,m,s\ge2$ and $m$ divides both $r$ and $s$. The construction cycles the $r$ blocks of the distinguished branch. Adding a one-step fiber shift at the wrap changes the maximum order of a translation on that branch from $r$ to $rm$, which distinguishes the two realizations.

The paper gives both obstruction proofs, the cyclic construction, and the finite certificate and replay instructions.

The unrestricted conjecture remains open. See [Conjecture 1, Theorem 4, and Section 6 of Li, Nasybullov, and Yan](https://arxiv.org/abs/2612.03141v1), and [Donahue's order-six example, Proposition 4.2](https://raw.githubusercontent.com/0thernes/0thernes-research-archive/4e9b70b9af13d60c9f281c3d3c33bf11e5984203/papers/0TH-2026-032_quandle-orbit-conduit-frontier/Donahue_2026_Quandle_Orbit_Conduit_Frontier.pdf#page=6).
