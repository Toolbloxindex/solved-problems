# A computer-verified online basis strategy in dimension five over F₂

5 December 2026 UTC · Internal first edition

**Theorem 1.** There is a deterministic algorithm for rearranging five bases of $V=\mathbf F_2^5$ that arrive sequentially. On receiving a basis, the algorithm assigns its five vectors to the five columns irrevocably, using the current and earlier bases only. After all five assignments every column is a basis. Occurrences in different rows have separate labels. Inputs may repeat a basis or a vector used in an earlier row.

**Corollary 2.** Let $B_1,\ldots,B_5$ be pairwise disjoint bases of a rank-five binary matroid. Their union partitions into five bases, each meeting every $B_i$ exactly once. The partition can be built online if, at each arrival, the algorithm may test independence among elements revealed so far and is promised that the matroid is binary.

To see this, order $B_1=(b_1,\ldots,b_5)$ and give it the standard coordinates in $V$. In any binary representation normalized on this first basis, the $j$-th coordinate of a later element $x$ is one exactly when $(B_1\setminus\{b_j\})\cup\{x\}$ is independent. These sets use only the first and current rows. The derived coordinate vectors therefore give one consistent representation for all arrivals. Apply Theorem 1 and transport its assignments to the original elements. The row assignments use each labelled occurrence once, including distinct parallel elements.

## The finite game

At level $k$ keep the five column spans $U_1,\ldots,U_5$, each of dimension $k$. For an incoming basis $\{v_1,\ldots,v_5\}$ an assignment $\pi\in S_5$ is legal when $v_{\pi(i)}\notin U_i$ for all $i$. The successor consists of the spans $U_i+\langle v_{\pi(i)}\rangle$. All dependence decisions and subsequent transitions use these spans alone. A dependent column can never recover by later insertion.

The all-$V$ state at level five is winning. A state at any earlier level is winning exactly when every basis has at least one legal assignment to a winning successor. Induction on the remaining rounds proves the equivalence. Choosing the first such permutation in a fixed order gives a deterministic online algorithm. The winning status is preserved by a common $\mathrm{GL}(5,2)$ transformation and by any column reordering, because these operations biject the future inputs and assignments. This is the subspace formulation of Bollen and Draisma's Question 2.1 and §2. [Bollen and Draisma, *An online version of Rota's basis conjecture*, J. Algebraic Combin. 41 (2015), 1001–1012](https://doi.org/10.1007/s10801-014-0562-1)

At level four each span has a unique nonzero normal under the binary coordinate pairing. If the normals are independent, their evaluation on any fifth basis is an invertible $5\times5$ matrix. Some permutation term in its determinant is nonzero and assigns every basis vector outside its matched hyperplane. If the normals are dependent, their five hyperplanes share a nonzero vector, and any basis containing that vector defeats the position. This is the rank-five instance of Bollen's Theorem 4.2. The independent replay also checks the last row directly over all 83,328 possible basis inputs at its one winning representative. [Bollen, *On an online version of Rota's basis conjecture*, Theorem 4.2](https://pure.tue.nl/ws/portalfiles/portal/47000103/784914-1.pdf#page=24)

## Exact classification and certificate

The following counts include all multisets of five subspaces of the indicated dimension, whether or not a legal input history reaches them. The 813 records cover levels 0 through 4.

| Rows assigned | Column-span orbits | Winning | Losing |
| ---: | ---: | ---: | ---: |
| 0 | 1 | 1 | 0 |
| 1 | 16 | 1 | 15 |
| 2 | 390 | 93 | 297 |
| 3 | 390 | 85 | 305 |
| 4 | 16 | 1 | 15 |

The [certificate](data/stage7/game.tsv) starts with `ROTA-BINARY5-v2`. Each subsequent line has three nonnegative integers. The first is the level, in descending order. The second encodes the five subspace IDs of the least ordered representative in base 155, with the first column as the most significant digit. A binary vector is numbered by its five coordinate bits and a subspace by its 32-bit membership mask, including zero. Subspace IDs are zero-based in increasing unsigned mask order within each dimension. The third integer is 1 for winning. It is 0 for losing at level four. At lower levels a losing tag encodes one defeating basis in base 32, with its vectors in increasing order and the smallest as the most significant digit. Within a level, the second integers strictly increase.

The main checker reconstructs the subspaces by extending each point set $U$ by $U+v$ for each $v\notin U$. It generates the 83,328 five-element bases by extending independent prefixes in increasing vector order. To index ordered states, send the first subspace to the coordinate subspace and take the least possible next subspace under the stabilizer of the current prefix. Repeating this procedure gives the least ordered tuple in each orbit. At each step, the chosen transport changes the suffix while fixing the normalized prefix. The complete first stabilizer is enumerated by taking every ordered basis of the coordinate subspace and extending it to a basis of $V$ to give the images of the coordinate vectors. At each child the checker filters to the subgroup fixing the new subspace. This reconstructs the full ordered orbit tree. The orbit mass of each ordered leaf is the group order divided by its stabilizer order. The checker then identifies ordered orbits connected by adjacent column swaps, which generate all column reorderings and commute with the linear actions. This gives exactly one record per orbit. Summing the ordered masses in a column-permutation class and dividing by the number of distinct orderings of a multiset gives its labelled mass. In each dimension these masses sum to the multiset count.

At each purported winning state the checker tries all incoming bases and requires some legal assignment to a state already checked as winning. At each purported losing state below level four it checks that the supplied basis defeats all 120 assignments. At level four it checks independence of the normals. The all-zero tuple, representing the empty position, is the unique level-zero record and is winning. The certificate stores labels and negative witnesses. A positive reply is reconstructed by testing permutations when needed.

A separate Burnside count enumerates the 27 matrix conjugacy classes in $\mathrm{GL}(5,2)$. Conjugation is generated by a cyclic coordinate shift and the elementary transvection adding coordinate 1 to coordinate 0, with coordinates numbered from zero. The conjugates of the transvection by the shift give elementary transvections along a directed five-cycle. Commutators along simple directed paths give all off-diagonal elementary transvections, and these generate the group by elimination over $\mathbf F_2$. For induced subspace cycles of lengths $d$, the fixed multisets are counted by the coefficient of $z^5$ in $\prod_d(1-z^d)^{-1}$. Duality gives the same counts at dimensions $k$ and $5-k$. [Burnside check](data/stage7/burnside.log)

## Replay and scope

From the campaign directory:

```sh
sha256sum -c data/stage7/SHA256SUMS
mkdir -p scratch/stage7
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic code/binary5_game.cpp -o scratch/stage7/binary5_game
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic code/binary5_burnside.cpp -o scratch/stage7/binary5_burnside
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic code/binary5_replay.cpp -o scratch/stage7/binary5_replay
nice -n 10 scratch/stage7/binary5_game --check data/stage7/game.tsv
nice -n 10 scratch/stage7/binary5_burnside
nice -n 10 scratch/stage7/binary5_replay data/stage7/game.tsv
```

The second implementation builds subspaces as the sets of subset XORs of independent input lists. It expands the winning representatives under the same two generating linear maps, marks labelled multisets by a binomial index of their sorted ID lists, and then checks assignments by recursive removal of used row entries with direct lookup of the successor multiset. The proof of positivity uses only the closure of these marked sets under the group and the validated replies. That replay also tests each supplied losing witness against the marked next layer. The main checker supplies the complete coverage argument for the losing representatives. [Main replay](data/stage7/replay.log) · [Second replay](data/stage7/independent-replay.log)

Bollen and Draisma's Theorem 2.3 excludes online success in odd dimension when the field contains the specified odd-order roots of unity. The condition holds in dimension five over $\mathbf F_{16}$, whose multiplicative group has order 15, and the present theorem gives the positive answer over $\mathbf F_2$. Their Theorem 2.2 uses a nonzero Latin-square parity difference in the field. At odd order the two parities are paired by a row swap. The result here leaves other ranks, general rank-five matroids and the rank-five game over other fields outside its scope. The oracle formulation in Corollary 2 uses the binary promise to reconstruct coordinates. Bollen and Draisma discuss the oracle protocol for unrestricted matroids in §5. [Bollen–Draisma, Question 2.1 and Theorems 2.2–2.3](https://arxiv.org/pdf/1312.5953v3#page=2)

**Verification and credits.** Exact finite computation and written reductions, machine-reviewed only. OpenAI Codex (GPT-6) developed and ran the checkers, reviewed the literature and wrote this account. The separate replay implementation was written in the same session. Human expert review, Lean formalization and formal verification of the checkers remain outstanding. This result uses the campaign's own finite-game approach from Tomás Correia's 5 December 2026 graphic result. The earlier paper's counterexamples to Bollen's three graphic tests and its higher-rank construction remain separate claims. [Correia, version DOI 10.5281/zenodo.24862039](https://doi.org/10.5281/zenodo.24862039)
