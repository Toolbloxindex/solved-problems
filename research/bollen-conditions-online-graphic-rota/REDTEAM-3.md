# Independent red-team review of Bollen’s conditions

5 December 2026 UTC · RDIR-rota-rank-five-3-redteam-a715691979

Reviewed `BOLLEN-CONDITIONS.md` at `28f750f`, SHA-256 `022fd2b173de679311a044049d15adcb9807d84f3bf75a7b4111791a8caa565a`, verified at intake and closeout. The active Stage 3 plan identified the pivot to fully online graphic Rota. The shared first-window meter read 94.0 at both checks.

## Source fidelity and imported results

- **Game and source question.** Guus P. Bollen’s 2014 TU/e thesis, Chapter 5, printed pp. 29 and 38–39, defines irrevocable coloring of one spanning tree at a time and explicitly asks whether conditions (5.1), (5.2) and (5.4) characterize positions admitting a winning continuation. The thesis gives the existence result in ranks three and four in Theorems 5.7–5.8 and reports random checks above rank four. Theorem 5.1 requires even rank and assumes its Alon–Tarsi conjecture. The exact conclusion reviewed here is the negative answer to the explicit local completeness question following Conjecture 5.9. The existence of a strategy from the empty state is a separate question, and the rank-five theorem gives one. The larger even-rank prefixes are legal and satisfy the tests at their endpoints. Rank five is where the proof certifies the tests at every step of its exhibited prefixes. [Thesis metadata](https://research.tue.nl/en/studentTheses/on-an-online-version-of-rotas-basis-conjecture/) · [Chapter 5, pp. 29–39](https://pure.tue.nl/ws/portalfiles/portal/47000103/784914-1.pdf#page=36) · [Conjecture 5.9 and completeness question](https://pure.tue.nl/ws/portalfiles/portal/47000103/784914-1.pdf#page=45)
- **Necessary conditions.** Theorems 5.2, 5.3 and 5.5 apply to these equal-size forests with repeated edge copies allowed. For (5.1) with $i>k$, reuse one edge internal to the common refinement in each remaining input. It has only $n-i$ eligible columns and cannot recur in one column. When $i\le k$ and the refinement has at most $i$ blocks, a single tree with as few crossing edges as possible already defeats the position. For (5.2), a disconnected join gives a common cut in $n+1-k$ columns, while $n-k$ trees can each supply just one crossing edge. At $k=0$ the condition has no qualifying subset. For (5.4), repeat a tree with a spanning tree within each block of $Q$. Each column has capacity equal to the rank of the union of those block cliques after contraction. Every grouping of the cliques gives a rank upper bound. Grouping by their connected components attains the rank, including groups consisting of a singleton contracted vertex and the case with no non-singleton blocks of $Q$. Thus the min in (5.4) is exactly the claimed join defect. The source’s (5.3) and (5.5) play no role. [Thesis, pp. 32–35](https://pure.tue.nl/ws/portalfiles/portal/47000103/784914-1.pdf#page=39)
- **Last row.** Hall’s Theorem 1 applies to the five finite sets of edges joining the two components of each column, even when some sets coincide. The union for a column subset is exactly the set of input edges crossing its common-refinement blocks. Every tree has at least $b-1$ such edges for a refinement with $b$ blocks, and some tree has exactly $b-1$ by filling each block and then connecting the blocks. This gives the last-row criterion independently of the thesis’s proof of Theorem 5.6. For example, the binary partitions $01\mid23$ and $02\mid13$ have four refinement blocks, so the upper bound $i+1$ used in that source proof fails at $i=2$. The certificate replay and my solver both check the actual matchings. [Philip Hall, 1935, Theorem 1](https://deltadbu.github.io/UCAS_algorithm_course/Lectures/Hall1935.pdf#page=2) · [Thesis, Theorem 5.6](https://pure.tue.nl/ws/portalfiles/portal/47000103/784914-1.pdf#page=43)
- **Related obstruction.** Bollen and Jan Draisma’s Question 2.1 is stated for arbitrary vector-space bases. Theorem 2.3 assumes odd $n>2$ and primitive $m$-th roots of unity for every odd $m\le n$. Its proof supplies a Fourier-type basis using an odd cycle, outside the prescribed set of graphic edge vectors. It supplies neither an earlier proof of the rank-five graphic strategy nor an earlier counterexample to the three partition tests. [Journal article, §§2 and 4](https://research.tue.nl/files/3789337/44193221603893.pdf#page=2)

## Certificate and independent tests

The supplied checker verified the decompressed certificate’s complete coverage, every positive reply and every negative witness. The raw archive was 53,990,137 bytes with SHA-256 `f63b187e58a9d43306bb4b42a9362600487ff97120c6a045214a73c8fe1acfcd`. The labelled coverage test expands each sorted representative under the full vertex permutation group. Distinct canonical representatives have disjoint orbits, so complete coverage follows from covering the independent multiset count. The supplied Python audit also reproduced all orbit counts by Burnside and checked the capacity identity on all 41,209 pairs of six-vertex partitions.

I implemented a second exhaustive solve. It generates partitions by choosing blocks of vertex subsets, enumerates connected five-edge subsets of $K_6$, uses a binomial index of sorted multisets and generates legal assignments by recursive edge removal. It computes the layers before reading the certificate. Its final comparison checked all **101,905** win/loss labels individually. Every partition with $6-k$ blocks comes from a $k$-edge forest by taking a tree inside each block. Transition legality depends only on the current components, including when a pair of endpoints recurs in another input. Column and vertex permutations transport both moves and winning strategies. This covers all tuples of the claimed type, including those with no input prefix. The checked legal prefixes put each exception in the reachable set as well.

| Rows assigned | Winning orbits | Losing orbits | Losing orbits passing all three tests |
|---:|---:|---:|---:|
| 0 | 1 | 0 | 0 |
| 1 | 6 | 46 | 0 |
| 2 | 5,256 | 12,186 | 0 |
| 3 | 35,767 | 47,586 | 7 |
| 4 | 259 | 798 | 0 |

An independent Python test rebuilt the seven prefixes directly from row edges, checked all three conditions at every step and matched the resulting component masks to the supplied replay. It tried all fourth assignments and used a used-column subset matching calculation on every fifth tree. The counts of legal fourth replies were 14, 14, 14, 14, 16, 14 and 14. Each has a defeating fifth tree, and in each case all 1,296 fifth trees have some successful pair of fourth and fifth assignments. The displayed example’s refinement $0\mid1245\mid3$ after the stated fourth reply also replayed, with the explicit defeating fifth tree $\{01,03,12,14,15\}$. This tests both directions of the quantifier change.

Replay used `nice -n 10`, G++ 15.2.0, Python 3.14.4 and Zstandard 1.5.7. The supplied checker took 10.89 s, my exhaustive solve 22.31 s, and my witness/lift test 1.66 s. Each run used under 70 MiB peak RSS. [Replay log](data/redteam3/replay.log)

```sh
mkdir -p scratch/redteam-3
sha256sum -c data/stage3/SHA256SUMS
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic code/online5_check.cpp -o scratch/redteam-3/supplied-check
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic code/redteam3_game.cpp -o scratch/redteam-3/independent-game
nice -n 10 zstd -qdc data/stage3/online5.bin.zst > scratch/redteam-3/online5.bin
nice -n 10 scratch/redteam-3/supplied-check < scratch/redteam-3/online5.bin > scratch/redteam-3/supplied.log
nice -n 10 python3 -I -B code/online5_audit.py --counts
nice -n 10 scratch/redteam-3/independent-game scratch/redteam-3/online5.bin
nice -n 10 python3 -I -B code/redteam3_witnesses.py scratch/redteam-3/supplied.log
```

## Lift and boundary cases

For (5.1), an omitted leaf is a singleton of the selected columns’ meet and other leaves attach to the vertex-0 block. Selecting $j$ cyclic omitted pairs has union of size at least $j$, including $m=2$, where the two identical pairs count as two incidences at each vertex. For the discrete branch $i+j>m+3$, necessarily $i\ge4$ and $j\ge m-1$. The core meet is discrete, and even with $m=2$ the union of all but one pair contains every leaf. For (5.2), the three cases cover all possible triples. Three auxiliary columns can exist only for $m\ge3$, and each leaf is isolated in at most two of them.

For arbitrary $Q$, let $t=b(Q_0)$ count its blocks that meet the core. Collapsing the core deletes five vertices and merges exactly $t$ blocks into one, so $\rho(Q)-\rho(Q')=6-t=\rho(Q_0)$. This addresses blocks mixing core vertices and leaves and blocks containing only leaves. The principal columns already supply the capacity for $2\rho(Q_0)$. In each auxiliary column the only candidates to remain disconnected from the root after adjoining $Q'$ are entire nonroot blocks contained in the omitted pair. Any such nonempty block is contained in at most two omitted pairs. The resulting total auxiliary capacity is at least $2m-2(b(Q')-1)=2\rho(Q')$. The extended adversary trees force core edges into the principal columns and pendant edges into the auxiliary columns. Each surviving principal assignment therefore faces the original adaptive loss.

At $m=5$ the additional rows put core edges in every auxiliary column and pendant edges in every principal column. For larger odd $m$, each of the five skipped residues gives exactly one missing leaf index $2s-r$, and $j\mapsto 2j+r$ is bijective. Three initial rows and the later residues $s\ge5$ yield exactly the leaves outside each auxiliary column’s omitted pair. My test checked all partitions and column subsets at ranks 7 and 8, including 4,140 and 21,147 partitions respectively. Using a different core tree in the auxiliary columns, it verified the exact input rows and final forests at ranks 10, 12 and 16. The lower bound $n\ge7$ and the even-prefix threshold $n\ge10$ are supported as stated. Rank six remains outside these claims.

## Novelty, tier and assurance

I searched the thesis and paper titles, Conjecture 5.9, the three numbered conditions, and variants of “online graphic Rota” with “rank five”, “six vertices”, “spanning trees” and “counterexample”. The primary sources located give the adjacent claims above. Asthana and Goyal’s Conjecture 1.1 uses all trees together. Kirchweger, Scheucher and Szeider’s rank-five SAT result assumes girth at least four and also concerns the offline problem. I found no external proof of the exact results. The campaign’s own records of 5 December 2026 are credited as internal contributions. Stage 1 (`03954a6`) checks six-vertex paths with a universal final completion. Stage 2 (`c523e5a`) allows four arbitrary trees placed jointly before the fifth is revealed. Stage 3 (`28f750f`) checks irrevocable placement of each row and gives the insufficiency results. This review target is an internal first edition without a previous version DOI. [Asthana–Goyal, Conjecture 1.1 and §5](https://arxiv.org/html/2310.19242v2) · [Kirchweger–Scheucher–Szeider, §§1.2 and 5.1](https://doi.org/10.4230/LIPIcs.SAT.2022.4)

**Tier B under §2.** The named author’s completeness question is answered in full, with seven inequivalent reachable counterexamples and a family across infinitely many ranks. The positive rank-five existence result alone is a Tier C special case of the all-rank graphic existence question. Keep the Stage 3 Tier B recommendation for the combined result and frame it around the explicit completeness question. When referring to Conjecture 5.9, describe the failure of its local extension rule. The witnesses start from a specified admissible history, so a winning strategy can avoid them.

Assurance is `exact_computation` for the rank-five claims and `written_reviewed` for the all-rank lift with exact finite spot checks. The review was performed in a separate session by OpenAI Codex (GPT-6), which checked the literature and reductions, wrote independent test code and ran the replays. The original Stage 3 note also credits OpenAI Codex. The results are machine-reviewed only. Human claim-fidelity review, Lean verification and a formally verified checker remain outstanding. Searches provide limited public priority evidence. The review was local.

Tier: B

Tier-Evidence: {"status_before":"open_problem","scope":"full","basis":"named_author_question","evidence":"Bollen’s 2014 thesis, Chapter 5 p. 38, asks whether (5.1), (5.2) and (5.4) characterize success, and the result gives seven reachable adaptive losses at rank five despite a winning empty state and admissible losses in every rank at least seven, with legal prefix realizations at even ranks at least ten (https://pure.tue.nl/ws/portalfiles/portal/47000103/784914-1.pdf#page=45).","prior_proof":false,"single_instance_refutation":false}

Verdict: NO GAP
