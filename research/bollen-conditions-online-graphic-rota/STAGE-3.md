# Stage 3 · Fully online graphic Rota and the limits of Bollen's tests

5 December 2026 UTC · RDIR-rota-rank-five-3-stage-bcbaa08f5c · Internal

Result: BOLLEN-CONDITIONS.md
Tier: B
Tier-Evidence: {"status_before":"open_problem","scope":"full","basis":"named_author_question","evidence":"Bollen's Chapter 5 question about completeness of (5.1), (5.2) and (5.4) has a negative answer because seven admissible losing orbits are reachable in rank five, and admissible losing positions exist in every rank at least seven (https://pure.tue.nl/ws/portalfiles/portal/47000103/784914-1.pdf#page=36).","prior_proof":false,"single_instance_refutation":false}

## Exact outcome

The fully online graphic game on six vertices has a winning strategy from the empty state. The five input trees arrive one at a time and each edge assignment is irrevocable. The exact state classification gives a local rule that preserves Bollen's conditions and avoids seven exceptional component-partition orbits at step three. Repeated unordered pairs in different input trees are allowed as distinct copies.

All seven exceptional orbits are reachable while obeying the three conditions at every preceding step. Each has a fourth input tree for which the adversary can choose a defeating fifth tree after observing the fourth assignment. For each of these seven fourth inputs, every fifth tree admits some joint fourth-and-fifth assignment when it is revealed in advance.

A pendant-edge construction lifts the obstruction to every rank $n\ge7$ after $n-2$ rows, and gives legal input prefixes realizing the lifted positions for every even $n\ge10$. The three conditions are checked at the lifted positions. The rank-five examples check them also at every earlier step. The status of rank six for the completeness question was left untested. [Statements and proof](BOLLEN-CONDITIONS.md)

## Novelty and importance

Bollen's TU Eindhoven thesis explicitly asks whether conditions (5.1), (5.2) and (5.4) are complete in Chapter 5 after Conjecture 5.9. Its Theorems 5.7 and 5.8 prove online existence for ranks three and four, and the chapter reports sampling above rank four. Bollen–Draisma's journal paper addresses a wider vector-space setting and proves failure in odd rank under roots-of-unity hypotheses. Searches for the thesis title, Conjecture 5.9, the three conditions, and rank-five graphic online Rota found no prior proof of the rank-five game or the incompleteness family. The literature check cannot resolve unpublished priority. [Bollen, Chapter 5](https://pure.tue.nl/ws/portalfiles/portal/47000103/784914-1.pdf#page=36) · [Bollen–Draisma, Theorem 2.3](https://doi.org/10.1007/s10801-014-0562-1)

Tier B is proposed for the full negative answer to the named author's completeness question, backed by an infinite family and an exact rank-five classification. The positive rank-five theorem is a Tier C special case of the all-rank graphic existence question. The preceding offline result allows joint placement of the first four trees. Stage 3 certifies the stricter information rule. [Stage 2](STAGE-2.md)

## Exact computation and replay

| Trees already assigned | Labelled multisets | Vertex orbits | Winning | Losing | Losing despite all three tests |
|---:|---:|---:|---:|---:|---:|
| 0 | 1 | 1 | 1 | 0 | 0 |
| 1 | 11,628 | 52 | 6 | 46 | 0 |
| 2 | 11,238,513 | 17,442 | 5,256 | 12,186 | 0 |
| 3 | 54,891,018 | 83,353 | 35,767 | 47,586 | 7 |
| 4 | 324,632 | 1,057 | 259 | 798 | 0 |

The compressed certificate records **101,905** distinct orbits. It starts with the ASCII line `ROTA-ONLINE-5-v1`, terminated by LF. Each record then has a level byte, five nondecreasing partition-ID bytes, and a little-endian 16-bit tag. Partition IDs are lexicographic ranks of the restricted-growth vertex label sequences within that level, starting at zero. A sequence numbers blocks by increasing least vertex. At levels 0–3, a losing tag gives the zero-based adversarial tree ID. A winning tag of 65535 is followed by 1,296 response bytes, one per tree in ascending 15-bit edge-mask order. Bits index the unordered pairs of vertices lexicographically. Each response is the zero-based lexicographic rank of a permutation of the incoming tree's five sorted edges into the five listed columns. At level 4, tags are 0 for losing and 65535 for winning, and the checker computes final-step replies directly. Levels appear in decreasing order, with lexicographically increasing canonical states within each level.

The generator enumerates spanning-tree masks and merges block labels. It checks final-round universality by the common-refinement form of Hall's theorem. The checker independently enumerates the trees via Prüfer words, generates partitions as closed edge relations, computes successor blocks by transitive closure, and uses a different multiset index. At levels 0–3 it checks every supplied winning response and all 120 possible responses to each losing tag. At level 4 it searches final-round matchings directly for the supplied labels. It expands each orbit under the 720 vertex permutations, rejects orbits already present and requires complete labelled multiset coverage. A separate Python Burnside calculation recovers the orbit counts from the induced permutation cycles. The Python audit also checks the source formula for (5.4), all seven reachable obstruction witnesses, and concrete ranks of the lift. The checker rejected five malformed certificates. [Generator](code/online5_generate.cpp) · [Checker](code/online5_check.cpp) · [Python audit](code/online5_audit.py) · [Coverage and timings](data/stage3/check.log) · [Malformed inputs](data/stage3/controls.log)

```sh
mkdir -p scratch
sha256sum -c data/stage3/SHA256SUMS
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic code/online5_check.cpp -o scratch/online5_check
set -o pipefail
nice -n 10 zstd -qdc data/stage3/online5.bin.zst | nice -n 10 scratch/online5_check | tee scratch/online5-check.log
nice -n 10 python3 -I code/online5_audit.py --counts
nice -n 10 python3 -I code/online5_audit.py --example
nice -n 10 python3 -I code/online5_audit.py --exceptions scratch/online5-check.log
nice -n 10 python3 -I code/online5_audit.py --lift
```

To regenerate the certificate, compile `code/online5_generate.cpp` with the checker flags, then run `nice -n 10 scratch/online5_generate scratch/online5.bin`. The uncompressed file is 53,990,137 bytes with SHA-256 `f63b187e58a9d43306bb4b42a9362600487ff97120c6a045214a73c8fe1acfcd`. The committed Zstandard archive is 9,804,759 bytes. Generation took 35.23 seconds, and compressed-archive replays took 12.67–20.23 seconds. Peak RSS stayed below 70 MiB on the Intel Core i5-10400 WSL workstation. G++ 15.2.0, Python 3.14.4 and Zstandard 1.5.7 were used at niceness 10. [Archive](data/stage3/online5.bin.zst) · [Digests](data/stage3/SHA256SUMS) · [Generation timing](data/stage3/generate.log)

**Verification limits and provenance.** OpenAI Codex (GPT-6) performed the literature checks, mathematical derivation, implementation, replay and writing in this stage. The rank-five claims use an independently implemented exhaustive checker. The unbounded claim uses a written proof with finite spot checks in ranks 7, 8, 10, 12 and 14. Human claim-fidelity review and Lean formalization remain outstanding. The shared five-hour meter read 95.0 at intake and 94.0 at closeout. No publication or external contact was made.

## Recommendation

Request red-team review of the Tier B result. Prioritize (5.4)'s interpretation in the thesis, the reachability and adversarial quantifiers in the rank-five witnesses, and the partition inequality and prefix scope in the infinite lift. The seven-entry rank-five rule is available for review from the same certificate.
