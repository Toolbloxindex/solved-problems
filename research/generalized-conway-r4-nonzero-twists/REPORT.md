# Stage 1 · A finite smooth slice obstruction for generalized Conway knots

Research probe RDIR-slice-ribbon-targeted-1-stage-0c3df76688, 2026-12-05 UTC. The calculations and write-up were produced by OpenAI Codex (GPT-6). The result is computer-assisted and machine-reviewed. The topology, diagram transcription and reducer await expert review.

## 1. Literature and crosswalk

The smooth slice–ribbon conjecture remains open. Dunfield–Gong v1 classified smooth sliceness for all but 11,383 of 352,152,252 nontrivial prime knots through 19 crossings. The 11,679 rows in their frontier file include 296 whose smooth non-sliceness was already known. The joined updates are 29 smooth non-slice verdicts from Sano, two P2 census identifications with Golla–Pinzón-Caicedo's existing theorem, and Oliveira-Smith's smooth slice result for `18nh_00000601`. Its ordinary ribbon status remains open. The 32 updates leave 11,351 smooth statuses unresolved by this crosswalk. Excluding the further provisional non-slice claim for `17nh_0010647` gives 11,350 working entries, including 11,326 whose archived ribbon field was also open. [Literature](LITERATURE.md) · [Crosswalk](data/frontier-crosswalk.csv)

The mutation join covers all 204 originally smooth-unknown entries through 16 crossings, of which 203 remain open here. The up-to-mirror classes supply at least one known ribbon comparison knot to 111 of the 203 and a known non-slice comparison knot to four. For example, `13n65` shares a class with the ribbon knot `13n71`, and `16n68278` with the ribbon knot `16n67523`. Mutant status gives a controlled comparison. Sano's theorem and Piccirillo's result exhibit changes of smooth sliceness in a mutation class. The join uses a key without the optional initial `K`, keeping the original archive labels in the output. [Mutation join](data/mutation-join.csv) · [Source hashes and counts](data/source-audit.json)

## 2. Exact rung and evidence for novelty

**Finite result.** For every integer n with 4 ≤ n ≤ 12, the generalized Conway knot C₃,ₙ in Golla–Pinzón-Caicedo, Figure 2, does not bound a smooth disk in the standard four-ball. Thus these nine knots are smoothly non-slice and non-ribbon. Their smooth concordance orders and the infinite set of twists outside the tested interval remain open here. [Family definition and Conjecture 1.4](https://arxiv.org/html/2609.22378v1)

Sano already proves this obstruction for C₃,₁, C₃,₂, C₃,₃ and C₄,₁. The stage fixes the first parameter at 3 and tests the next nine positive twists. It uses the P2 Figure 2 construction with lower boxes (4, −3, −4, 3) and upper box 2n signed half-twists. Both archive and generated diagrams are retained. The known family controls have previous meridian-preserving marked-complement identifications, replayed here. [Sano v1, Theorem 3](https://arxiv.org/html/2612.02249v1) · [Input diagrams](data/diagrams.json) · [P2 marked-complement replay](data/p2-conway-replay.log)

An independent integer Kauffman-bracket calculation gives ordinary Jones breadths 20, 22, …, 36 for the nine targets. The checker adds a factor −A² − A⁻² for each final circle and removes the extra scalar breadth of 4 before converting from A to the Jones variable. The standard breadth bound follows from the all-A and all-B state circle counts sₐ + sᵦ ≤ c + 2 for a connected c-crossing diagram. This gives minimum crossing number at least the breadth, certifies that these targets lie outside the through-19 census, and distinguishes them up to mirroring. The source checks found no prior smooth verdict on these explicit parameters. [Bracket code](code/jones_span.py) · [Exact bracket data](data/jones-breadth.json) · [Novelty search](LITERATURE.md)

## 3. Prototype and reproduction

Use V = Kh(K; F) with Sano's bidegrees. Set e₁ = e from V(0, −1) to V(−2, 3), e₂ = e from V(2, −3) to V(0, 1), and x from V(0, −1) to V(0, 1). Corollary 6.7 requires r(K) = dim((x ker e₁ + im e₂)/im e₂) ≥ 1 when K is smoothly slice. For each of the nine targets the dimensions in the order V(0, −1), V(2, −3), V(0, 1), V(−2, 3) are (3, 10, 14, 6), and e₁ has rank 3. Hence ker e₁ = 0 and r = 0. The block-rank calculation of Proposition 6.9 independently checks the rank arithmetic. [Sano v1, §6.2](https://arxiv.org/html/2612.02249v1) · [Action matrices over F₃](data/family-f3.jsonl) · [Action matrices over F₅](data/family-f5-reverse.jsonl)

The reducer implements Sano's Algorithm 6.1 on top of YUI's Bar–Natan category. It cuts the diagram at a basepoint edge, attaches crossings in an order chosen to minimize the open boundary, and constructs the signed reverse saddle χ for each crossing. On each open strand it accumulates ξ along the oriented path. It updates u by the ordered cross terms in (6.1). For each delooping or invertible cancellation it replaces operators by pφi, using the corresponding cups and caps or the Schur-complement inclusion and projection. Closing the cut turns u into e. After reduction over a field the differential vanishes. The reducer checks the bidegrees and emits the complete entries of the three relevant maps. [Prototype](code/sano_reducer.rs) · [Sano v1, Algorithm 6.1 and Proposition 6.2](https://arxiv.org/html/2612.02249v1)

The plain P2 control replay matches all 15 invariant records and recovers 11 obstruction positives. The marked-complement check reproduces all nine stored matches, including C₂,₄ with `17nh_0004389` and C₂,₅ with `19nh_000007003`. These apply an existing theorem. Our local reducer recovers r = 0 on the four published generalized Conway controls and r = 1 on `11n_34` and on the ribbon control `11n_42` over F₃. The latter pair tests opposite known smooth verdicts with the same inconclusive value of r. YUI’s original direct cube of resolutions separately reproduced the dimensions and all three ranks for both 11-crossing controls. The wider archive pilot reproduced 10 of Sano’s Table 3 entries before it was ended in favor of the targeted run. Their costs reached 69.78 CPU seconds on a 17-crossing diagram, illustrating why crossing count alone is a poor runtime proxy for unrelated knots. [P2 non-slice controls](data/p2-controls-replay.log) · [P2 family mappings](data/p2-conway-replay.log) · [Raw-cube controls](data/raw-controls-f3.jsonl) · [Archive pilot](data/sano-archive-f3-pilot.jsonl)

## 4. Feasibility

The F₃ target run took 0.85–22.45 CPU seconds per knot, from the 22-crossing input diagram at n = 4 to the 38-crossing diagram at n = 12. The four published family diagram controls used 0.09–0.42 CPU seconds each. Per-case CPU, wall time and peak RSS are recorded alongside the matrices. Measurements used a single reducer process at `nice -n 10`, Rust 1.96.0 and YUI commit `5fa6f2765db65763297a3497c6e5a03d07cf50fd`. The host exposed 12 logical CPUs on an Intel i5-10400 and 25.4 GiB total Linux memory. An active factory scheduler shared the host. The measurement loop checks the campaign and meter every second and pauses an active computation below 6 GiB available memory. [F₃ measurements](data/family-f3.jsonl) · [F₅ measurements](data/family-f5-reverse.jsonl)

| Target run | CPU sum | CPU range per knot | Peak RSS |
|---|---:|---:|---:|
| F₃, default crossing-order ties | 70.54 s | 0.85–22.45 s | 25.6 MiB |
| F₅, reversed crossing-order ties | 94.54 s | 1.50–23.88 s | 32.7 MiB |

Available memory stayed above 18.5 GiB in the sampled family runs. Fitting a power law in n between the two endpoints gives exponents 2.98 and 2.52 for these two runs. The fit projects about **5.3 core-minutes** for n = 13–16 and **15.5 core-minutes** for n = 13–20, with both field and ordering choices. The ideal six-worker elapsed-time floors are 53 s and 155 s. Scheduling imbalance and shared load add to these floors. These are local extrapolations for this family and diagram construction. [Computed summaries and projection](data/verification.json)

## 5. Gate recommendation

**CONTINUE.** Advance on the r = 3 twist family. The finite computation gives nine smooth non-slice verdicts and isolates one mechanism across the whole tested window, the injectivity of e from V(0, −1) to V(−2, 3). The next mathematical rung is to prove that injectivity persists for the rest of the positive twists. Fix the outside tangle and compute the normalized two-strand twisting complex with its two boundary ξ operators and u. Seek a comparison of the last portion of the complex under adding two crossings, then check it after gluing the fixed tangle in the four relevant quantum and homological degrees. Ordinary Khovanov stability alone supplies no statement about those induced operators. A verified comparison would convert the measured rank plateau into a family statement. The finite result is Tier C on §2's finite/special-case criterion. The harder infinite-order question in Conjecture 1.4 remains a separate objective.

## 6. Verification and replay

An input hash and primes, ordering, dimensions, all entries, three ranks and r(K) are retained for every completed run. The rank checker uses both the block formula and a row-reduced basis of ker e₁. A separate calculation gives an explicit nonzero 3-by-3 minor of e₁ for each target in each field. Anyone can check the certificates without Rust. To recompute their action matrices, the Rust extension and pinned YUI snapshot replay the diagram-to-complex step. F₅ reverses the order of width-score ties to change the reduction sequence. The two field computations share the diagram transcription and YUI's underlying cobordism implementation. A stronger standalone checker would store the intermediate sparse cobordism matrices, the list of pivots and before/after hashes, and check the cup/cap identities and each pφi update in a separate implementation. Lean could verify the finite `Matrix` rank statements first. A full formal topology verification needs the Khovanov cobordism construction and Sano's sliceness theorem.

```bash
nice -n 10 /usr/bin/python3 -I -B code/verify_family.py
nice -n 10 /usr/bin/python3 -I -B code/compute.py --verify --output data/raw-controls-f3.jsonl
nice -n 10 /usr/bin/python3 -I -B code/compute.py --verify --output data/sano-archive-f3-pilot.jsonl
mkdir -p .scratch
nice -n 10 /usr/bin/python3 -I -B code/jones_span.py > .scratch/jones-replay.json
cmp .scratch/jones-replay.json data/jones-breadth.json
nice -n 10 /usr/bin/python3 -I -B code/replay_p2.py
nice -n 10 /usr/bin/python3 -I -B ../p2-slice-ribbon/code/conway.py ../p2-slice-ribbon/data/conway-crosswalk.json --verify
```

For a fresh backend build, use `bash code/build_backend.sh` with Rust 1.96.0. It uses the hash-pinned YUI source archive, with the P2 cache or the upstream archive as its source. The build uses Cargo's pinned lock file and the toolchain local to this campaign if available. The [source audit](data/source-audit.json) binds the two Dunfield–Gong CSV files and the mutation SQLite database used to regenerate the join. The database is the upstream archive at commit `95ce43be4b7b30d82036a4219aac7d0529d68cae`. [Pinned mutation archive](https://github.com/Shakugannotorch/knot_mutations/blob/95ce43be4b7b30d82036a4219aac7d0529d68cae/data/mutation_classes_3-16c.sqlite.tar.bz2) · [Pinned YUI source](https://github.com/taketo1024/yui/tree/5fa6f2765db65763297a3497c6e5a03d07cf50fd)

To regenerate the two family certificate sets on an active campaign, run the following. They create fresh outputs. The shared meter cap is measured from each invocation unless the operator supplies the original baseline and deadline explicitly.

```bash
nice -n 10 /usr/bin/python3 -I -B code/compute.py --field 3 \
  --role target --role sano_family_control --role known_non_slice_obstruction_miss \
  --role ribbon_control --output .scratch/family-replay-f3.jsonl
nice -n 10 /usr/bin/python3 -I -B code/compute.py --field 5 --reverse-ties \
  --role target --role sano_family_control --role known_non_slice_obstruction_miss \
  --role ribbon_control --output .scratch/family-replay-f5.jsonl
```
