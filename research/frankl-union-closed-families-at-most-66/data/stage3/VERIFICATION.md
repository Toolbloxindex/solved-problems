# Stage 3 verification and external-source audit (2026-12-05 UTC)

## Checked computation

- `code/stage3_layers.py` enumerates integer cells from the inequalities proved in `RESULT-63-REDUCTION.md`. `code/stage3_transfer.py` reproduces the table and deletes only a row in 00, 10 or 01 under the eligibility conditions in the proof. The source table has 22 distinct ordered cap-17 tuples and six cap-18 tuples.
- Peng’s DOI metadata gave two part checksums `bda28cbd4ddb93f00c1de37e91f4dd59` and `35b39494656c392227238e25a65d0a41` (MD5), checked on locally fetched parts 1 and 2. The deposited CNF and BLRAT for **all 28** tagged Table 1 exclusions were independently replayed by the stage-3 Python positive-hint checker; it also replayed `direct-13-a7-d4`. Raw replays are in `upstream/replay.log`. This verifies the deposited CNF/BLRAT pairs, not regeneration of the external CNFs or the other proof branches of the ≤62 result. The semantic link is Peng’s Lemma 3.3 and Proposition 8.1. The rank bounds, 12-element theorem, finite Renaud bounds and Peng’s ≤62 theorem are imported theorems; they were not independently reverified end to end.
- The stage-3 `(15,15,0,2)` refutation uses 6,033 variables and 29,194 clauses. Kissat 4.0.4: 15.57 s wall, 15.46 s user, max RSS 9,132 KiB. `drat-trim` returned `s VERIFIED` (30.31 s wall, max RSS 86,872 KiB). Converting to LRAT via `drat-trim -L` took 16.51 s wall; the separate `lrat-check` C checker returned `c VERIFIED` (1.44 s wall, max RSS 35,324 KiB). Both C sources are from the stage-1 drat-trim `master` archive; no clean upstream commit ID was recorded, so the executable and input hashes are pinned locally in `SHA256SUMS`. LRAT uses the original generated CNF. No Lean or human review of this theorem was done.
- Early four grouped jobs (55 s cap) returned SAT for `(13,18,13)` and hit limits in the other three. After deletion transfer the cap-18 witness reappeared in 1.76 s wall; the final regenerated cap-18 input was byte-identical. The exact mask witness was checked independently for union closure, frequency, ground and cardinality (`final/witness-check.log`) and separately for layers and distinct-column rank. The final cap-17 43-tuple CNF hit a 70.00 s wall limit (69.36 s user, 14,644 KiB RSS). Unfinished proofs were discarded. No time-to-completion estimate or global satisfiability conclusion follows.
- Hardware: Intel Core i5-10400. Python 3.14.4, Kissat 4.0.4, local drat-trim and lrat-check. Each solver or checker single-process and `nice -n 10`; at most four such jobs simultaneously. AI-assisted, not human-reviewed. Nothing released.

## Local replay (from the campaign root)

```sh
nice -n 10 sha256sum -c data/stage3/SHA256SUMS
nice -n 10 python3 code/stage3_transfer.py
nice -n 10 python3 code/stage3_cnf.py data/stage3/replay
stem=data/stage3/after-transfer/13-17-13
cmp data/stage3/replay/13-17-13.cnf "$stem.cnf"
nice -n 10 data/tools/drat-trim "$stem.cnf" "$stem.drat"
nice -n 10 data/stage3/lrat-check "$stem.cnf" "$stem.lrat"
nice -n 10 python3 code/witness.py data/stage3/after-transfer/13-18-13-witness.json --n 8 --m 32 --cap 18
for proof in data/stage3/upstream/*.blrat; do
    nice -n 10 python3 code/stage3_blrat.py "${proof%.blrat}.cnf" "$proof" || break
done
```

The deposited archives, copied third-party CNFs and proof files are local evidence, not intended for redistribution. The grouped and `after-transfer` directories record pilot snapshots; regenerate the final constraints in a fresh directory, not in the pilot directories.

## Novelty check

- Primary comparator: Yancheng Jason Peng, [version DOI 10.5281/zenodo.24386036](https://doi.org/10.5281/zenodo.24386036), 2026-11-20, Theorem 1.1 through 62, §§6–8 for degree-17/18 bounds and the 61-member tagged method; §9 “Limits of the method” explicitly leaves 63 (rank 13–16, avoiding cap as high as 19) unfinished. The external proof of these dependencies is not an external proof of the reduction here. The actual extensions checked here are saturation elimination at 63, the 32→31 tagged count transfer, and the last tagged certificate eliminating `(13,17,13)`.
- Two OpenAlex relevance searches for Frankl/union-closed and 63 or 64 sets had noisy totals (343/365); screened 20/15 returned records. Then arXiv export `all:"union-closed" AND (all:"63 sets" OR all:"64 sets")` returned zero, not an exhaustive search. The 14/15-ground result at [10.5281/zenodo.21920979](https://doi.org/10.5281/zenodo.21920979) imposes transitive symmetry; the criterion at [10.5281/zenodo.23273231](https://doi.org/10.5281/zenodo.23273231) imposes an intersection-closed avoiding fibre. Neither supplies the proposed rank reduction. Checked the primary December 2 Tyler B. Hughes [preprint](https://doi.org/10.5281/zenodo.24754567) for a 63/64 frontier or Peng extension: its Picard/FC threshold statements are different. No external proof of the exact rank-13/two-triple result was located, subject to these search limits. No priority across all repositories is claimed.
- Campaign history: stages 1 and 2 and `NEXT-63.md` (all internal, 2026-12-05) supply the initial staircase and the rank-15 argument using Peng. They are project contributions, not external prior art. No public project version or DOI identified. `RESULT.md` (exact frequency at 26) is independent of the stage-3 theorem and not consolidated in it.
