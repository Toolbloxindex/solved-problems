# Stage 5 verification: cap 17 at 63 members

2026-12-05 UTC. The [result](../../RESULT-63-CAP17.md) uses five deterministic, independently replayed SAT refutations. Python 3.14.4, Kissat 4.0.4 (binary DRAT), local `drat-trim` (backward checking and conversion to textual LRAT), and the stage-3 C `lrat-check` run independently on the converted files and the original formulas. The two C checkers have local executable hashes, not a pinned upstream version. Intel Core i5-10400; `nice -n 10`, at most three concurrent solver/checker/generator jobs. Timing fields are wall/user CPU in seconds; wall time is affected by host contention.

| Case | Variables | Clauses | Kissat wall/user | DRAT check+convert wall/user | LRAT replay wall/user |
|---|---:|---:|---:|---:|---:|
| Comparable, $r=0,1,3$ | 33,773 | 374,414 | 2.70 / 1.98 | 24.66 / 15.76 | 0.66 / 0.31 |
| Incomparable, $r=0$ | 28,071 | 313,065 | 7.38 / 2.52 | 11.78 / 6.75 | 0.38 / 0.27 |
| Incomparable, $r=1$ | 31,956 | 337,480 | 6.24 / 2.05 | 17.75 / 11.34 | 0.39 / 0.32 |
| Incomparable, $r=3$ | 32,738 | 356,460 | 20.34 / 10.60 | 49.88 / 34.97 | 1.07 / 0.53 |
| Incomparable, $r=4$ | 32,986 | 363,764 | 10.16 / 4.87 | 24.05 / 13.90 | 0.46 / 0.37 |

The terminal inputs, DRATs and LRATs are retained and hashed. `verify/*.convert.log` and `verify/*.lrat.log` show both checker verdicts for each leaf. `verify/regeneration.log` records byte-identical regeneration of all five CNFs and of the two earlier stage-4 rank-six CNFs and JSON sidecars after the generator change. The separate short script `code/stage5_check.py` enumerates labeled mask pairs and checks the surviving layer tuples from the saved stage-3 count list without using either projection generator.

Pilot evidence: the general partner-propagation formula did not finish at ranks seven for either cap. Its grouped cap-18 rank-eight run was interrupted before a completed timed result and is not evidence for that branch. After fixing the cap-18 coatom masks, the rank-seven `survivors/18-7-4` and rank-eight `sharp/18-8-5` trials hit 36 s and 34 s wall limits respectively. No cap-18 witness or exclusion was obtained. The pre-final cap-17 grouped incomparable trial hit its 39 s limit, then all four tuple leaves were refuted. Nonterminal formulas were removed after hashing; logs remain. Pilot snapshots are historical; the terminal replay below tests the final generator.

## Replay from the campaign root

```sh
set -e
nice -n 10 sha256sum -c data/stage5/SHA256SUMS
nice -n 10 python3 code/stage5_check.py
w=data/stage5/replay
nice -n 10 python3 code/stage5_pairs.py "$w/comparable" --rank 7 --cap 17 --rank-orbit 21 --star
cmp "$w/comparable/17-7-21.cnf" data/stage5/sharp/17-7-21.cnf
for r in 0 1 3 4; do
    nice -n 10 python3 code/stage5_pairs.py "$w/r$r" --rank 7 --cap 17 --rank-orbit 22 --star --rfix "$r"
    cmp "$w/r$r/17-7-22.cnf" "data/stage5/tuple/$r/17-7-22.cnf"
done
for a in data/stage5/sharp/17-7-21 data/stage5/tuple/{0,1,3,4}/17-7-22; do
    nice -n 10 data/tools/drat-trim "$a.cnf" "$a.drat"
    nice -n 10 data/stage3/lrat-check "$a.cnf" "$a.lrat"
done
```

## External comparison and verification limits

- Checked Yancheng Jason Peng, [*Frankl’s union-closed sets conjecture for families of at most 62 sets*](https://doi.org/10.5281/zenodo.24386036), Theorems 1.1–1.3, Lemmas 2.3/2.5 and §6, with the scope of his tagged exclusions in §8 and the explicitly unfinished 63-member problem in §9. His November 20, 2026 preprint proves dependencies, not the cap-17 exclusion at 63. Latest-version API returned HTTP 200, the same DOI and `2026-11-20T09:31:04.188598+00:00`. The earlier 51-member question is covered by this external work (Proposition 4.2 and Theorem 1.1); it is not the claim of this stage.
- The stage-5 OpenAlex query `Frankl union-closed 63 sets critical pair`, indexed from November 20, 2026, returned two unrelated records. The arXiv API query `all:"union-closed" AND (all:"63 sets" OR all:"64 sets")` returned zero (HTTP 200). Raw results in `lit/`; see stages 3–4 for broader screens. No external proof of the exact exclusion was located; this is not an exhaustive precedence search.
- Internal stages 3 and 4 (December 5, 2026) supplied the two-triple and third-avoider reductions. They are campaign contributions, not external prior art, and have no identified public project DOI. The stage-5 proof is an extension, not a new project edition or consolidation. Imported theorems and the written reduction to CNF have not been formalized end to end or human-checked; proof checker acceptance is for the emitted CNFs. OpenAI Responses API, gpt-6.2-sol high (task-specified provenance) assisted research, code, checks, and exposition. No usage telemetry; nothing published.
