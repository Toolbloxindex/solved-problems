# Stage 4 verification, 2026-12-05 UTC

## Evidence

- Python 3.14.4; Intel Core i5-10400. Kissat 4.0.4 produced textual DRAT; the campaign’s `drat-trim` checked it and separately converted it into textual LRAT. The C `lrat-check` from stage 3 independently replayed the converted proofs against the same original formulas. No upstream commit ID for the two checkers is claimed; executable hashes are in `SHA256SUMS`. Solver/checker invocations used `nice -n 10` and at most five simultaneous computation processes. Wall times include substantial contention; measured CPU times are the better comparison.

| $(b,k)$ | Vars | Clauses | Tuples | Kissat wall / user (s) | DRAT check wall / user (s) | LRAT check wall / user (s) |
|---|---:|---:|---:|---:|---:|---:|
| $(17,6)$ | 11,765 | 149,315 | 43 | 14.74 / 2.07 | 27.72 / 6.38 | 0.41 / 0.21 |
| $(18,6)$ | 11,843 | 149,782 | 44 | 3.59 / 0.82 | 24.79 / 4.37 | 0.18 / 0.13 |

- Byte-for-byte regeneration of both CNFs and metadata from the final generator: `regeneration.log`. `witness-and-tuples.log` independently checks normalization of the stage-3 cap-18 mask family, closure, layer counts, rank and the elementary violation (a $p$-row on mask 2 omits columns 2 and 3, each of degree 18, whereas $15=|Q_{10}|>2$). It also confirms the equality of the recomputed count lists and the final stage-3 lists; earlier grouped/after-transfer snapshots for cap 17 are not the final list. The pinned baseline, cuts-only, and shadow models gave SAT, UNSAT, UNSAT. The pinned cuts-only DRAT had a unit refutation, also checked; the closed $H$ witness itself is checked directly rather than merely relying on SAT status.
- Three higher-rank pairs $(17,7),(18,7),(18,8)$ all hit a 35 s wall limit in `shadow` mode, with 5.85–7.99 s user CPU. All also hit a 45 s wall limit (11.80–15.56 s user CPU) in `coupled` mode: this variant uses the same shadows and multiplicities to bound ordinary degrees simultaneously in $\mathcal F_{-t}$ and $\mathcal F_{-p}$ by $b$. Formulas for these pilots are deterministically regenerable using `--rank`, `--cap`, and `--mode`; their logs/configuration are retained. No higher-rank UNSAT or SAT conclusion follows.
- The proof of soundness from actual families to the CNFs is written, not formalized or independently reviewed. The global result also imports Peng’s theorems and the stage-3 reduction; stage 4 did not independently replay those dependencies end to end. The independent certificate checks certify the emitted CNFs, not those mathematical implications. Claim status: machine-reviewed only; no human review.

## Reproduce from the campaign root

```sh
nice -n 10 sha256sum -c data/stage4/SHA256SUMS
nice -n 10 python3 code/stage4_check.py
for b in 17 18; do
    a=data/stage4/trials/$b-6-shadow
    r=data/stage4/replay/$b-6-shadow
    nice -n 10 python3 code/stage4_shadow.py "$r" --rank 6 --cap "$b" --mode shadow
    cmp "$r.cnf" "$a.cnf" && cmp "$r.json" "$a.json" || break
    nice -n 10 data/tools/drat-trim "$r.cnf" "$a.drat" || break
    nice -n 10 data/stage3/lrat-check "$r.cnf" "$a.lrat" || break
done
```

## External comparison

- Checked the deposited text of Yancheng Jason Peng, [version DOI 10.5281/zenodo.24386036](https://doi.org/10.5281/zenodo.24386036), §9, which explicitly leaves 63 unfinished, and §§6 and 8: they give the small-rank **upper** bounds and 61-member tagged method, not the rank-six exclusion for third avoiding families of a 63-member counterexample. Zenodo’s latest-version endpoint returned the same DOI (HTTP 200; updated 2026-11-20 09:31 UTC). Its proof of dependencies is not an exact prior proof of the present claim.
- A stage-4 OpenAlex search for Frankl/union-closed and “63 sets” and “64 sets” with publication date from November 20 returned no records; a stage-4 arXiv API repeat timed out. The stage-3 search has broader coverage, including two OpenAlex screens and an arXiv query (see `data/stage3/VERIFICATION.md`). No external proof of the stated lower rank bound was located. This is not an exhaustive precedence search.
- Credits: stages 1–3, all dated December 5, 2026, are internal campaign contributions. No previous project DOI was found or used. OpenAI Responses API, gpt-6.2-sol high (task-specified provenance), assisted proof, code, experiments and writing; API spend not exposed. Nothing published.
