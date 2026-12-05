# Stage-1 evidence and replay

Run from campaign root with GCC 15.2.0-compatible C++17, Bash, GNU time and Python 3 (captured with Python 3.14.4). Use an active PLAN and at least 6 GiB available for the benchmark. `data/local.txt` lists exact representatives, every element of each representative (historical field label `generatorset`), their `Z`, `C`, `N` orders, and resulting principal-component projective simple dimensions. `K` is the order of `C/Z` and `Out` is the order of `N/(P C)`. `data/timing.tsv` columns are `q`, wall seconds, user seconds, system seconds, maximum RSS KiB. Time is not a deterministic checksum target. At each step of the Sylow construction any proper 2-subgroup is strictly contained in its normalizer in some Sylow, guaranteeing a coset of order 2 to enlarge by; choose the first in enumeration order. Every 2-subgroup is conjugate into the constructed Sylow. The exact output thus traverses a complete set of subgroup classes, not just positive weights.

First verify the frozen evidence, then replay:

```sh
sha256sum -c data/SHA256SUMS
bash code/run_local.sh   # rewrites local.txt and timing.tsv
nice -n 10 python3 code/check_v4.py | diff - data/check-v4.txt
nice -n 10 python3 code/check_matching.py | diff - data/matching.txt
```

`brauer.tsv` manually transcribes the four published Block 1 rows, not an independent global calculation. Further details on source data and limits in LITERATURE.md and REPORT.md. `check_v4.py` independently checks Klein-four normalizers and centralizers for five small q's, not all projectives in all local quotients. The quotient dimension inference uses the algebra proof in RESULT.md.

`sources.tsv` fingerprints successfully retrieved public PDFs (not redistributed). `lit-fetch.tsv` and `lit-followup.tsv` preserve the query/status records, including misses; `literature-hits.txt` summarizes returned arXiv, Crossref and OpenAlex hit lists. The two `code/fetch_*.sh` scripts are the historical search commands; public indexes may change. The 404 for the first Malle–Rizo PDF URL was resolved by the publisher's link recorded in `sources.tsv`; the S3 table was unnecessary because the single projective simple follows directly from the two nontrivial C3 characters.
