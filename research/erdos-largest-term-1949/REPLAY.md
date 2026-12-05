# Replay the exact census

Run from the root of the source archive with CPython 3.14.4 and assertions enabled.

```sh
sha256sum -c reviewed-sources.sha256
sha256sum -c data/SHA256SUMS
nice -n 10 python3 -B code/verify.py 399 1000
mkdir -p .scratch
nice -n 10 python3 -B code/check_controls.py
nice -n 10 python3 -Bu redteam/independent.py
```

The exact verifier regenerates the certificate classifications. The mutation checks reject five altered inputs. The independent computation starts from a separate enclosure of log 2, exhaustively checks the small range, and reproduces all rows at both cutoffs using its own large-`m` error estimate. The two counts are 50 and 130. The first two columns of `data/census-1000.tsv` give the complete pair list. See `redteam/ANALYTIC-CHECK.md` for the separate estimate.

The proof and replay are machine-reviewed. Human expert and Lean verification remain open.
