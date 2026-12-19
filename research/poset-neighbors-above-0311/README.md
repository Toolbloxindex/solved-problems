# A Strict 311/1000 Balance Bound for Neighbors in Expected Rank Order

**Author:** Tomás Correia (Independent researcher; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142); `research@tomdco.com`)
**Edition:** Version 2.0 (19 December 2026; DOI [10.5281/zenodo.25421444](https://doi.org/10.5281/zenodo.25421444); concept DOI [10.5281/zenodo.25263497](https://doi.org/10.5281/zenodo.25263497); supersedes v1.0 [10.5281/zenodo.25263498](https://doi.org/10.5281/zenodo.25263498))
**Canonical research page:** [www.tomdco.com/research/poset-neighbors-above-0311](https://www.tomdco.com/research/poset-neighbors-above-0311)

## Summary

Proves that for every finite nonchain poset $P$ and every nondecreasing expected-rank ordering $\sigma = (x_1, \dots, x_n)$ (under arbitrary tie breaking), some consecutive pair $(x_i, x_{i+1})$ has balance strictly greater than $311/1000 = 0.311$, crossing the $3/10$ barrier and strictly improving our earlier $29/100$ expected-rank neighbor bound (`10.5281/zenodo.25260430`). Also proves the exact sharp threshold $N(P, \sigma) \ge 1/3$ for all finite nonchains of width two, all nonchains of height at most two, and all nonchains on at most nine elements ($162,245$ reduced nonchains checked exactly), pinning the universal expected-rank neighbor infimum inside $[311/1000, 1/3]$.

**Edition v2.0** certifies the entire proof end to end in pure-kernel **Lean 4** (`verify/lean4/`: `41,994` lines across `35` files, `leanprover/lean4:v4.37.0-rc1`, Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, `-DwarningAsError=true`, `autoImplicit = false`, zero errors, zero warnings, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms; `35/35` audited declarations in `PosetNeighbors0311/Audit.lean` depend exclusively on `[propext, Classical.choice, Quot.sound]`), including self-contained formalizations of the Alexandrov-Fenchel inequality (`mixedVol_logConcave`), Kahn-Saks log-concavity (`lem_kahn_saks_logconcave`, `lem_kahn_saks_no_internal_zeros`), all `63` multivariate binomial-orthant prefix certificates, and the complete $n \le 9$ census (`checkSmallTree_root_sound`).

## Files

- `paper.pdf`: Compiled 6-page AMS journal (`amsart`) preprint PDF (Edition v2.0, zero TeX warnings).
- `paper.tex`: Complete LaTeX source matching our unified monochrome `amsart` house standard.
- `verify/lean4/`: Complete pure-kernel Lean 4 formalization (`35` `.lean` files, `41,994` lines, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`).
- `verify_poset_neighbors_030.py`: Standalone zero-float exact integer and `Fraction` Python 3 verifier (standard library only; SHA-256 `808be14b2fde501b518ffc697f614c121f663be4e59c83c212a67026aea7d6a4`; `7,878,433` exact checks, `0` failures, `19.90s`, peak RSS `14,796 KiB`, enforcing `RLIMIT_AS = 235,000,000` bytes).
- `ZENODO-POLISH-RECEIPT.json`: Published Zenodo v2.0 metadata and checksums.
- `REPLAY.md`: Reproducibility commands for Lean 4, exact Python verification, and PDF compilation.

## Verification

```bash
# 1. Pure-kernel Lean 4 build & axiom audit
cd verify/lean4 && lake build && lake env lean -DwarningAsError=true PosetNeighbors0311/Audit.lean

# 2. Standalone zero-float Python verification
python3 -I -B verify_poset_neighbors_030.py
```

## Disclosure

AI mathematical reasoning tools assisted with proof discovery, independent two-family adversarial auditing, Lean 4 formalization, exposition, and exact verification scripting. No computer-assisted result from external preprints is assumed. Independent human specialist peer review remains pending, and the author takes full responsibility for the content as published.
