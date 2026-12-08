# Rebuild and replay the consolidated manuscript

Run from the manuscript source directory. Use LuaLaTeX, latexmk and BibTeX to rebuild the PDF:

```sh
nice -n 10 latexmk -lualatex -interaction=nonstopmode -halt-on-error paper.tex
```

For the inherited finite-range, norm-prime and odd-density checks, download the companion certificate archive from [version 2.0](https://doi.org/10.5281/zenodo.24920921). Verify its SHA-256 `5359a3aec6b08da9b68881028578d6cfaf7db9d3f05e18e05cf7cd66468f550c`, extract it, and follow its `REPLAY.md`. The finite-range scans should recover 5,761,453 prime targets with zero misses and maximum least complement 1,049.

The prime-density checks use GAP 4.15.1 and Python 3.14.4. The Python controls use the standard library. The log comparisons are byte-for-byte.

```bash
set -euo pipefail
nice -n 10 gap -A -r -q -b -T prime-density/classes.g | cmp prime-density/classes.log
nice -n 10 /usr/bin/python3 -I -B prime-density/local-check.py | cmp prime-density/local-check.log
awk '/^# BEGIN PRIME-DENSITY REPLAY$/ {on=1; next} /^# END PRIME-DENSITY REPLAY$/ {on=0} on' CONSOLIDATED.md |
  nice -n 10 /usr/bin/python3 -I -B - | cmp prime-density/embedded.log
```

The embedded program reports `12 target class counts, 6 additional action patterns, rational bounds verified`. GAP computes class sizes and counts in concrete groups. The arithmetic controls check congruences, including shared moduli, forbidden residues and switching identities. The analytic conclusion follows from the written proof.
