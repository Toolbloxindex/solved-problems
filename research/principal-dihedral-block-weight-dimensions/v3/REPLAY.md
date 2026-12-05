# Supporting calculations

Extract the supporting archive and run from its root using CPython 3.14.4 and Bash. The written proof establishes the infinite result. The programs check representative finite instances. In the wreathed case the global simple count is computed and the individual degrees in the unitary example come from the Modular Atlas. The first-edition matrix and Python replays are preserved at [version 1](https://doi.org/10.5281/zenodo.24868071).

The text files pinned in each manifest record the full expected output. The wreathed construction reuses the class-algebra engine from version 2. The independent stage-3 check uses separate group constructions and a direct vanishing test for Brauer images. The original measurements appear in the evidence and review directories.

~~~sh
set -euo pipefail
sha256sum -c stage-2-evidence/SHA256SUMS
sha256sum -c redteam-2/SHA256SUMS
sha256sum -c stage-3-evidence/SHA256SUMS
sha256sum -c redteam-3/SHA256SUMS
nice -n 10 python3 -I stage-2-evidence/check_small.py | diff -u stage-2-evidence/small-local.jsonl -
nice -n 10 python3 -I redteam-2/independent.py | diff -u redteam-2/independent.txt -
PYTHONHASHSEED=0 nice -n 10 python3 -B stage-3-evidence/check_wreathed.py | diff -u stage-3-evidence/profiles.txt -
nice -n 10 python3 -I redteam-3/independent.py | diff -u redteam-3/independent.txt -
~~~
