# Verify the finite arithmetic checks

The replay uses exact integers and fractions under CPython 3.14.4. The tab-separated reference outputs record finite comparisons for the Gog and Magog pentagon equality, its determinant identity and the boundary counts from version 1. The all-parameter arguments are in the paper.

Run from the root of the extracted replay archive using Bash.

```sh
set -o pipefail
sha256sum -c SHA256SUMS
nice -n 10 python3 -IB code/check_two_cutoffs.py | diff -u data/stage2.tsv -
nice -n 10 python3 -IB code/check_pentagon_residues.py | diff -u data/stage3-residues.tsv -
nice -n 10 python3 -IB code/check_pentagon_coordinates.py | diff -u data/stage3-coordinates.tsv -
nice -n 10 python3 -IB code/check_pentagon_identity.py | diff -u data/stage4-identity.tsv -
```

The written proofs received independent review and additional finite checks by Gemini 4 Neon. Human expert review and Lean 4 verification remain pending.
