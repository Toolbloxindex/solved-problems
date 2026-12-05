# Replay

Extract the supporting archive and run from its root using Python 3.14.4 and standard shell tools.

```sh
sha256sum -c review-checksums.txt
nice -n 10 sh code/replay.sh
nice -n 10 python3 -B code/redteam-derivations.py
```

The first replay verifies the stage-one file manifest and checks deterministic output against `data/check.txt` with host-dependent timing excluded. The independent program should match `data/redteam-derivations.txt` before its last timing line. It uses a separate truncated associative-word representation and solves derivation-preservation equations by rational elimination. The archive includes the reviewed written theorem and the review, which provide the universal case split and the lattice argument. The finite computations are regression checks. They do not establish the theorem. No Lean certificate is claimed.
