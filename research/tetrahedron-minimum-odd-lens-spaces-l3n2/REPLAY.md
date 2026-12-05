# Verification and replay

The written proof received an independent Codex (GPT-6) mathematical review with verdict `NO GAP`. The written argument and review are pinned by SHA-256. The topology and the full theorem have no Lean formalization or independent human verification. The scripts check selected arithmetic and the finite local cases used by the surplus method.

From the extracted source directory, with Python 3.14.4:

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -I code/stage6_eta.py | diff -u data/stage6-eta.txt -
nice -n 10 python3 -I redteam-6/check.py | diff -u redteam-6/independent.txt -
```

The review also replayed edge-link, block and layered controls with Regina 7.4.1. The Regina scripts, their output, and details of the independent enumeration are in `code/` and `redteam-6/`. The public edition's proof reproduces the reviewed derivation and narrows the displayed transfer inequality to the lens family used here. Stages 1–5 dated 5 December 2026 are credited as earlier project work. The previous reductions are unnecessary for this proof.
