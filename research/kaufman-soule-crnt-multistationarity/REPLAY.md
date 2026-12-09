# Exact rational replay

Use CPython 3.14.4 and its standard library. The replay evaluates the two positive equilibria of the rational example and their reduced Jacobians. It enumerates the reaction-labelled hoopings on the nine derivative sign cells determined by the two rate thresholds. The output is a plain-text certificate.

```sh
sha256sum -c SHA256SUMS
set -o pipefail
nice -n 10 python3 -I -B code/replay.py | cmp - data/replay.txt
```

The computation corroborates the witness in the written proof. The proof gives the family and covers both graph descriptions directly. OpenAI Codex (GPT-6) wrote the replay. The code is licensed Apache-2.0.
