# Exact arithmetic replay

Use Python 3.14.4 and its standard library. Run from this archive's extracted directory.

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -I -B code/stage2.py
nice -n 10 python3 -I -B code/redteam2.py
```

The first script certifies four polynomial identities, verifies 152 lifted residue checks and 18 residues modulo nine, and compares 59 values with exact interpolation of the finite kernel. The second implements the uncancelled sum separately, tests 537 index pairs and reconstructs 39 limits from the factorial kernel and Newton divided differences. The certificates are exact Python integer and rational assertions. Expected output is in `verification.txt`. OpenAI Codex (GPT-6, serving variant unspecified) wrote both implementations in separate sessions. Human expert and Lean verification are pending.

Text and PDF are licensed under CC BY 4.0. The replay code is licensed under Apache-2.0.
