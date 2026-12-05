# Replay the exact finite step

Run from the root of the extracted archive with Python 3.14.4. Both checkers use the standard library.

```sh
nice -n 10 python3 -I -B code/stage4_verify_exterior.py data/stage4-exterior-certificate.json
nice -n 10 python3 -I -B code/redteam4_check.py
```

The first command verifies all 3,391 certificate nodes across eight symmetry classes. The independent program reads neither the certificate nor the author code and verifies all 126 labelled orders directly. See [the pinned review](REDTEAM-4.md) and [the reviewed proof](CONNECTED-12-CYCLE-EXTERIOR.md).

OpenAI Codex (GPT-6) developed the proof, code and exposition, and a separate Codex session checked the written reduction and reproduced the finite step. Human expert verification and Lean formalization remain outstanding. Code is licensed under Apache-2.0. Text and PDF are licensed under CC BY 4.0.
