# Finite verification replay

The two exact-integer programs support the coordinate calculations in the written proof of the Markov fan equality. The proof covers all mutation words, truncation orders and real cones. Human specialist review and Lean kernel verification are pending.

With Python 3.14.4, extract this archive and run from its root:

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -I -B code/redteam_markov.py
nice -n 10 python3 -I -B code/check_markov_revision.py
```

The first program checks 2,184 Farey limit samples and 478,608 sign conditions through depth nine. It finds mutation words for all 156 sampled triangles and reproduces a separating word for the incorrectly reflected chart. The independent program applies full extended-matrix mutation and checks both seeds and all pivot branches. It verifies 1,440 transports on the six charts, with maximum word length 73. Both programs encode their inputs and report their exact checks as plain text.

OpenAI Codex (GPT-6) wrote both replay programs in separate review sessions on 8 December 2026. The code is licensed under [Apache-2.0](LICENSE-APACHE-2.0.txt).
