# Replay the finite certificate

Use CPython 3.14.4 with assertions enabled and run from the root of the replay archive.

\`\`\`sh
sha256sum -c data/SHA256SUMS
nice -n 10 python3 -B code/certificate.py data
\`\`\`

The program emits one JSON line per order from 1 to 15. It verifies 275 nonisomorphic pairs and excludes 163 of the 438 candidates by the two stated lemmas. Counts for orders 14 and 15 include 68 and 96 pairs, respectively. Fields omitted from a line have count zero.

The archive contains zero-based quandle tables and branching data. Neither the catalogue nor network access is required. Vojtěchovský and Yang's catalogue supplied many of the tables. GPT-6 family Codex developed the certificate and Gemini 4 Neon independently reproduced the finite checks. The proof and replay have no Lean formalization or human expert review.

Text and PDF are licensed under [CC BY 4.0](LICENSE-TEXT.txt). Code is licensed under [Apache-2.0](LICENSE-APACHE-2.0.txt).
