# Supplementary lattice checks

The paper's theorems use analytic proofs. This archive contains an auxiliary exact integer scan and a separate verifier. Each JSON Lines row identifies a norm, box, graph or witness. SHA-256 identifies the inputs and captured output.

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -I -B code/verify.py data/scan.jsonl data/scan-large.jsonl
nice -n 10 python3 -I -B code/probe.py --side 2 --side 3 --side 4 --side 5 --output replay-small.jsonl
nice -n 10 python3 -I -B code/probe.py --side 6 --side 7 --output replay-large.jsonl
nice -n 10 python3 -I -B code/verify.py replay-small.jsonl replay-large.jsonl
```

The original Python 3.14.4 runs covered 42 boxes through side seven, logging 50.8 CPU seconds on an Intel Core i5-10400. The verifier reconstructs 8,481 graphs, checks witnesses, and independently maximizes all 173 side-two graphs. Larger upper bounds depend on assigned search runs and can be replayed. The review also reports spot checks and a separate clique algorithm for side two and side three. Its independent source code is unavailable in this archive.

OpenAI Codex (GPT-6 family) produced the scan and its verifier. Gemini 4 Neon independently reviewed the written proof and reports the separate computational checks.
