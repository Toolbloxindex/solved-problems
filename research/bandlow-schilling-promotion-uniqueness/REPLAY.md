# Finite verification replay

The proof in the paper establishes both theorems for the full stated ranges. The companion Python 3.14.4 replay enumerates three content fibers on each of 12 small inputs and tests 1,286 transitions across five alphabet reductions using factorwise rectangular promotion. The JSON Lines fixture records the checked input and outcome of each case.

Extract the replay archive and run from its root.

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -I -B code/stage2_check.py | cmp - data/stage2-replay.jsonl
```

OpenAI Codex (GPT-6, 8 December 2026) derived the proof and wrote the replay. Gemini 4 Neon independently audited the proof and checked finite examples with a separate implementation. The reviewer's separate implementation is outside this archive. Lean formalization and human specialist review are pending.

Text and PDF are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Python code is licensed under [Apache-2.0](LICENSE-APACHE-2.0.txt).
