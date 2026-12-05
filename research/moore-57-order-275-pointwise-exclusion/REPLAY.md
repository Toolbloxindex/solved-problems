# Replay the exact finite check

From the extracted archive root, use GCC 15.2.0 and Lean 4.33.1 (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`).

```sh
sha256sum -c data/stage9/SHA256SUMS
sha256sum -c data/redteam9/SHA256SUMS
mkdir -p .scratch/replay
nice -n 10 g++ -O3 -std=c++20 code/redteam9_mitm.cpp -o .scratch/replay/mitm
nice -n 10 .scratch/replay/mitm > .scratch/replay/independent-cases.txt
cmp .scratch/replay/independent-cases.txt data/redteam9/independent-cases.txt
nice -n 10 lean code/Stage9FixedCopies.lean
```

The independent checker exhausts 159 canonical mixed blocks. No block with a column sum of one or two completes (146 tested). All 13 other blocks have checked completions. [Original exhaustion and replay](data/stage9/REPLAY.md) · [Independent review](REDTEAM-9.md) · [Pinned theorem](ORDER275-POINTWISE-EXCLUSION.md)

Lean checks the affine identities, the local common-neighbor argument under explicit hypotheses and the final counting deduction. These declarations use only `propext`. The graph reduction and exhaustive search have written and exact computational checks. OpenAI Codex (GPT-6 family) produced the proof and code. A separate OpenAI Responses API session (gpt-6.2-sol high) reviewed and independently checked them. Human expert review is pending. [Lean audit](data/stage9/lean.log)

Text and PDF are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Code is licensed under [Apache-2.0](LICENSE-APACHE-2.0.txt).
