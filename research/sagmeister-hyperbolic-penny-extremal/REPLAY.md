# Reproduce the contact-bound certificates

The proof uses integer outward-rounded intervals for the geometry constants. The archive contains the exact verifier input, which is the fixed root bracket and the 400 closed subintervals specified in the article. Its expected output gives the diameter brackets, comparisons and lower bounds on the contradictions used in the proof.

From the unpacked replay archive, run:

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -I -B code/certify.py --boxes 400
```

Compare the first seven output lines with `data/replay.txt`. The CPU timing is printed on the eighth line. The publication replay used Python 3.14.4 on an Intel Core i5-10400.

A separate AI reviewer checked the written geometry and recomputed the interval inequalities using 60-digit decimal bounds, a different Machin formula for π, and an arcsine half-angle formula. The two certified lower endpoints agree through the 20 digits reported by that review. The published verifier can be replayed independently of the reviewer’s computation. The geometric proof is machine-reviewed only. Human expert and Lean verification are pending.

OpenAI Codex (GPT-6, 8 December 2026) developed and drafted the proof and wrote the integer interval checker. Gemini 4 Neon performed the independent machine review and arithmetic reproduction. A further Codex session prepared the paper and ran the publication replay. Tomás Correia takes responsibility for the published content.

Text and PDF are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Python code is licensed under [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
