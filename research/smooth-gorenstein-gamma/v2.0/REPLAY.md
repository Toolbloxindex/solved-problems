# Replay the Ehrhart numerator checks

Run from the extracted archive with Normaliz 3.11.1 on `PATH` and Python 3.14 available.

```sh
nice -n 10 bash replay.sh
```

The runner verifies its file manifest and the downloaded coordinate archives. It reproduces the Brion certificate byte for byte, compares the results with Normaliz, and checks the independent inequality counts, the 1,082 first-edition cases and the dimension-six counts from Pieter Belmans. The compressed certificate contains 8,813 JSON Lines records and has uncompressed SHA-256 `aaaaf7a37672653f0fbcaae88d26180cf4571283e7ba59d6bbaab1007a8647fb`. The final command verifies the sliced and parking-function formulas through degree 60 and checks five degrees with Normaliz.

OpenAI Codex (GPT-6 family) assisted with the proof, software, drafting and independent review. The finite computation relies on the published classification and its coordinate lists. The structural theorem has a written proof. Human expert and Lean verification are pending.

Text and PDF are licensed [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Authored code is licensed [Apache-2.0](LICENSE-APACHE-2.0.txt).
