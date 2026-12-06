# Exact replay

From the extracted archive root, use Python 3.14.4.

```sh
sha256sum -c SHA256SUMS
sha256sum -c data/stage2-sha256.txt
nice -n 10 python3 -I -B code/verify_stage2.py
nice -n 10 python3 -I -B redteam-2/check.py
```

The original verifier reconstructs the edge rows, checks the flattening and certifies the exact polynomial exclusion. The independent checker uses its own diagram wiring and rational-function arithmetic. Each uses only the Python standard library. The source fixture comes from the same project's 6 December 2026 numerical probe. The exact result and separate machine review are also dated 6 December 2026. OpenAI Codex (GPT-6 family) carried out the derivation, implementation, exposition and independent machine review in separate sessions. Human expert and Lean verification remain outstanding.

Text and PDF are licensed [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The Python code is licensed [Apache-2.0](LICENSE-APACHE-2.0.txt).
