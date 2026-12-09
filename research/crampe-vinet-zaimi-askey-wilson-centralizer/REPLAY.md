# Verification replay for the three-spin centralizer paper

Run `bash replay.sh` from the directory in this archive. The script checks the archive manifest and runs standard-library Python replays at lower CPU priority. Python 3.14.4 was used on an Intel Core i5-10400.

- `characters.py` reproduces the exact rational endpoint signs and interval separation used in Theorem 4. It also checks the first three Pell-family members from Theorem 3. Output is compared byte for byte with the archived JSON Lines file.
- `spectral_audit.py` checks 916,479 candidate simple spectra in 4,102 total-spin sectors of 455 unordered triples through spin six. This corroborates the algebraic proof of Theorem 1.
- `probe.py` computes normal words in both presentations over the field of size 1,000,000,007 at parameter 2. It certifies the dimensions 5, 15, 6, 9, 34 and 27 for the six spin triples described in the paper.
- `generic_rank.py` uses modular elimination on a fixed ordered spanning set. The replays use primes 1,000,000,007 and 1,000,000,009 at parameters 2 and 3, respectively. Compare ranks and dimensions with the archived output. Runtimes and memory readings may differ.

The two small prototypes originally took about 1.09 and 0.26 CPU seconds, respectively. The archived larger timings illustrate scaling and are outside the replay. The finite computations supplement the algebraic arguments. Only the exact interval separation is used to establish a theorem in the paper.

OpenAI Codex (GPT-6) assisted with the mathematical search, code and exposition. Gemini 4 Neon independently reviewed the proofs and ran separate computations. Human expert and Lean kernel verification are pending.

Text and PDF are licensed [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Code is licensed [Apache-2.0](LICENSE-APACHE-2.0.txt).
