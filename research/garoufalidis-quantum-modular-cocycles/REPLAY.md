# Verification replay

Use Python 3.14.4 and run `sh replay.sh` from the extracted archive. SHA-256 verifies each input and expected output before execution. The benchmark reproduces Garoufalidis, Radchenko and Wheeler, Example 1.3. It and the phase-congruence checks use exact rational arithmetic. The contour and real-point calculations use binary64 without certified error enclosures.

The normalization script checks 600 phase congruences and three nonreal inputs. The independent script checks strip coverage on 431 matrices and 3,436 classes and evaluates the first two moments at nine real fixed points. It imports no proof code. Both numerical paths test the defining embedding. The universal claims and other-place estimates are proved in the article. The written proof has received independent machine review. Human expert review and Lean kernel verification are pending.

OpenAI Codex (GPT-6, 8 December 2026) developed and independently reviewed the argument in separate sessions, wrote the replays, and prepared the publication. The author takes responsibility for the content as published.

Text and PDF are [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Code is [Apache-2.0](LICENSE-APACHE-2.0.txt).
