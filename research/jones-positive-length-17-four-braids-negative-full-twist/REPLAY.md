# Reproduce the four-braid computation

Run `bash code/replay.sh` from the extracted source directory with GNU C++ (C++17), Python 3 and the usual shell utilities. The original run and independent review used G++ 15.2.0. The script checks the inputs, builds both scanners and compares their output to the archived logs. Both scanners should count 129,140,163 words, 62,962,560 knot words and zero hits. The small exact Jones evaluations and Markov certificates are controls. The length-17 necklace count is a separate coverage check for the optional compressed generator.

Run `nice -n 10 python3 code/redteam1_artin.py` to enumerate Artin witnesses for the 18 allowed cancellation prefixes and verify the three generator conjugation identities. The crossing census of Tuzun and Sikora is a cited result. The included replay covers this project's finite computation.

OpenAI Responses API (GPT-6.2 Sol) assisted the original computation and separate machine review. OpenAI Codex prepared the readable edition and replayed the two scans. Human expert verification and Lean formalization remain outstanding. Code is licensed under Apache-2.0 and the edition text and PDF under CC BY 4.0.
