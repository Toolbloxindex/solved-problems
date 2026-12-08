# Verify the five-letter construction

Extract the replay archive and run `sh replay.sh` in its root. The replay uses the Python standard library and was checked with CPython 3.14.4. The first implementation enumerates exact bispecial extension sets and return words, then checks the vector invariant with the cutoff 35/17. The second explicitly enumerates affixes using a different finite cover, checks the same outputs and verifies the attaining factor of length 35 and least period 17. Both emit JSON. The script checks the archive manifest and compares both output files byte for byte.

OpenAI Codex (GPT-6 family) authored both replay implementations. Gemini 4 Neon independently reviewed the argument and recomputed the decisive finite checks. Human expert and Lean kernel verification are pending.
