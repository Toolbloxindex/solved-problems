# Binary upcycle verification

Run `sha256sum -c SHA256SUMS` and then `nice -n 10 sh replay.sh` from the directory containing this file. The replay uses the Python standard library and was checked with Python 3.14.4.

The seed file gives eight length-7 binary contexts, one per complemented pair. `code/ccr_lift.py` prints the order-8 orbit representatives, checks the seed and the perfect matching, and reconstructs and checks a cycle at order 16. The separate `code/verify_cycle.py` reads each stored cyclic string and checks every starting position and both expansions. It should report 16, 256 and 65,536 distinct windows after expansion at orders 4, 8 and 16, respectively.

The order-4 control is from Fillmore, Goeckner, Kirsch, Martin and McGinnis, Example 8.5, and the order-8 control is their first Theorem 3.1 example. The additional order-8 control is from Joe Sawada's 2024 workshop Problem 17, p. 31. [Journal article](https://doi.org/10.1007/s10623-026-01841-x) · [Workshop booklet](https://web.archive.org/web/20260307121717/https://tmuetze.de/papers/booklet24.pdf#page=31)

OpenAI Codex (GPT-6 family) wrote the proof and replay. Gemini 4 Neon independently reviewed the argument and recomputed the finite cases. The paper gives the written induction and its verification limits.
