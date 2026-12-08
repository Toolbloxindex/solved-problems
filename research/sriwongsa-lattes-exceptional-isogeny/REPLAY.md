# Finite verification

Use CPython 3.14.4 and its standard library. Run `sh replay.sh` from the extracted directory. The script checks the archive manifest and compares both program outputs with the expected UTF-8 output in `data/`.

`code/certify_counterexample.py` checks the discriminant and tangent identities over the integers and counts points at the good primes 3 and 19. It also checks the companion model of Cremona 1369e1. `code/check_published_image.py` independently enumerates the mod-10 matrix image from the three generators. It checks the full group size and the numbers of sign-avoiding elements in both projections and the joint image. [Daniels and Morrow, §8.1, p. 23, first Borel row](https://arxiv.org/pdf/2008.09886v3#page=23)

The written proofs received independent machine review. Human expert and Lean kernel verification are pending. OpenAI Codex (GPT-6 family) produced the proofs and replay. Gemini 4 Neon independently reviewed the proofs and recomputed key checks. The author takes responsibility for the content as published.
