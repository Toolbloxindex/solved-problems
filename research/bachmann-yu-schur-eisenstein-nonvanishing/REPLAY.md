# Exact rational verification

The theorems have symbolic proofs with independent AI review. These computations check finite examples. They use the standard library of CPython 3.14.4 on x86-64 Linux.

~~~sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -B code/binary_ribbon_check.py 14 | diff -u data/binary-ribbon-check.txt -
nice -n 10 python3 -IB code/redteam_stage2_power.py | diff -u verification.txt -
~~~

The first program computes the scaled transition with Jacobi–Trudi and Pieri and compares the output with independently counted tableau chains and ribbon-removal residues. The second program evaluates the transition from Bernoulli and central-factorial coefficients and gets skew characters by Vandermonde coefficient extraction. Both check every inclusion through outer size 14. The second program also checks eleven targeted inclusions through outer size 17.

The stored output gives exact counts and spot-check valuations. Human specialist review and Lean kernel verification remain outstanding. OpenAI Codex (GPT-6) wrote the proof and replay. A separate OpenAI Codex session independently checked the proof and implemented and ran the second replay.
