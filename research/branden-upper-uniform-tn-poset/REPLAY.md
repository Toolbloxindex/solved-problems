# Finite verification

Python 3.14.4 uses exact integer and rational arithmetic. The written theorem and corollary are proved in the paper. These scripts check finite examples.

From the extracted archive, run `sha256sum -c SHA256SUMS` and then `sh replay.sh`. The script rebuilds the affine spread on 729 points, compares the computed matrix and all minor counts with the archived JSON, and checks the remaining saved matrices by cofactor expansion. The affine matrix has 131 positive and 120 zero nonempty minors. The independent Gemini 4 Neon review constructed the spread separately and used exact rational Gaussian elimination. Neither the general proof nor these finite results have a Lean kernel check or independent human review.

The archive also supplies Dowling and Steiner-design controls and results from a bounded search of simple matroids of ranks 4–6 on up to nine points. To regenerate the Dowling and design certificates, run `nice -n 10 /usr/bin/python3 -I code/probe.py controls controls.json` and the same command with `designs designs.json`, then compare with the saved files in `data/`.

For the bounded search, obtain `matroids09_rankLine` from Mayhew and Royle's original dataset. Its SHA-256 is `38afc036f42c0ae981354f4cdfd79f2f42b3e57ba1eb5c1ffa9838d33e9399dd`. Replay with `nice -n 10 /usr/bin/python3 -I code/probe.py catalogue through9.json --catalogue matroids09_rankLine --max-size 9` and compare with `data/catalogue-through9.json`. Use 8 in place of 9 for the shorter check. The original nine-point run took 183.20 s on an Intel Core i5-10400. [Mayhew and Royle, *Matroids with 9 elements*, rank-line file](https://doi.org/10.5281/zenodo.6825419)

OpenAI Codex (GPT-6 family) wrote the verification code. Code is Apache-2.0 and text is CC BY 4.0. The external Mayhew–Royle data retains its original CC BY 4.0 license.
