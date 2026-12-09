# Computational replay

The mathematical proof is in the article. The exact and numerical checks below exercise Pauli identities and realizations of the boundary. The numerical search looks for violations and supplies diagnostic evidence. The proof uses analytic inequalities and explicit constructions.

From the unpacked replay archive, verify `sha256sum -c data/SHA256SUMS`. The recorded environment was Python 3.14.4 and NumPy 2.3.5 on an Intel Core i5-10400. The exact replay uses only the Python standard library. Run the following from the top of the archive.

```sh
python3 -B code/exact_probe.py
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -B code/check_proof.py
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -B code/search.py \
  --starts 16 --iterations 100 --seed 853792 --output short-search.jsonl
```

Compare the exact output with `data/exact-replay.txt`. Compare the case counts and residual scales of the numerical output with `data/proof-replay.json`. Floating-point residuals can vary with BLAS and hardware. The short search writes one JSON record per batch and a summary with gradient and boundary checks. The archived full run contains 16,128 starts and took approximately 183 seconds with one BLAS thread.

An independent AI review also reimplemented sign reversal, the facet formulas and the paired Gram identity using exact arithmetic. It checked the radical inequality and the constructions numerically, and looked for violations at every rank. The archive contains the manuscript author's replays.

Text is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Replay code is licensed under [Apache-2.0](LICENSE-APACHE-2.0.txt).
