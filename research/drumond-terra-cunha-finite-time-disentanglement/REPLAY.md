# Verification replay

From the extracted replay archive, check the file hashes and run the independent exact verifier.

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -I -B redteam/check.py
```

The output matches `redteam/independent.txt`. The checker reconstructs 23 rational channel examples from `data/channel-certificates.json`. Each example supplies integer matrix components and denominators, Kraus matrices, a witness vector, rational product projectors, and a scalar center. The verifier checks trace preservation, strict input positivity, a negative partial-transpose evaluation, and a separable output. After subtracting the archived sum of product projectors, the residual lies in the strict Frobenius ball of radius equal to its positive scalar center. [Gurvits and Barnum, Theorem 1](https://arxiv.org/pdf/quant-ph/0204159v2#page=3).

The original Python 3.14.4 and NumPy 2.3.5 checker is available as `code/reproduce.py`. Run it from the archive root with `nice -n 10 env OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -B code/reproduce.py`. It checks the integer certificates, phase and graph cases, and numerical generator examples. The original measurements used an Intel Core i5-10400. The certificate generation and associated checks took 0.88 seconds, and the benchmark sweep took 187.6 seconds with one BLAS thread. The benchmark measurements are included in `data/benchmark.json`.

With Lean 4.33.1 and Mathlib built, set `LEAN_BIN` to the Lean executable and `RESEARCH_LEAN_ROOT` to a Lake workspace with the Mathlib packages. Run `bash code/check-lean.sh`. The axiom report in `data/lean.txt` gives the eleven checked declarations. The Lean results concern individual components of the written argument. The full quantum theorem and its applications have independent written AI reviews. Human specialist review and full formalization are pending.

Lean dependency: [Mathlib](https://github.com/leanprover-community/mathlib4) at commit `0df444a360eaa60ab8c11dca51a86af692955474`, Apache-2.0.
