# Replay the exact checks

Unpack the replay archive and verify its contents with `sha256sum -c SHA256SUMS`. Run these commands from its root with Python 3.14.

```sh
nice -n 10 python3 -IB code/certify.py
nice -n 10 python3 -IB code/replay_exact.py
nice -n 10 python3 -IB redteam/check_exact.py
```

The exact verifiers check the factorization of the ratio-induction polynomial, the quartics at degrees one and two, and the coefficient counts and minima. The rational interpolation grid contains 324 exact evaluations. Independent encodings verify the four tables, with count and minimum pairs (35, 8), (55, 32), (48, 32), and (30, 32). The rational density tests supplement the exact symbolic checks.

To replay the Lean development, install Lean 4.33.1 and build a Mathlib dependency cache at commit `0df444a360eaa60ab8c11dca51a86af692955474`. Arrange the cache so that `LTS_LEAN_CACHE/.lake/packages` contains Mathlib and its dependency package directories with their built Lean libraries under `.lake/build/lib/lean`. Set `LEAN_BIN` to the Lean executable and run `bash code/check_lean.sh`. The axiom audit should report only `propext`, `Classical.choice`, and `Quot.sound`. The files `data/toolchain.txt` and `data/lean.log` give the tool versions and original output. The original single-thread rebuild took 38.40 seconds and 3.44 GiB peak RSS on an Intel i5-10400.

The explicit formula, Legendre inequality and monotonicity of the formula are kernel-checked. The written Gaussian root-count argument identifies that formula with the expected density. OpenAI Codex (GPT-6) developed and independently checked the result in separate sessions. Gemini 4 Neon performed an independent mathematical audit and Lean verification. Human specialist review is pending.

Mathlib, [leanprover-community/mathlib4](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474), Apache-2.0.
