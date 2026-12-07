# Verification replay

The algebraic norm-gap proof is in the paper. These exact finite tests check examples and the formulas used in it.

Unpack the replay archive. With GAP 4.15.1 and Python 3.14.4 on PATH, run the following from the archive root.

```sh
sha256sum -c data/SHA256SUMS
sh replay.sh
```

Set `GAP_BIN` to an alternate GAP executable if needed. The replay writes into `.scratch/replay`. The rank fixture input comes from `code/cases.py`. The CSV files contain group orders, root counts, ranks on quotient fibers and support counts. CPU timings in the count CSV may vary and are excluded from comparison. The separate Python run computes norms from group multiplication tables and compares its deterministic output with `data/independent.log`. It can take several minutes. Its last line records the four outer order-five field twists on 992 elements, with 496 roots each.

OpenAI Codex (GPT-6 family) wrote both sets of controls in separate sessions. The finite examples supplement the independently machine-reviewed written proof. Lean verification and human expert review are pending.

The text and PDF are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The code is licensed under [Apache-2.0](LICENSE-APACHE-2.0.txt).
