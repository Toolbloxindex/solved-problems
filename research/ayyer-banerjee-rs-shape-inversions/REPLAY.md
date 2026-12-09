# Computational cross-checks

The written proof establishes the unbounded statements. OpenAI Codex (GPT-6 family) produced the proof and census. A separate Codex session reviewed the argument and implemented the growth-rule check. Human expert and Lean verification are pending.

The census takes the maximum size and minimum width as arguments. Run with arguments 16 and 3, it writes a CSV with the permutation size, the row lengths separated by periods, the inversion excess and the count. Its search CSV reports the pruned prefix traversal. The Python checker repeats the computation by exhaustive permutation enumeration through size eight and inverse Robinson–Schensted enumeration on six control shapes. The independent program uses growth rules and inversion-graph connectivity to check permutations through size ten.

From the unpacked replay archive, run:

```sh
sha256sum -c SHA256SUMS
bash replay.sh
```

The script uses GCC 15.2.0 and CPython 3.14.4 in the recorded run, compares all reproduced outputs byte for byte and leaves working files in .replay. The independent check uses GCC's undefined-behavior and bounds sanitizer. The main census checks 1,059 admissible pairs and the independent program checks 231 pairs.

Article text and PDF are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The accompanying code is licensed under [Apache-2.0](LICENSE-APACHE-2.0.txt).
