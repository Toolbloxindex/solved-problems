# Verification and replay

Written proofs with independent machine review. Human expert and Lean verification of the Ramsey theorems are pending.

OpenAI Codex (GPT-6, session model variant unspecified) derived the proofs and wrote the software on 6 December 2026. Separate Codex sessions independently checked the proofs, literature and finite computations. Codex prepared the consolidated exposition and reproduced the arithmetic and embedding checks.

From the extracted archive:

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -I -B code/verify_stage2.py
nice -n 10 python3 -I -B code/redteam_2.py
nice -n 10 python3 -I -B code/redteam_1.py
```

Under Python 3.14.4 the first program checked 683,254 candidate block orders through cycle length 401. The separate checker tested 1,350,399 candidate block orders through length 501 and 3,008 host–tree pairs in the extremal model complements at length 13. The earlier finite tests include four verified DRAT traces. The supplement records exact [writer output](data/stage2-verification.txt), [independent output](data/redteam2-verification.txt), and [DRAT replay instructions](code/README.md).

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
