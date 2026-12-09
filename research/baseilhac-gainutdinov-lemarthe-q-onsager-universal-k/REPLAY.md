# Exact rational replay

Extract the replay archive and run the following with Python 3.14.4.

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -I -B code/probe.py --max-sites 4 --samples 3
nice -n 10 python3 -I -B code/redteam1.py
```

The main script reports exact rational residuals as JSON Lines. Its archived output is in data/probe.jsonl. Compare the mathematical fields and omit the machine-dependent cpu_seconds fields. The independent script reports the coefficient ranks and singlet convention checks in verification.txt. Both scripts use only Python's standard library. The paper's Verification appendix explains the parameters and expected outputs and distinguishes these finite replays from the algebraic proof.

The text and data are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The Python code is available under [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
