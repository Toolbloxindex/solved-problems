# Supporting arithmetic replay

Extract the replay archive and check its contents with `sha256sum -c SHA256SUMS`. Use Python 3.14.4 with the standard library.

```sh
nice -n 10 python3 -I -B code/probe.py
nice -n 10 python3 -I -B code/check.py
```

Compare the output with `probe.txt` and `check.txt`. The first run tests 40,200 grading inputs and two finite subset pools. The independent program checks 14,480 grading inputs and 120 polynomial cases. The proof in the paper supplies the general argument. The finite mixed-parity example is synthetic.

OpenAI Codex (GPT-6 family) produced both implementations in separate sessions and performed the written review. The text is under [CC BY 4.0](LICENSE-TEXT.txt). The code is under [Apache-2.0](LICENSE-APACHE-2.0.txt).
