# Replay the robustness checks

Use Python 3.14.4 and its standard library. The rational checks certify the square's decimal enclosure and the scalar inequalities used in the proof. Separate floating-point tests compare cap formulas and sample nearby polygons and parallelograms. These tests are diagnostics. OpenAI Codex (GPT-6, serving variant unreported) developed the author checks and, in a separate review session, the independent checker.

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -I -B code/verify_stage2.py
nice -n 10 python3 -I -B code/verify_square.py
nice -n 10 python3 -I -B independent/check.py
```

The expected output of each command is in the corresponding file under `data/`. Human expert review and Lean formalization remain pending.
