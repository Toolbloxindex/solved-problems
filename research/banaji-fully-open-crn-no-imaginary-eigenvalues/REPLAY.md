# Replay

These checks accompany *Periodic orbits with everywhere Hurwitz Jacobians in fully open reaction networks* by Tomás Correia. The codes use the Python standard library and were replayed on CPython 3.14.4. The orbit-existence proof for the path is analytic. The two path checks recompute its averaged displacement by different exact methods. The planar checks are finite sanity checks for the written proof. The three-species code checks a finite rational certificate on regions covering the full translated concentration domain.

Run from the root of the extracted archive.

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -I -B code/check_stage4.py
nice -n 10 python3 -I -B code/redteam_4.py
nice -n 10 python3 -I -B code/redteam_2.py
nice -n 10 python3 -B code/counterexample.py
```

Compare the planar output with `data/planar-verification.txt` and the three-species JSON with `data/counterexample.json` after removing the `wall_seconds` field. The path checks verify the three averaged displacement eigenvalues exactly as 3/16, -3/16 and -3/8.

OpenAI Codex (GPT-6, December 2026) assisted with the mathematics, implementation and replay. The code is Apache-2.0. The accompanying text is CC BY 4.0.
