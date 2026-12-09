# Arithmetic replay

The written proofs are in the paper. These two Python 3.14.4 programs check the finite-field interpolation and the quadratic coefficients independently. They use the standard library only and produce plain-text transcripts. From the extracted replay archive, run

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -I -B code/check_class9.py | diff -u data/class9-check.txt -
nice -n 10 python3 -I -B code/redteam2_check.py | diff -u data/redteam2-independent.txt -
```

The first computation checks the six coefficients by a direct bracket sum and a tensor product calculation, and checks the interpolation averages and polarization scalar. The second expands noncommuting words for the linear sum and checks the quadratic term in a different basis. A zero exit from each command verifies the recorded output. Each program takes less than a second on the Linux x86-64 release machine. The article does not depend on a group catalogue or an exhaustive search.

Text and transcripts are CC BY 4.0. Code is Apache-2.0. OpenAI Codex developed the proof, both arithmetic replays and their exposition in separate sessions on 9 December 2026.
