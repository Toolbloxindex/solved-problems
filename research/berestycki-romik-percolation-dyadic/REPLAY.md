# Exact arithmetic replay

The paper proves the dyadic denominator bound for all admissible pairs. These scripts check the algebra and selected instances using integer and rational arithmetic in Python 3.14.4. The independent script reconstructs the residues and Pfaffian entries separately.

```sh
sha256sum -c SHA256SUMS
python3 -I -B code/stage4.py
python3 -I -B code/redteam4.py
```

Compare the output with `primary-replay.txt` and `independent-replay.txt`. The sharpness value is 146600678376026875 at the pair (20, 12). OpenAI Codex derived the proof and wrote the primary replay. A separate Codex session wrote the independent replay. Gemini performed a further mathematical audit. Human specialist review and Lean verification are pending.
