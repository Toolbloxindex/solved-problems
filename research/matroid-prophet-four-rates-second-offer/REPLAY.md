# Exact-Arithmetic Replay Log: `matroid-prophet-four-rates-second-offer`

- **Verifier:** `verify_matroid_prophet.py`
- **SHA-256 (`verify_matroid_prophet.py`):** `99c22f73d6fc9d266602e997eb29e1a271c2f9ffb06e43fa76bca52037d56756`
- **SHA-256 (`paper.pdf`):** `f52386b7f9a9c76223e63a9d58e9a3951257c5081a67c6a67f7770d8dd9b3bf3`
- **Imports:** `fractions`, `itertools`, `math` (Python standard library only)
- **AST audit:** `0` floating-point literals, `0` `ast.Div` / `ast.FloorDiv` nodes, `0` `ast.Assert` nodes

## Isolated Replay Commands

```bash
unset PYTHONPATH
prlimit --as=235000000:235000000 python3 -I -B verify_matroid_prophet.py > out_normal.txt
prlimit --as=235000000:235000000 python3 -I -B -O verify_matroid_prophet.py > out_opt.txt
cmp out_normal.txt out_opt.txt
sha256sum out_normal.txt
```

## Verified Output (164 bytes, byte-identical in normal and `-O` modes)

- **SHA-256 (`stdout`):** `363c65866b085dbb837cc1961b4da04ad9046e2f4597a66ea14221b4a9b51b27`
- **Runtime / Peak RSS:** `0.17 s` normal / `0.16 s` `-O`, `13,428 KiB` peak RSS under `235 MB` `RLIMIT_AS`

```text
IID 35 cases, 44 Bernstein leaves, tail and hinges OK
General 6 Bernstein leaves, endpoint and margins OK
K4 all 256 ordered basis pairs and layer deficits OK
PASS
```
