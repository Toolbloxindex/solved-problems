# Exact-Arithmetic Replay Log: `davenport-incidence-identities`

- **Verifier:** `verify_davenport_incidence.py`
- **SHA-256 (`verify_davenport_incidence.py`):** `e276b866ab33570c506386a341e46210f3a82d7b5709318f7d932f44b9880aac`
- **SHA-256 (`paper.pdf`):** `7d83881c755fbd980ce9696a5d47ae226321a6b2fb317b0ec199f78ad1e4a857`
- **Imports:** `fractions`, `itertools`, `math` (Python 3.10+ standard library only)
- **AST audit:** `0` floating-point literals, `0` `ast.Div` nodes, `0` `ast.Assert` nodes

## Isolated Replay Commands

```bash
unset PYTHONPATH
prlimit --as=235000000:235000000 python3 -I -B verify_davenport_incidence.py > out_normal.txt
prlimit --as=235000000:235000000 python3 -I -B -O verify_davenport_incidence.py > out_opt.txt
cmp out_normal.txt out_opt.txt
sha256sum out_normal.txt
```

## Verified Output (byte-identical in normal and `-O` modes)

- **SHA-256 (`stdout`):** `ee81950188f2f3c3bdbc58acc1d4d8d9a147a6636203e79dbb93938d63d8fc03`
- **Runtime / Peak RSS:** `0.71 s` normal / `0.73 s` `-O`, `15,284 KiB` peak RSS under `235 MB` `RLIMIT_AS`
