# Standalone Exact-Arithmetic Replay

## Environment

- Python 3 standard library only (`array`, `base64`, `collections`, `functools`, `itertools`, `math`, `zlib`).
- Zero floating-point constants, zero raw-integer true divisions (`ast.Div`), zero `assert` statements, zero external data files.
- Script SHA-256 (`verify_qudit_magic.py`): `f5ac0035de685979f3473740b0e5769e7b2136f66960d56dd196348e75953b5e`.

## Commands

```bash
prlimit --as=235000000:235000000 python3 -I -B verify_qudit_magic.py
prlimit --as=235000000:235000000 python3 -I -B -O verify_qudit_magic.py
```

## Expected Output

Both modes exit with code `0`, `0` bytes on stderr, peak RSS ~`168.7 MiB` (`~84-91s` wall time), and byte-identical `18`-line, `847`-byte stdout (SHA-256 `f5376efdcb90617f6dbc654e0b2d6821623d98316bbcc714b6cf3b1878a689a1`) ending with:

```text
verified exact degree 20 identity in all 10328 coordinates
PASS  two qutrits  minimum Pi2 = 17/81
```
