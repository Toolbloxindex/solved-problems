# Standalone Exact-Arithmetic Replay: Inverse KL First-Index Turan Failures and Modular-Restriction Inverse Z Log-Concavity

## Script

- **File:** `verify_inverse_kl.py` (Python 3 standard library `functools`, `itertools`, `math` only)
- **SHA-256:** `308a04e6d1b811aba3a7d18a3a412c6019e39497e1d3ae1bd31c10c89b22a208`
- **AST Discipline:** `0` floating-point or complex literals, `0` raw-integer true divisions (`ast.Div`), `0` `assert` statements, `0` external files.

## Commands

Run from an isolated directory containing only `verify_inverse_kl.py`:

```bash
prlimit --as=235000000:235000000 python3 -I -B verify_inverse_kl.py
prlimit --as=235000000:235000000 python3 -I -B -O verify_inverse_kl.py
```

## Expected Output

Both normal and `-O` runs exit with status `0`, `0` bytes on stderr, and byte-identical `26`-line, `1,919`-byte stdout (`SHA-256 bad490e69753c7516aca7bd98955140496d3d14816bf9aefc1b0aae0808aaa24`) ending in `PASS`.
