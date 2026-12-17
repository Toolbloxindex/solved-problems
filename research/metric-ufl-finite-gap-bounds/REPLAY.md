# Standalone Exact-Arithmetic Replay: Sharp Second-Order Bounds for Metric Facility Location

## Script

- **File:** `verify_ufl_bounds.py` (`1,064` lines, Python 3 standard library `fractions`, `itertools`, `math` only)
- **SHA-256:** `b0de80d1f2cad00427267bd004631d21b72eb007f38f782976dae69782b18db3`
- **AST Discipline:** `0` floating-point or complex literals, `0` raw-integer true divisions (`ast.Div`), `0` `assert` statements, `0` external files.

## Commands

Run from an isolated directory containing only `verify_ufl_bounds.py`:

```bash
prlimit --as=235000000:235000000 python3 -I -B verify_ufl_bounds.py
prlimit --as=235000000:235000000 python3 -I -B -O verify_ufl_bounds.py
```

## Expected Output

Both normal and `-O` runs exit with status `0`, `0` bytes on stderr, and byte-identical `35`-line, `1,419`-byte stdout (`SHA-256 f734b4c1048c24c8174a8bb81bf46992ffcfe603cebc3ccd57320f84a05c3e2b`) ending in `All checks passed`.
