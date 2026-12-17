# Standalone Exact-Arithmetic Replay: Transposition Diamond-Norm Bound v2.0 (0.6578)

## Script

- **File:** `verify_transposition_alpha.py` (`619` lines, Python 3 standard library `fractions`, `functools`, `itertools`, `math` only)
- **SHA-256:** `7496a284fa8a4d7f2a6029a6e30692e0efa1ab6ba071c89f38a7a68812e96bc3`
- **AST Discipline:** `0` floating-point or complex literals, `0` raw-integer true divisions (`ast.Div`), `0` `assert` statements, `0` external files.

## Commands

Run from an isolated directory containing only `verify_transposition_alpha.py`:

```bash
prlimit --as=235000000:235000000 python3 -I -B verify_transposition_alpha.py
prlimit --as=235000000:235000000 python3 -I -B -O verify_transposition_alpha.py
```

## Expected Output

Both normal and `-O` runs exit with status `0`, `0` bytes on stderr, and byte-identical `19`-line, `1,092`-byte stdout (`SHA-256 dddf2a5e72e334458345f1e66c88bde8a1d64b43d19a894d8d09f3c7afaa6caf`):

```text
square test all upper 0.6578 PASS
noncommuting and scalar identities PASS
trace and residual identities PASS
tensor index identities d=2 to 6 PASS
d 3 upper 0.63275 intervals 15 depth 11 PASS
d 4 upper 0.64568 intervals 17 depth 12 PASS
d 5 upper 0.65122 intervals 103 depth 12 PASS
d 6 upper 0.65402 intervals 53 depth 14 PASS
scalar 3 upper 0.63664 PASS
scalar 4 upper 0.64642 PASS
scalar 5 upper 0.65164 PASS
scalar 6 upper 0.65465 PASS
scalar all upper 0.66196 PASS
d 2 Fourier ratio in [0.500000000000000000000000000000, 0.500000000000000000000000000001] fixed witness SDP PASS
d 3 Fourier ratio in [0.577350269189625764509148780501, 0.577350269189625764509148780502] fixed witness SDP PASS
d 4 Fourier ratio in [0.603553390593273762200422181052, 0.603553390593273762200422181053] fixed witness SDP PASS
d 5 Fourier ratio in [0.615536707435050680514058115207, 0.615536707435050680514058115208] fixed witness SDP PASS
d 6 Fourier ratio in [0.622008467928146215587907723584, 0.622008467928146215587907723585] fixed witness SDP PASS
PASS exact certificates. Analytic steps are in PROOF.md.
```
