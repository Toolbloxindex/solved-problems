# Exact-Arithmetic Replay Log: `gmas-complex-balanced-stability`

- **Verifier:** `verify_gmas_stability.py`
- **SHA-256 (`verify_gmas_stability.py`):** `e39aa0191b59fb4252c6075847f70ef8e33c5218137e511977d0072008b49665`
- **SHA-256 (`paper.pdf`):** `71568c579811b4b5fd76f61643876527ecdba3b06dd881db0629b8945197a4f3`
- **Imports:** `fractions`, `itertools` (Python standard library only)
- **AST audit:** `0` floating-point/complex literals, `0` `ast.Div` nodes, `0` `ast.Assert` nodes

## Isolated Replay Commands

```bash
unset PYTHONPATH
prlimit --as=235000000:235000000 python3 -I -B verify_gmas_stability.py > out_normal.txt
prlimit --as=235000000:235000000 python3 -I -B -O verify_gmas_stability.py > out_opt.txt
cmp out_normal.txt out_opt.txt
sha256sum out_normal.txt
```

## Verified Output (byte-identical in normal and `-O` modes)

- **SHA-256 (`stdout`):** `05d5b708a994dd3f5fee5ab64e9920c0c48d704cc1f32a60851d17012e92c236`
- **Runtime / Peak RSS:** `0.23 s` wall, `< 15 MB` peak RSS under `235 MB` `RLIMIT_AS`

```text
CHECK 1 PASS: Lemma 0.2 and Theorem 2.2 verified across 60 directed 2-, 3-, and 4-cycles (with ties).
CHECK 2 PASS: Proposition 1.4 (delta=1, 4 complexes, exactly 2 cycles) verified.
CHECK 3 PASS: Theorem 1 certifies MR2024 Example 26 (n=4, s=2) without sign-symmetry.
CHECK 4 PASS: Theorem 2.3 equivalence verified on 760 integer triangles (93 True, 667 False, 0 discrepancies) + 4-level hierarchy.
CHECK 5 PASS: Theorem 3.1 symbolic 9-variable identity and R^4 rank-3 cascade verified.
CHECK 6 PASS: Theorem 3.2 P-matrix, direct det(mu I+M), transversality +1/2, and Q(zeta) l1 = (-1/7)*sqrt(3) verified.
CHECK 7 PASS: Theorem 4.2 universal P-matrix, transversality -1, l1(0) = (+1/24)*sqrt(2), and omega*l1(0) = 1/4 verified.
ALL 7 EXACT VERIFICATION SUITES PASSED WITH ZERO ERRORS.
```
