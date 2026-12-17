# Standalone Exact-Arithmetic Replay: `crnt-planar-hilbert-limit-cycles`

This archive bundles the standalone pure-Python exact-arithmetic verifier `verify_crnt_hilbert_4cycles.py` for:

> Tomas Correia, *Certified Limit Cycles in Planar Chemical Reaction Networks: Three-Reaction Systems, Deficiency-One Quadrangles, and Trimolecular Oscillations* (17 December 2026).

## Verification Scope

`verify_crnt_hilbert_4cycles.py` uses only the Python standard library (`fractions`, `hashlib`, `itertools`, `math`, `sys`), with:
- 0 floating-point or complex constants
- 0 raw-integer true-division (`/`) AST nodes
- 0 `assert` statements (so `-O` cannot skip any check)
- 0 external input files or network access

It certifies all finite steps of Theorems 1, 2, and 3 and Proposition 9.2:
1. Complete 90-rate reversible trimolecular realization and outward-rounded rectangle divergence enclosure for the attracting ellipse (`W^a(3) >= 1`).
2. 512-bit outward-rounded dyadic interval Krawczyk contractions and full-box leading-focal enclosures for all seven cases (`B4`, `B5`, `B6`, `Q2`, `Q3`, `Q2R`, `C`).
3. Fresh high-precision (`P_f = 512 * max(m) + 320`) interval verification of every rational witness, five-reaction integer lifts (`B4`--`B6`), nonnegative integer complexes and positive rational rates (`Q2`, `Q3`), and complete 90-rate reversible trimolecular realization (`C`, `W(3) >= 10`, `M(3) >= 10`, `S(3) >= 10`).
4. Exact rational verification of every uniform annulus majorant (including geometric ratio `256 * eps`) and exact interpolation of the quadratic identities in Proposition 9.2.

## Isolated Replay Commands

Run in a fresh directory containing only `verify_crnt_hilbert_4cycles.py`:

```bash
prlimit --as=235000000:235000000 python3 -I -B verify_crnt_hilbert_4cycles.py > out_normal.txt
prlimit --as=235000000:235000000 python3 -I -B -O verify_crnt_hilbert_4cycles.py > out_opt.txt
cmp out_normal.txt out_opt.txt
sha256sum verify_crnt_hilbert_4cycles.py out_normal.txt
```

To inspect every rational witness parameter and exact hexadecimal reaction rate:

```bash
python3 -I -B verify_crnt_hilbert_4cycles.py --rates
```

## Reference SHA-256 Digests

- `verify_crnt_hilbert_4cycles.py`: `e11ea900f313451e1a1f1915686743a2559331d9192bb2ac8b13bd84f0adfa2f`
- Expected stdout (`38` lines, `1,807` bytes, exit code `0`, `0` bytes stderr, identical in normal and `-O` modes): `66f6f773a033e578f1cc09f3d56b100e9ba7a6ab90a8c3946dd323603ac25acf`
