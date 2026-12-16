# Reproduction Receipt: `cvrp-carp-mdcvrp-bounds`

## Verifier Metadata

- **Script:** `verify_cvrp_bounds.py` (1,333 lines, Python standard library `collections`, `fractions`, `functools`, `gc`, `itertools`, `math`, and `random` only; 0 float literals/conversions, 0 `ast.Div` true divisions, 0 `assert` statements; runs 100% standalone in any directory)
- **Script SHA-256:** `0b889ebffc8f37499c9e52c8758cb5d139b857f1434afb8de54644b8dc0992f4`
- **Stdout SHA-256:** `f35dfefcc9dfa3bac4086b05d61b9e742fb7a80e6a00f8aa0867b180d89a45bc`
- **Preprint PDF SHA-256:** `a50f0cb996bdc2601be982954e2e7c70a7c4a165bc630263083a239db90aaa03`

## Reproduction Commands

```bash
prlimit --as=235000000:235000000 python3 -I -B verify_cvrp_bounds.py
prlimit --as=235000000:235000000 python3 -I -B -O verify_cvrp_bounds.py
```

## Recorded Results (Python 3.14.4)

- Normal mode: exit code `0`, wall time `49.94s`, peak RSS `23,556 KiB`.
- Optimized `-O` mode: exit code `0`, wall time `50.22s`, peak RSS `23,508 KiB`.
- Byte-identical stdout across both runs (`cmp` exit code `0`).

## Certified Checks (`0` failures)

1. All exact rational parameter identities for Sections 4-7 (`m = 2..7` maxima, special-route Eq. (4), class M margin, class E Eq. (8) & `5/2 - 10^{-19}` weights, multi-depot `11/3`, Toeplitz rank, and `10/3 - 10^{-46}` balance).
2. `110` reduced quota transitions with `84` exact tree interpolations, `32,869` directed prize out-tree calls (`4,366` cycle contractions), `3,246` leg tests, `228` squared-weight packing moves, and `3` marker joins across grid cells.
3. `1,076` finite CVRP/CARP instances (`316` single-depot whole including `200` arc inputs, `200` each of multi-depot whole/split/unit, and `80` each of single-depot split/unit), checking every internal lemma invariant against exact brute-force DP optima.
