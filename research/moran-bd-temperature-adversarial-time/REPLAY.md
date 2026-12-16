# Independent Verification Replay

The bundled standalone Python 3 standard-library script `verify_moran_amplifiers.py` (517 lines, zero floating-point literals or calls, zero true-divisions, zero `assert` statements) certifies every symbolic identity, exact rational linear solve (with explicit zero-residual substitution back into the unscaled integer rows), polynomial sign certificate, 5-variable order-3 determinant expansion, and exhaustive all-fitness small-graph exclusion in the paper.

## Cryptographic Checksums

- `paper.pdf`: `a9fe6c17fca1d34bf7b45e8503665064542cf148001b4113e4fc19796275123e`
- `verify_moran_amplifiers.py`: `66cb7adb2180f524bfa2125b9e842e202c33881bea758dda0a0ccd4b2d64c28d`

## Replay Command

Run in both standard mode and `-O` mode under a strict virtual-address-space cap:

```bash
prlimit --as=235000000:235000000 python3 -I -B verify_moran_amplifiers.py
prlimit --as=235000000:235000000 python3 -I -B -O verify_moran_amplifiers.py
```

## Recorded Independent Replay

- **Normal mode:** exit `0`, wall time `4.12s`, peak RSS `19.5 MiB` (`19,984 KiB`), output SHA-256 `4bda9bbe085f28c0f6f18370c49d9ad7da6f38b5b01956fa5915f940f4f56545`.
- **`-O` mode:** exit `0`, wall time `4.59s`, peak RSS `19.6 MiB` (`20,096 KiB`), byte-identical output SHA-256 `4bda9bbe085f28c0f6f18370c49d9ad7da6f38b5b01956fa5915f940f4f56545`.
- **Additional independent audit cross-checks:** Un-lumped 254-state dense linear solves of both 8-vertex unweighted temperature amplifiers match the exact rational outputs to `< 1e-15`; 60 randomized strongly connected weighted digraphs (orders 3 to 5, half with self-loops, across 4 beneficial fitness values) confirmed Theorem 1, Proposition 2.1, and Eq. (3) with 0 violations.
