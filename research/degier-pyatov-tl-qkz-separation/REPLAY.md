# Exact verification replay

Use Python 3.14.4. The programs use the standard library and exact arithmetic.

```sh
sha256sum -c SHA256SUMS
python3 -I -B code/check_trapezoid_signs.py | diff -u verification/coefficients.txt -
python3 -I -B code/check_independent.py | diff -u verification/independent.txt -
```

The first program compares the full coefficient maps at two finite-field parameter tuples. The second reconstructs the tile word independently. Its inputs include a rational specialization and an exact finite-field specialization. The stored text gives the inputs, case counts and output. The symbolic proof establishes the all-size identities.
