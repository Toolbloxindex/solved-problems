# Exact examples

The written proof uses elementary calculus. This replay checks examples independently of the general argument. From the extracted replay directory, run with CPython 3.14.4.

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -I -B code/certify.py | cmp - data/examples.json
```

The checker uses Python's `fractions.Fraction` for exact rational evaluation of the flux equation and for sign checks on isolating intervals. Its complete JSON output matches `data/examples.json`. The recorded exact-example run took 0.02 seconds on an Intel Core i5-10400.
