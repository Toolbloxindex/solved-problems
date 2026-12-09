# Exact symbolic replay

Extract the replay archive and run from its root.

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -I -B code/order_five_jets.py |
  cmp - data/stage2-order-five-jet.json
```

Python 3.14.4 uses standard-library integer and rational arithmetic.
The order-five calculation returns 669 monomials with positive integer
coefficients whose sum is 3432. The JSON also includes an exact
order-seven comparison. The article proves the uniform bound analytically
and describes the independently recomputed cross-check.
