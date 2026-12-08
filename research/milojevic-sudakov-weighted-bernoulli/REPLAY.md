# Exact finite diagnostics

The Python standard-library script enumerates four-color assignments, calculates residual tail masses with integers and compares the two finite sampling laws using rational arithmetic. The independent AI reviewer wrote and ran this check. The written proof establishes the unbounded-dimensional claim.

From the extracted replay directory run:

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -IB code/redteam_verify.py | diff -u expected.txt -
```

The expected output is included as plain text. The release replay used Python 3.14.4 on one logical CPU of an Intel Core i5-10400 and took about one second. The code is Apache-2.0. Human specialist review and Lean kernel verification are pending.
