# Exact finite cross-checks

Verify the supplied files with `sha256sum -c SHA256SUMS`, then run these serially from the extracted archive root with Python 3.14.

```sh
nice -n 10 python3 -B code/primitive.py --bound 12 --bound 16 --bound 24
nice -n 10 python3 -B code/crosscheck.py
nice -n 10 python3 -B redteam-1/check_primitive.py
```

The rank logs are JSON Lines. In each descending weight tuple, rows enumerate numerator degrees starting at zero. Each row gives the source dimension, the ranks of the three multiplication maps described in the paper, and the primitive dimension. The direct checker expands Frobenius on signed monomials and uses column relations and power ranks. The odd characteristic witness gives a cycle and a functional over the prime field. The independent enumeration checks 791 prime-weight pairs and 8,256 weight degrees. See the paper for the unrestricted symbolic proof and the verification limits.

The replay uses original project code under Apache-2.0. OpenAI Codex (GPT-6, serving variant unspecified) developed the computations. A separate Codex session wrote the direct checker and reviewed the mathematical proof.
