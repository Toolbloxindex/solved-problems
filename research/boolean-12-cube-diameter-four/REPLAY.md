# Replay the diameter-four certificates

The Boolean cube uses the Hamming distance. The written proof reduces each weight parity to one of three covering graphs. The replay verifies finite assignments and certificates. It does not formalize the mathematical reduction.

From the extracted archive or the GitHub edition, run with Python 3 (the release used CPython 3.14.4). The checkers need only the standard library.

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -I -B code/check_cert.py 12
nice -n 10 python3 -I -B code/check_cert.py 11
nice -n 10 python3 -I -B redteam-1/independent.py
```

The two dimension-12 proofs contain 1 and 63 RUP additions. The independent support-based checker rebuilds both DIMACS clause lists and all three coloring domains in each dimension and independently enumerates compatible maximal four-layers. In dimension 12 it checks 4,972 layers in the triangle branch and 12 in the branch with no triangle through zero. It also rejects a forced monochromatic anchor. The pinned review independently verified the four proof traces with DRAT-trim at commit `2e3b2dc0ecf938addbd779d42877b6ed69d9a985`.

Text and PDF are licensed CC BY 4.0. Checking code is licensed under Apache-2.0.
