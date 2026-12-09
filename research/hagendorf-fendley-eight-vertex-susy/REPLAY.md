# Verify the transfer calculation

Run from the extracted archive with Python 3.14.4. The proof applies to all odd lengths. The finite computations corroborate the local identity, transfer factorization and sample spectral inclusions.

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -I -B code/check_local_identity.py
nice -n 10 python3 -I -B code/check_finite.py --max-characteristic 13 --max-witness 15
nice -n 10 python3 -I -B code/check_slater.py
nice -n 10 python3 -I -B redteam-1/check_transfer.py
```

Compare the outputs with `data/local-identity.txt`, `data/finite-extended.jsonl`, `data/slater.txt` and `redteam-1/check_transfer.txt`, respectively. Ignore `cpu_seconds` in the finite JSON output. The reference scripts check the commutator identity coefficientwise, the exact integer polynomial quotients and modular transfer ranks, and the finite Slater eigenvectors. The independent script uses integer interpolation and a direct contraction of the transfer entries against a twisted-shift resolvent calculation.
