# Replay the binary deletion-intersection counts

From the unpacked source directory, run the following with Python 3.14.4. The programs use exact integer arithmetic.

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -I -B code/boundary.py
nice -n 10 python3 -I -B code/verify.py
nice -n 10 python3 -I -B redteam-1/independent.py
```

The expected logs are in `data/boundary.txt`, `data/witness-profile.txt` and `redteam-1/independent.txt`. The two length-eight counts are 155 and 221, and the boundary coefficient differences are 2, 3 and 2 at indices 5, 6 and 7. The independent program uses retained-coordinate combinations, explicit subsequence sets, and a separate inclusion–exclusion recurrence. The infinite family follows from the written proof and its finite boundary table. Human expert verification and Lean verification are pending.

Text and PDF are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Python code is licensed under [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
