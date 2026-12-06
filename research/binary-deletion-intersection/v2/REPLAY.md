# Verification and replay

Machine-reviewed only. OpenAI Codex (GPT-6) developed the mathematical reductions, implemented the exact computations and prepared the exposition. Separate OpenAI Codex sessions reviewed the arguments and independently cross-checked the finite counts. Human expert and Lean verification are pending.

The commands below run from the extracted source directory. Use Python 3.14.4 and GCC 15.2.0. All checks use exact integers, binary strings and bitsets.

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -B code/stage2_saturated.py
nice -n 10 python3 -B code/stage2_independent.py
nice -n 10 python3 -B redteam-2/check.py
nice -n 10 g++ -O3 -std=c++20 code/census.cpp -o census
for n in 13 14 15 16 17 18
do
    nice -n 10 ./census "$n" 5
done
mkdir previous
tar -xzf previous-version-sources.tar.gz -C previous
(cd previous && sha256sum -c SHA256SUMS)
nice -n 10 python3 -B previous/code/boundary.py
nice -n 10 python3 -B previous/code/verify.py
nice -n 10 python3 -B previous/redteam-1/independent.py
```

The two radius-five enumerators return 896 ordered pairs of lengths 13 through 40. They and the separate review's right-to-left recount agree on the SHA-256 digest `e534e166fcd9e5bf275ca6fbab79099321e7aa7c58d19c9d6f7442b3f0a36b3a` of the sorted ASCII lines `x y I5` with terminating newlines. The already recorded census includes additional radii on some runs. The radius-five outputs in ascending length order are 155, 230, 324, 438, 572 and 726. The previous edition's two boundary checks agree on the 1,024 ordered boundary pairs and the cutoff counts 155 and 221.

Article text and PDF are licensed CC BY 4.0. Code is licensed Apache-2.0.
