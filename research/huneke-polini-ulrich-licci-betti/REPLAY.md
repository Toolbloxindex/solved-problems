# Finite verification

Run the following commands at the root of the extracted replay archive.

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -I -B code/verify_stage2.py | diff -u data/stage2-verification.txt -
nice -n 10 python3 -I -B redteam-2/check.py | diff -u redteam-2/independent.txt -
```

The Python 3.14.4 programs replay the finite arithmetic. The first uses Laurent-polynomial multiplication. The independently written check uses least-common-multiple relations on monomial generator images and also checks a nonreduced collision in characteristics 2, 3 and 101. The geometric arguments are in the written proof. Human specialist review and Lean formalization remain pending.

The file `RESULT-2.md` supplies the exact nine input rows from the tangent-difference table in a format read by the arithmetic checker.
