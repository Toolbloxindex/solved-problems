# Finite verification

Run the following from the root of the extracted replay archive. The programs use the Python 3.14.4 standard library. The field table lists the extension degree and the primitive polynomial, with the coefficient of degree j in bit j.

```sh
sha256sum -c SHA256SUMS
nice -n 10 /usr/bin/python3 -B code/zero_runs.py data/fields.csv > zero-runs.out
diff -u data/zero-runs.csv zero-runs.out
nice -n 10 /usr/bin/python3 -I -B redteam-1/check.py > independent.out
diff -u redteam-1/independent.txt independent.out
```

The first check uses a degree-budget dynamic program and computes all mixed coefficient orbit counts by exact trace arithmetic for the 13 primitive polynomials in the field table. The output is a 52-row CSV of exact maxima. The separate checker tests the Laurent norm count directly and enumerates trace words at degrees 3 through 8. Its text output records the verified window lengths, recurrence checks and cutoff controls. The accompanying timing record gives the measured elapsed times. The finite checks corroborate the analytic proof.
