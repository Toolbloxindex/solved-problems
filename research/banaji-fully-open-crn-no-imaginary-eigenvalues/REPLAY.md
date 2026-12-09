# Exact rational spot checks

These finite checks supplement the written proof. Extract the replay archive and run

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -I -B code/redteam_2.py
```

The script uses Python's standard-library rational arithmetic. It checks all 1,792 integer matrices with entries from −4 through 4 having the strict sign pattern in Lemma 2, using exact witnesses for the two positive outflow subtractions. It uses Fourier–Motzkin elimination to screen 987 small reaction supports in each kinetic case. It also checks boundary sign patterns and an example with two initially coincident imaginary pairs in a four-species feedforward system. Compare the output with `verification.txt`. The paper's mathematical proof is analytic.
