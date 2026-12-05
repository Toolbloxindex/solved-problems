# Replay the finite checks

Use Python 3.14 or later and run these commands from the extracted source directory.

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -Bu code/stage4_audit.py | diff -u data/stage4-residual.csv -
nice -n 10 python3 -Bu code/stage4_audit.py --checks | diff -u data/stage4-checks.txt -
nice -n 10 python3 -Bu code/redteam4_check.py | diff -u data/redteam4-check.txt -
```

Check the pipeline results with `set -o pipefail` in Bash. The two exact extension counters agree on the eleven residual inputs. The separate color-word checker verifies the counts independently, tests boundary cases and computes the beta moment. These checks cover finite instances and support the written all-orders proof. Human expert and Lean verification are pending.

The Python code is released under Apache-2.0. The edition text and PDF are released under CC BY 4.0.
