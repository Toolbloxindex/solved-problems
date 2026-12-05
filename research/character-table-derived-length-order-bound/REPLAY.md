# Replaying the exact controls

Use GAP 4.15.1 with SmallGrp 1.5.4. The controls were run serially on
x86-64 (Intel Core i5-10400). From the unpacked archive, run

```sh
sha256sum -c SHA256SUMS
nice -n 10 gap -A -q -T code/stage3-controls.g > stage3.out
diff -u data/stage3-controls.txt stage3.out
nice -n 10 gap -A -q -T code/redteam3-check.g > independent.out
diff -u data/independent-controls.txt independent.out
```

The expected output files are exact mathematical transcripts. Their final
lines are `STAGE3_CONTROLS_OK` and `REDTEAM3_CHECK_OK`. The first run
took about 25 seconds in the recorded preparation run. The independent
program builds a finite lift, checks the strict index hypothesis and tests a
fixed-point-free action and the order arithmetic. The bounds in the paper
follow from the written proof.
