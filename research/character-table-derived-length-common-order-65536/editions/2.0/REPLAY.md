# Replay the exact finite controls

Use GAP 4.15.1 with SmallGrp 1.5.4 and Python 3.14.4. From the unpacked controls archive, run

```sh
sha256sum -c SHA256SUMS
nice -n 10 gap -A -q -T code/stage5-controls.g > ratios.txt
nice -n 10 gap -A -q -T code/stage5-automorphisms.g > automorphisms.txt
nice -n 10 python3 -I -B code/redteam5-check.py > independent.txt
diff -u expected/ratios.txt ratios.txt
diff -u expected/automorphisms.txt automorphisms.txt
diff -u expected/independent.txt independent.txt
```

The exact outputs specify the finite checks. The universal bounds follow from the written proofs. The text and PDF are licensed CC BY 4.0. Code is licensed Apache-2.0.
