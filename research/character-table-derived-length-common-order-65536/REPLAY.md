# Replay the exact finite controls

Use GAP 4.15.1 and Python 3.14.4. From the unpacked archive, run

```sh
sha256sum -c SHA256SUMS
nice -n 10 gap -A -q -T code/stage4-controls.g > gap.out
diff -u data/gap-expected.txt gap.out
nice -n 10 python3 -I -B code/redteam4-check.py > python.out
diff -u data/python-expected.txt python.out
```

The GAP script checks graded matrix commutators, linear-character orbit
examples and restriction norm ratios in a Sylow 2-subgroup of the symmetric
group on 16 letters. The independent Python script uses exact arithmetic to
check actions on four abelian group presentations and commutator signs in
unitriangular matrix groups. Its cyclic-factor example is a negative control.
The general order bounds follow from the written proof.

The text and PDF are licensed CC BY 4.0. The control scripts are licensed
Apache-2.0. See the accompanying licence files.
