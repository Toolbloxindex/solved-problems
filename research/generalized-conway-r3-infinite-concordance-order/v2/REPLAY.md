# Replaying the Stage 7 certificates

The archive includes the reviewed written proof, the independent AI review, the computational inputs and outputs, and a checksum manifest. It also includes the earlier proof dependencies used by the frozen manuscript. The frozen manuscript’s private-status header records its state on submission for review. This edition has since received independent AI review. Human expert verification and Lean formalization remain pending.

From the extracted archive root, use Python 3.14 and run the commands below serially. The wrapper only replaces the campaign-specific budget function with a local 900-second deadline. Its mathematical code is unchanged. The two reductions share the marked dotted Frobenius model. The exact numerical checks cover finite inputs, while the written proof supplies the infinite-parameter arguments.

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -I -B replay.py stage7_horizontal 2 3 4 5 6 7 8 9 10 11 12 | cmp - data/stage7-horizontal-pivots.jsonl
nice -n 10 python3 -I -B replay.py stage7_replay --geometry | cmp - data/stage7-geometry.json
nice -n 10 python3 -I -B replay.py stage5_tangle --r 6 -1 -2 -3 -4 | cmp - data/stage7-r6-tangle.jsonl
nice -n 10 python3 -I -B replay.py stage7_replay | cmp - data/stage7-r6-quotient.jsonl
nice -n 10 python3 -I -B redteam-7/raw_horizontal.py 2 3 | cmp - redteam-7/raw-horizontal.log
```

The review logs record the independent raw-cube computation and the replay of the archived $r=3,4,5$ certificates. The certificate records and primary references are linked in the proof. Text and PDF are CC BY 4.0 and the archived computational code is Apache-2.0.
