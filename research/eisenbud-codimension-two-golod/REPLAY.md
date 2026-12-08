# Verification replay

The archive contains two independent checks of finite examples and the two
universal matrix transcriptions. The complete proofs are in the paper.
Human specialist review and Lean formalization remain pending.

From the extracted directory, run the following using CPython 3.14.4.

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -B code/verify_stage2.py | cmp - data/stage2/replay.jsonl
nice -n 10 python3 -I -B code/redteam_stage2_f2.py | cmp - data/stage2/independent.jsonl
```

The first JSONL stream records the integer matrix products and shifts, the
two-variable fiber enumeration over the fields of two and three elements,
and the comparison of the depth-one Betti numbers over the rationals and
those two finite fields. The independent stream records the degree
ranges, product and triple tests, and detected positive obstructions.
The checker reconstructs quotient spaces and Koszul differentials from
the listed input generators. Timings are recorded separately.

Text is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
Code is licensed under [Apache-2.0](LICENSE-APACHE-2.0.txt).
