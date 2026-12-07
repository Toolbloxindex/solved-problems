# Replay of the 1.413 chord-quadrilateral bound

The written reduction uses Schubr's fixed-base formula, Vígh's two starting enclosures, Schwarz et al.'s support alignment, and Werner's illumination body. The new checks retain the endpoints of the third midpoint section and share the illumination-area budget of opposite support vertices when their joining segment meets the inner polygon. The chord directions used to exhibit a small enclosure come from actual extreme vertices or boundary edges of the input polygon. The arbitrary parallelograms used in the proof test minimality of the normalization.

The exact replay uses CPython 3.14.4 and `fractions.Fraction` on an Intel Core i5-10400. Only diagnostic displays convert numbers to floating point. The certificate consists of the deterministic rational subdivision and its leaf comparisons. The controls include the determinant identities, a non-supporting full cap leg, the two distinct support budgets on a square, and comparisons with direct midpoint-trapezoid areas. The independent review replayed the full cover in about nine minutes and checked its geometric primitives with separately written exact rational probes. A separate implementation of the full cover, human expert checking and Lean kernel verification remain outstanding.

```sh
nice -n 10 /usr/bin/python3 -IB -u code/verify_stage11.py --controls
nice -n 10 /usr/bin/python3 -IB -u code/verify_stage11.py \
  --factor 1.413 --bands 32 --depth 16 --steps 7 --slope-depth 2 \
  --start-slab 0 --stop-slab 16
nice -n 10 /usr/bin/python3 -IB -u code/verify_stage11.py \
  --factor 1.413 --bands 32 --depth 16 --steps 7 --slope-depth 2 \
  --start-slab 16 --stop-slab 24
nice -n 10 /usr/bin/python3 -IB -u code/verify_stage11.py \
  --factor 1.413 --bands 32 --depth 16 --steps 7 --slope-depth 2 \
  --start-slab 24 --stop-slab 28
nice -n 10 /usr/bin/python3 -IB -u code/verify_stage11.py \
  --factor 1.413 --bands 32 --depth 16 --steps 7 --slope-depth 2 \
  --start-slab 28 --stop-slab 30
nice -n 10 /usr/bin/python3 -IB -u code/verify_stage11.py \
  --factor 1.413 --bands 32 --depth 16 --steps 7 --slope-depth 2 \
  --start-slab 30 --stop-slab 31
nice -n 10 /usr/bin/python3 -IB -u code/verify_stage11.py \
  --factor 1.413 --bands 32 --depth 16 --steps 7 --slope-depth 2 \
  --start-slab 31 --stop-slab 32
sha256sum -c SHA256SUMS
```

The replay archive includes the exact inputs, the log at `data/stage11-verification.txt`, and `SHA256SUMS` for the shipped files. The individual slab counts agree with the independent replay. The code imports routines proved with a smaller inner square and an earlier comparison threshold. The square lies inside the retained square, the smaller comparison threshold is conservative, and every area budget uses the current factor.

Third-party Lean provenance: [truth-mines/kuperberg-quadrilateral-bound, MIT](https://github.com/truth-mines/kuperberg-quadrilateral-bound/tree/efedbaef187eac5f86743b8cc293614285b26679).

OpenAI Codex (GPT-6 family) assisted derivation, implementation and exposition. Claude Opus independently reviewed the proof and replay. The text and PDF are licensed CC BY 4.0, and the replay code is licensed Apache-2.0.
