# Replay the word checks

Use Python 3.14.4 and its standard library. Run from this archive’s root.

```sh
nice -n 10 python3 -B code/stage3_words.py
nice -n 10 python3 -I -B code/redteam3_words.py
```

The first command expands 33,282 conjugate factors across 129 cases. The second reconstructs the peripheral words from the source presentation, tests 192 pairs of slopes and verifies independently found inverse-pairing witnesses. The finite replays check the algebra. The written proof supplies the arbitrary-$n$ argument and cites Clay–Lu for the topology and order detection.

The approved manuscript is SHA-256 `a4f676ab2a6e9c63131f60280104405baa5e90ee899b7f831bafded5c66b42cd` and the independent review is SHA-256 `f7ea0e897035b0d2744115de08b558ecb7501b80ea7954fec4935194bd561eaf`. Both are included verbatim as evidence from before publication. Review and AI provenance are in those files and in `metadata.json`.
