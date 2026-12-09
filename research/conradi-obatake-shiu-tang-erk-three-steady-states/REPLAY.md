# Exact rational replay

Extract the replay archive and run `sha256sum -c SHA256SUMS`, followed by `nice -n 10 python3 -IB code/verify.py`. The checker was run with Python 3.14.4. Compare the deterministic JSON proof checks and witness data with the included `data/replay.json`. Timing fields may vary. The uniform upper bounds follow from the written proof. The code checks the stated witness and validates the reduction on rational inputs.
