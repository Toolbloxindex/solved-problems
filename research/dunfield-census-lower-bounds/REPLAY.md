# Replaying the Dunfield census lower bounds

The approved theorem and review are `CENSUS-LOWER-BOUND.md` and `REDTEAM-6.md`. Run from the archive root with Python 3.14.4. `data/stage6/coverage.json` names the 177 additional census rows and their certificates. The original Stage 6 manifest covers the writer's inputs and outputs. `SHA256SUMS` also covers the independent scripts and evidence.

```sh
sha256sum -c SHA256SUMS
sha256sum -c data/stage6/SHA256SUMS
mkdir -p replay-output
PYTHONHASHSEED=0 nice -n 10 python3 -B code/stage6_replay.py \
  --inventory data/stage6/expanded-inventory.json --tags first expansion \
  --replay replay-output/writer-algebra.jsonl --coverage replay-output/coverage.json
cmp replay-output/writer-algebra.jsonl data/stage6/replay.jsonl
cmp replay-output/coverage.json data/stage6/coverage.json
nice -n 10 python3 -B code/stage6_controls.py > replay-output/controls.txt
cmp replay-output/controls.txt data/stage6/controls.txt
nice -n 10 python3 -B data/redteam6/check_algebra.py > replay-output/independent-algebra.jsonl
cmp replay-output/independent-algebra.jsonl data/redteam6/independent-algebra.jsonl
```

For topology, use SnapPy 3.3.2 and low-index 1.3, and place `conjecture_data.tar` from [Dunfield's Harvard Dataverse deposit, v1.0](https://doi.org/10.7910/DVN/LCYXPO) at `.scratch/dunfield.tar`. The outer archive SHA-256 is `52d6309c00254188a54cd5e84d245f71064657a27b97523b34bc06fe3a3df14e`. The companion archive includes the saved public Dataverse metadata for the independent check. Verify the download before extracting the two single files.

```sh
printf '%s\n' '52d6309c00254188a54cd5e84d245f71064657a27b97523b34bc06fe3a3df14e  .scratch/dunfield.tar' | sha256sum -c -
tar -xOf .scratch/dunfield.tar conjecture_data/floer/final_data/QHSpheres.csv.bz2 > .scratch/QHSpheres.csv.bz2
tar -xOf .scratch/dunfield.tar conjecture_data/quickdisorder/check_proof/proofs.tar.bz2 > .scratch/proofs.tar.bz2
PYTHONHASHSEED=0 nice -n 10 python3 -B code/stage6_binding.py --screen > replay-output/writer-binding.jsonl
cmp replay-output/writer-binding.jsonl data/stage6/binding-replay.jsonl
nice -n 10 python3 -B data/redteam6/check_binding.py > replay-output/independent-binding.jsonl
cmp replay-output/independent-binding.jsonl data/redteam6/independent-binding.jsonl
```

The writer validates the group-word derivations, cyclic nonidentity witnesses and sign formulas by replaying the compact RUP traces. The separate algebra checker reconstructs the formulas and solves them by DPLL. The two topology checks validate the slope markings and census joins. For discovery, the optional solver is Glucose4 from python-sat 1.9.dev25. The external census and SnapPy remain inputs to the computation. Their own licensing terms apply.
