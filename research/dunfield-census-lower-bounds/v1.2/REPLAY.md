# Replay the census bounds and the two closed intervals

The archive contains both approved input documents, the writer and independent checkers, and the version 1.1 certificate archive pinned by the independent checker. Run from a fresh extracted archive root. The writer replays regenerate outputs under `data/stage8`. Keep a pristine extraction for manifest verification.

```sh
nice -n 10 sha256sum -c SHA256SUMS
nice -n 10 sha256sum -c data/stage8/SHA256SUMS
nice -n 10 python3 -B code/stage8_replay.py --offline first closure short
```

Place the public file `conjecture_data.tar` from [Dunfield's Harvard Dataverse deposit, v1.0](https://doi.org/10.7910/DVN/LCYXPO) at `.scratch/dunfield.tar` under the archive's own terms. The metadata is included. Python 3.14.4 runs the RUP and family checks. The independent check also uses SnapPy 3.3.2 and python-sat 1.9.dev25, with MiniSat 2.2. The discovery code additionally uses low-index 1.3. Install or provide these packages in your local environment. The commands below show the optional local dependency path.

```sh
printf '%s\n' '52d6309c00254188a54cd5e84d245f71064657a27b97523b34bc06fe3a3df14e  .scratch/dunfield.tar' | nice -n 10 sha256sum -c -
nice -n 10 python3 -B code/stage8_families.py --offline
PYTHONPATH=.scratch/deps nice -n 10 python3 -B code/stage8_binding.py --offline
PYTHONPATH=.scratch/deps nice -n 10 python3 -B data/redteam8/check.py
```

Expect 97 sign cores, 13,779 premises and 1,300 RUP additions in the writer replay. The independent check reports 307,301 census rows, 427 prior additions, 78 new rows, lower bounds of 111,445 and 191,594, and the four endpoints. Its randomized-walk gluing evidence can differ in path details. It checks the identities combinatorially. The Dunfield archive supplies hyperbolicity, distinctness and Floer inputs. The checks use SnapPy's group and marking extraction.
