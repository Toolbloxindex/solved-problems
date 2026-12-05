# Replay the census bounds and the ten torsion-only certificates

The unchanged Stage 7 result and its independent review are `CENSUS-TORSION-WITNESSES.md` and `REDTEAM-7.md`. The paper calls their Theorems A and B Theorems 1 and 2. Run from the extracted archive root. The release manifest covers the approved bytes, both sets of checkers and their evidence.

```sh
nice -n 10 sha256sum -c SHA256SUMS
nice -n 10 sha256sum -c data/stage7/SHA256SUMS
mkdir -p replay-output
nice -n 10 python3 -B code/stage7_verify.py algebra
```

The candidate and independent files use different binding representations. Compare their row names and validate the ten controls with the commands below.

```sh
nice -n 10 python3 -c 'import json; from pathlib import Path; a,b=(json.loads(Path(p).read_text()) for p in ("data/stage7/candidate-coverage.json", "data/redteam7/independent-coverage.json")); assert set(a)==set(b) and len(a)==250'
PYTHONPATH=.scratch/deps nice -n 10 python3 -B data/redteam7/verify_signs.py > replay-output/independent-signs.jsonl
cmp replay-output/independent-signs.jsonl data/redteam7/independent-signs.jsonl
```

The algebra command regenerates files under `data/stage7`. Keep a pristine extraction for manifest verification. The RUP and DPLL replay uses Python 3.14.4. The independent Boolean replay uses CaDiCaL from python-sat 1.9.dev25. The topology replay uses SnapPy 3.3.2 and low-index 1.3. Use an environment with these packages, or place them under `.scratch/deps` as shown.

Place the public file `conjecture_data.tar` from [Dunfield's Harvard Dataverse deposit, v1.0](https://doi.org/10.7910/DVN/LCYXPO) at `.scratch/dunfield.tar`. Fetch it under the archive's own terms. Check its SHA-256 before use. The original paper's certificate archive is supplied as a nested archive with the version 1.0 replay instructions and can rederive the earlier 177 rows. Its SHA-256 is `26c158adc9a605ba7b3cb931c31aeb70477dcd3b2bd7b322273b76aa9cf2b594`. The exact replayed coverage file from that version is included at the path expected by the Stage 7 scripts.

```sh
printf '%s\n' '52d6309c00254188a54cd5e84d245f71064657a27b97523b34bc06fe3a3df14e  .scratch/dunfield.tar' | nice -n 10 sha256sum -c -
cmp data/stage6/coverage.json release-6/.archive-check/replay-output/coverage.json
PYTHONPATH=.scratch/deps nice -n 10 python3 -B code/stage7_verify.py topology --screen > replay-output/writer-topology.jsonl
PYTHONPATH=.scratch/deps nice -n 10 python3 -B data/redteam7/verify_census.py > replay-output/independent-census.jsonl
cmp replay-output/independent-census.jsonl data/redteam7/independent-census.jsonl
PYTHONPATH=.scratch/deps nice -n 10 python3 -B data/redteam7/verify_precedence.py > replay-output/precedence-spot.jsonl
cmp replay-output/precedence-spot.jsonl data/redteam7/precedence-spot.jsonl
```

The independent census summary should give 307,301 total rows, 177 from version 1.0, 250 current additions, and lower bounds of 111,367 and 191,516. The independent sign summary should give 204 certificates, including the ten named torsion-only certificates. To rerun the 131-parent selector, extract `conjecture_data/floer/final_data/QHSpheres.csv.bz2` to `.scratch/QHSpheres.csv.bz2` and use the selector in the approved result. Discovery requires Glucose4. The result uses the archived Floer classifications and trusts SnapPy's presentation and triangulation extraction. The article explains the written reduction and the preceding proofs of individual rows.
