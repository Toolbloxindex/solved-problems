# Replaying the order-31 census

Run from the campaign directory. Both final binaries apply the sibling-leaf orbit rule to their respective audited order-30 implementations. `patch -o` writes the derived source to the working directory. [Orbit argument](ORBIT-RULE.md) · [Compiler and binary hashes](environment.log) · [Build hashes](build.log)

```sh
mkdir -p .scratch/verify-order31
patch -p0 -o .scratch/verify-order31/partition-orbits.cpp < stage5/orbits.patch
patch -p0 -o .scratch/verify-order31/search-orbits.cpp < stage5/primary-orbits.patch
nice -n 10 g++ -std=c++20 -O3 -march=x86-64-v3 -Wall -Wextra -Wpedantic \
    .scratch/verify-order31/search-orbits.cpp -o .scratch/verify-order31/search-orbits
nice -n 10 g++ -std=c++20 -O3 -march=x86-64-v3 -Wall -Wextra -Wpedantic \
    .scratch/verify-order31/partition-orbits.cpp -o .scratch/verify-order31/partition-orbits
nice -n 10 python3 -B -I stage2/controls.py --primary .scratch/verify-order31/search-orbits \
    --independent .scratch/verify-order31/partition-orbits
nice -n 10 python3 -B -I stage5/spotcheck.py .scratch/verify-order31/partition-orbits
nice -n 10 python3 -B -I stage5/spotcheck.py .scratch/verify-order31/search-orbits \
    --mode centered-fast-audit
```

For a completed residue, replace `17` in the commands below with any archived residue for the specified method. The transcript digest drops the final elapsed-time field and preserves the rest byte for byte. The resulting SHA-256 should match `deterministic_sha256` for the specified method and residue in the receipt. The baseline pilot archives use the unpatched sources, `code/search.cpp` and `stage2/partition.cpp`, with the same compiler flags. [Pilot receipt](pilot/frontier31.json)

```sh
nice -n 10 .scratch/verify-order31/search-orbits 31 3 3 30 0 17 64 centered-fast-audit \
    > .scratch/verify-order31/primary17.tsv
nice -n 10 .scratch/verify-order31/partition-orbits 31 3 3 30 0 17 64 audit \
    > .scratch/verify-order31/independent17.tsv
nice -n 10 python3 -B -I - <<'PY'
import hashlib
from pathlib import Path
for method in ('primary', 'independent'):
    path = Path('.scratch/verify-order31') / f'{method}17.tsv'
    body, last = path.read_bytes().rstrip(b'\n').rsplit(b'\n', 1)
    assert last.startswith(b'done\t')
    print(method, hashlib.sha256(body + b'\n' + last.rsplit(b'\t', 1)[0] + b'\n').hexdigest())
PY
```

For the packaged full run, the following verifies archive member digests, canonical root-tree uniqueness, coefficients, modulus coverage and summary counters. Pass a separate writable work directory because the checker extracts each archive for readback. A `frontier31.json` receipt uses the same command with `--frontier` and lists the residues actually audited. [Coverage checker](../stage2/certify.py)

```sh
nice -n 10 python3 -B -I stage2/certify.py check 31 --directory stage5 \
    --work .scratch/verify-order31
```
