# Replay the three-negative-full-twist theorem

Unpack the certificate archive in an empty directory. Use Linux x86-64 with AVX2, Bash, GNU coreutils, GNU C++ 15.2.0 and Python 3.14.4 (the recorded toolchain). Both original manifests and the verification provenance are included. From the archive root, make a **local replay marker** for the unchanged campaign runners, then verify the source and receipt checksums.

```sh
printf '%s\n' '---' 'status: active' 'stage: 3' '---' > PLAN.md
sha256sum -c --quiet data/stage3/SHA256SUMS
sha256sum -c --quiet data/stage2/SHA256SUMS
STAGE3_WORKERS=4 nice -n 10 bash code/stage3_replay.sh quick
STAGE3_WORKERS=4 nice -n 10 bash code/stage3_replay.sh full
nice -n 10 bash code/stage2_replay.sh full
```

The length-41 runs produce 550 receipts per cover with the anchor, counts and zero double agreements. The full command compares all receipts byte for byte. The full length-29 dependency checks 46 receipts. Run the jobs sequentially. The quick check reproduces the controls, exact witness coefficients and independent class counts.

For the independently written verifier, recreate the recorded alternate evaluation points and compare the replay to the independent totals.

```sh
mkdir -p cache/redteam3-fresh
sed 's/A1=11,A2=13/A1=19,A2=23/' redteam-3/diagram_scan.cpp > cache/redteam3-fresh/diagram_scan_alt.cpp
nice -n 10 g++ -std=c++17 -O3 -mavx2 -o cache/redteam3-fresh/diagram-scan cache/redteam3-fresh/diagram_scan_alt.cpp
nice -n 10 python3 -I redteam-3/fresh/run_alt.py 41 3 21 4 1200
nice -n 10 python3 -I redteam-3/fresh/count_shards.py
nice -n 10 python3 -I redteam-3/fresh/witness_alt.py
```

Expected full result at split 21: 1,171,626,047,996 forms, 571,630,412,625 knot forms, 69,739,611 first agreements, zero double agreements, 968 tested shards including empty ones. Check the per-class totals against `redteam-3/fresh/diagrams-41.log`. The polynomial witness agrees on 87 HOMFLYPT and 43 Jones coefficients. The length-17 proof and independently computed version are documented at DOI 10.5281/zenodo.24862208. The length-29 version is DOI 10.5281/zenodo.24865902.

Text and PDF are CC BY 4.0. Code is Apache-2.0. See the accompanying license files.
