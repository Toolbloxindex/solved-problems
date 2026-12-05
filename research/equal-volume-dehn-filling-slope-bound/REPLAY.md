# Replay

Run these commands from the extracted archive root. The following checks use standard Python and the included receipts.

~~~sh
sha256sum --status -c SHA256SUMS
nice -n 10 python3 -I -B code/redteam5_volume.py
nice -n 10 python3 -B code/stage6_verify.py --scalar-only
nice -n 10 python3 -I -B data/redteam6/independent_scalar.py
nice -n 10 python3 -I -B code/stage6_status.py
~~~

Compare the scalar outputs and the roster, pending and excluded counts to data/stage6/summary.json and data/redteam6. The status check uses exact rational endpoint arithmetic. The independent ledger replay also compares the raw exceptional list. After obtaining .work/dv-13199928 as described in INPUTS.md and confirming its hash, run the following command.

~~~sh
nice -n 10 python3 -I -B data/redteam6/independent_ledger.py
~~~
 Cusp and closed-filling verification use SageMath 10.10, SnapPy 3.3.2 and Regina 7.4.1 as described in the [detailed replay](data/stage6/REPLAY.md). See [public inputs](INPUTS.md) for downloads and hashes. The ledger’s geometry depends on the marked input, exact orientation bookkeeping and the cited geometric theorems.

To expand the candidate pairs, use the detailed replay’s stage6_candidates.py --expand command on a caps shard in the pinned Sage environment. Five shards cover the full stratum. Restrict to the names in data/stage6/finite-ledger-pending.txt for the 17,951 parents awaiting comparison. The exact reversing witness is in data/stage6/reflections.json. The two ambiguous cases and the independent replay of all cusp tests are recorded in data/redteam6/independent-parent-summary.json and the five parent shards.

The original full sweep and parent replay workers contain a budget guard for their campaign environment. For a separate local replay, use an adapted copy with a local deadline and working-directory guard. The archived scripts and receipt hashes identify the computation as run. The standalone scalar and receipt checks above use the archive alone. The raw exceptional-list replay uses the public input and can run offline once it is obtained.

To rebuild the S199 article, put the live record’s metadata.json by the .tex file and run the archived paper-template/build.sh with the archive root and the --render-only flag. The metadata and PDF carry the released version DOI and the SHA-256 of the companion archive.
