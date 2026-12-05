# Replay of the score-14 certificate

Run from the root of the unpacked computational archive.  The reused campaign Python sources match `18b257e`. Use Python 3.14.4 with assertions enabled. Both inventory commands regenerate all maps, quota counts, and feasible disk inputs. The disk commands use different assembly and port-join tests. The cyclic-word run supplies an independent one-tree predicate for the conditioned traversal.

```bash
sha256sum -c p1s9/COMPUTATION.SHA256SUMS
mkdir -p p1s9/replay/expected
tar -xzf p1s9/score14-certificates.tar.gz -C p1s9/replay/expected
negami_baseline=$(/usr/bin/python3 -I -B -c 'import json; print(json.load(open("/var/lib/conjecture-bridge-send/meter.json"))["windows"][0]["remaining"])')
negami_deadline=$(( $(date +%s) + 10800 ))
negami_args=(--baseline "$negami_baseline" --deadline "$negami_deadline")
nice -n 10 /usr/bin/python3 -I -B p1s9/assess.py count-first p1s9/replay/inventory.json "${negami_args[@]}"
nice -n 10 /usr/bin/python3 -I -B p1s9/assess.py verify p1s9/replay/verified-inventory.json "${negami_args[@]}"
nice -n 10 /usr/bin/python3 -I -B p1s9/conditioned.py ears p1s9/replay/inventory.json p1s9/replay/ear-conditioned.jsonl "${negami_args[@]}"
nice -n 10 /usr/bin/python3 -I -B p1s9/conditioned.py ears-word p1s9/replay/inventory.json p1s9/replay/ear-word.jsonl "${negami_args[@]}"
nice -n 10 /usr/bin/python3 -I -B p1s9/case_probe.py p1s9/replay/verified-inventory.json p1s9/replay/ear-glued.jsonl --mode ears "${negami_args[@]}"
nice -n 10 /usr/bin/python3 -I -B p1s9/check_receipts.py p1s9/replay/inventory.json p1s9/replay/verified-inventory.json p1s9/replay/ear-conditioned.jsonl p1s9/replay/ear-glued.jsonl --compare p1s9/replay/expected/ear-replay.jsonl
cmp p1s9/replay/inventory.json p1s9/replay/expected/inventory.json
cmp p1s9/replay/ear-conditioned.jsonl p1s9/replay/ear-word.jsonl
cmp p1s9/replay/ear-conditioned.jsonl p1s9/replay/expected/ear-conditioned.jsonl
cmp p1s9/replay/ear-glued.jsonl p1s9/replay/expected/ear-glued.jsonl
```

The archive stores the primary inventory and the common conditioned decision file once because their alternate runs reproduced the bytes. `ear-replay.jsonl` is the 854-case inverse-contour prefix. The full inverse-contour traversal is available in `case_probe.py` with `--mode ears-inverse`. The runtime guards use the campaign plan, shared meter, and available host memory.

An inventory case is keyed by core fold, zero-based marked-map index, zero-based color expansion, and face occupancy. `records_sha256` hashes each `[case_key, four_source_factor_counts]` JSON row with compact separators and a trailing newline in inventory order. Disk inputs use the order of positive labels $1,2,3$ and source labels $0,-1,-2,-3$, omitting $-p$ for label $p$. A mask uses bit $3v+p-1$ for port $(v,p)$. A decision records the masks for every tested face and any accepted join. In the conditioned file, the last face is represented by its projection counts and the join field. An empty required face or the absence of a consistent product excludes the entire case.

To run the independent spot solver, use `nice -n 10 python3 -I -B redteam-9-work/spot_test.py p1s9/replay/expected` and then rerun the same command with `--controls`.

For a replay outside the lab, use Linux with at least 6 GiB available memory. Set `negami_baseline=0` instead of reading the lab meter, and keep the deadline. Prefix the three stage programs with `replay-offline.py` (for example `python3 -I -B replay-offline.py assess.py count-first p1s9/replay/inventory.json "${negami_args[@]}"`). The wrapper changes only the resource guard. Run `check_receipts.py` directly.
