# Fold 22 computation replay

Run from the campaign root, or from the root of the unpacked certificate archive, on Linux with Python 3.14.4 and assertions enabled. The mathematical drivers use only the standard library. The replay below writes into a fresh output directory and uses the offline wrapper to substitute a wall-clock guard for the campaign's shared meter and steering guards. The runs in the lab used the live guard in `p1s9/assess.py` throughout. The two inventory modes reproduce the same map codes and case keys. The disk receipts check exact coverage of those keys, then report the two search orders' decisions.

```bash
mkdir -p p1s10/replay
stage_deadline=$(( $(date +%s) + 10800 ))
for method in hall matching; do
  nice -n 10 python3 -I -B p1s10/replay-offline.py inventory.py "$method" "p1s10/replay/$method" \
    --baseline 0 --deadline "$stage_deadline" || exit
  for file in maps.json cases.jsonl summary.json; do
    cmp "p1s10/hall/$file" "p1s10/replay/$method/$file" || exit
  done
done
for shard in 0 1 2; do
  output="condition-$shard.jsonl"
  nice -n 10 python3 -I -B p1s10/replay-offline.py disks.py condition p1s10/replay/hall \
    "p1s10/replay/$output" --shards 3 --shard "$shard" --baseline 0 --deadline "$stage_deadline" || exit
  cmp "p1s10/$output" "p1s10/replay/$output" || exit
done
nice -n 10 python3 -I -B p1s10/replay-offline.py disks.py glue p1s10/replay/hall \
  p1s10/replay/glue-15.jsonl --scores 15 --baseline 0 --deadline "$stage_deadline" || exit
cmp p1s10/glue-15.jsonl p1s10/replay/glue-15.jsonl || exit
for shard in 0 1; do
  output="glue-16-$shard.jsonl"
  nice -n 10 python3 -I -B p1s10/replay-offline.py disks.py glue p1s10/replay/hall \
    "p1s10/replay/$output" --scores 16 --shards 2 --shard "$shard" \
    --baseline 0 --deadline "$stage_deadline" || exit
  cmp "p1s10/$output" "p1s10/replay/$output" || exit
done
nice -n 10 python3 -I -B p1s10/check_receipts.py p1s10/replay > p1s10/replay/receipts.json || exit
cmp p1s10/receipts.json p1s10/replay/receipts.json || exit
nice -n 10 python3 -I -B p1s10/replay-offline.py check_ports.py p1s10/replay \
  --baseline 0 --deadline "$stage_deadline" > p1s10/replay/explicit-ports.jsonl || exit
cmp p1s10/explicit-ports.jsonl p1s10/replay/explicit-ports.jsonl || exit
nice -n 10 python3 -I -B p1s10/replay-offline.py disks.py word p1s10/replay/hall \
  p1s10/replay/word-sample.jsonl --shards 8 --shard 5 --baseline 0 --deadline "$stage_deadline" || exit
cmp p1s10/word-sample.jsonl p1s10/replay/word-sample.jsonl || exit
```

A case key consists of core fold, zero-based marked-map index, zero-based color expansion index, and the occupancies in bounded-face order. Each receipt either names a required disk with no embedding or records the join test's work. The two algorithms can give different valid rejection reasons for a case. In the conditioned search, the product count is restricted to pairwise-disjoint earlier masks and the projection count is restricted further to allocations covering the necessary ports. In the unconditioned search, the product count is restricted to pairwise-disjoint masks from all faces. Such a product fails only when it leaves a required interior port unused. The checksums identify the recorded bytes. The proof uses the replay and its correspondence with the written reduction.

The published score-14 input and archive are available in the prior release. Use the `--scores 14` flag to regenerate its maps and case keys and replay the conditioned disks. Stage 10 added the Hall feasibility test and traversal drivers. The map, coloring and disk routines used from earlier stages are included in the archive under their original paths.

In the original run the independent matching replay completed maps 0–4,299 serially and finished the zero-case tail using four disjoint half-open index ranges to reduce wall time. The archive preserves these actual traces. Run `python3 -I -B p1s10/check_receipts.py p1s10 --inventory-matching` to check their gap-free coverage and compare their case keys with the Hall inventory. The serial replay above is equivalent and can be run without the range option.

Check the original members with `sha256sum -c p1s10/ARCHIVE.SHA256SUMS`. The release package retains those bytes and adds the checked result, independent review and its selected evidence, and licence files.
