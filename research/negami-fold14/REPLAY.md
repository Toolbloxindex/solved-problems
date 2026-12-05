# Fold 24 computation replay

Run in the root of the unpacked certificate archive on Linux with Python 3.14.4 and assertions enabled. The mathematical drivers use only the standard library. The offline wrapper substitutes a deadline for the live lab's meter and steering guards. It leaves the algorithms and inputs unchanged. All outputs below go into a new `replay` directory. Run the searches serially or keep at most six computations active.

```bash
set -e
nice -n 10 sha256sum -c SHA256SUMS
nice -n 10 sha256sum -c p1s15/SHA256SUMS
mkdir -p replay
replay_deadline=$(( $(date +%s) + 10800 ))
run() { nice -n 10 python3 -I -B replay-offline.py "$@" --baseline 0 --deadline "$replay_deadline"; }
for method in hall matching; do
  run p1s11/inventory.py "$method" "replay/map-$method" --scores 17 --maps-only
  cmp "replay/map-$method/maps.json" p1s11/hall/maps.json
done
run p1s11/inventory.py hall replay/hall --scores 17 --maps-from replay/map-hall/maps.json
for name in maps.json cases.jsonl summary.json; do
  cmp "replay/hall/$name" "p1s11/hall/$name"
done
run p1s10/disks.py condition replay/hall replay/reference17.jsonl --scores 17
cmp replay/reference17.jsonl p1s15/reference17.jsonl
run p1s14/profile.py replay/hall replay/chart17.jsonl
cmp replay/chart17.jsonl p1s15/chart17-replay.jsonl
gzip -n -c replay/chart17.jsonl > replay/chart17.jsonl.gz
run p1s15/forced_ports.py replay/chart17.jsonl.gz replay/forced17.jsonl --chart-survivors
cmp replay/forced17.jsonl p1s15/forced17.jsonl
run p1s15/propagate.py replay/forced17.jsonl replay/propagate17.jsonl
cmp replay/propagate17.jsonl p1s15/propagate17.jsonl
nice -n 10 python3 -I -B p1s15/verify.py controls > replay/controls.log
cmp replay/controls.log p1s15/controls.log
nice -n 10 python3 -I -B p1s15/verify.py run > replay/coverage.json
cmp replay/coverage.json p1s15/coverage.json
nice -n 10 python3 -I -B redteam-15-work/verify_review.py > replay/review-coverage.json
cmp replay/review-coverage.json redteam-15-work/review-coverage.json
```

The archived decisive traversals each cover all 35,486 case keys. A case key records core fold, zero-based marked-map index, zero-based coloring index, and bounded-face occupancies in order. The conditioned decision records give an empty earlier disk or the counts of disjoint earlier masks and final quota-compatible projections. A `witness` field would record a join. There are no joins. The Boolean chart stream marks failures. The mandatory-port stream either identifies the impossible port or records `null` for a surviving case. The support stream records the final six failures with their quota or disk obstruction.

For the explicit slot matchings and independent boundary reconstruction, replay the half-open ranges below. The fast tail checks reconstruct every hundredth map and the initial map of each range as controls. The archived full primary inventory and the separate matching route use a common marked-map order.

```bash
for range in '0 3256' '3256 6130'; do
  set -- $range
  run p1s11/inventory.py matching "replay/quota-$1" --scores 17 \
    --maps-from p1s11/hall/maps.json --map-range "$1" "$2"
  for name in cases.jsonl summary.json; do
    cmp "replay/quota-$1/$name" "p1s15/quota-$1/$name"
  done
done
for range in '6130 8563' '8563 10026'; do
  set -- $range
  run p1s15/quota_tail.py "replay/fast-$1" "$1" "$2"
  for name in cases.jsonl summary.json; do
    cmp "replay/fast-$1/$name" "p1s15/fast-$1/$name"
  done
done
run p1s15/measure.py p1s11/hall p1s14/score17.jsonl.gz replay/score17.jsonl
cmp replay/score17.jsonl p1s15/score17.jsonl
```

The [independent review](REDTEAM-15.md) explains the separate packing program and the tests on shared endpoints and cyclic interval ranks. The archive retains the exact reviewed proof and linked independent evidence. The [structural supplement](STRUCTURAL-15.md) gives the full cyclic-interval construction and propagation proof. [Version 5](https://doi.org/10.5281/zenodo.24852498) supplies the intrinsic exclusions through score 16 and their replayable certificates.
