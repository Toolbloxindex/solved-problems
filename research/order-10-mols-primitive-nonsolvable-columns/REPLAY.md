# Replay the common-fixed-column certificates

Extract the Zenodo sources archive and work from its root. The full Stage 5 and 6 digest manifests are included. The Stage 4 dependencies are the checker and the `full-9` input, tree and logs. Verify those four `full-9` files against the included original Stage 4 manifest.

```sh
nice -n 10 sha256sum -c data/stage5/SHA256SUMS
nice -n 10 sha256sum -c data/stage6/SHA256SUMS
awk '$2 ~ /^data\/stage4\/full-9\./' data/stage4/SHA256SUMS | nice -n 10 sha256sum -c
nice -n 10 python3 -I code/stage6_check_imprimitive.py data/stage6
nice -n 10 python3 -I code/stage6_affine.py
nice -n 10 python3 -I code/stage5_check_inventory.py data/stage5
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic code/stage4_verify.cpp -o verify-columns
for input in data/stage6/imprimitive/*.tree data/stage5/[34]-*.tree data/stage4/full-9.tree; do
  case "$input" in
    data/stage6/*) maps="data/stage6/$(basename "$input" .tree).maps" ;;
    *) maps="${input%.tree}.maps" ;;
  esac
  nice -n 10 ./verify-columns full "$maps" "$input" || exit
done
```

Expect 66 marked classes in the Stage 6 inventory and 24 classes in Stage 5. Full replay covers 23 Stage 6 trees with 1,501,977 nodes, 11 Stage 5 trees with 4,978,597 nodes and the Stage 4 tree with 21,459,456 nodes. The independent replays, round-trip comparisons and direct-overlay implementation are documented in [REDTEAM-6.md](REDTEAM-6.md). The published McKay–Meynert–Myrvold census supplies the order-three branch. [Readable proof](PROOF.md)
