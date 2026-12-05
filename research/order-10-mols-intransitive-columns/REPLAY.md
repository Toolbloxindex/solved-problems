# Replay the intransitive column cases

Extract the sources archive and work from its root. The checkers and input files are under `code/`, `redteam-5/` and `data/stage5/`.

```sh
nice -n 10 sha256sum -c data/stage5/SHA256SUMS
nice -n 10 python3 -I code/stage5_check_inventory.py data/stage5
nice -n 10 g++ -std=c++20 -O3 -march=native -Wall -Wextra -Wpedantic code/stage4_verify.cpp -o verify-stage5
for certificate in data/stage5/[34]-*.tree; do
  nice -n 10 ./verify-stage5 full "${certificate%.tree}.maps" "$certificate" || exit
done
```

The inventory should give 24 classes. Full replay should accept 11 trees with 4,978,597 nodes in total. The negative controls and direct-overlay search are documented in [the independent review](REDTEAM-5.md). The checker verifies the exact-cover branch. The order-three branch uses McKay, Meynert and Myrvold's published census. See [the proof](PROOF.md) for the reduction and scope.
