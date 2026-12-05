# Replay for the C₅,ₙ concordance-order theorem

The archive contains the approved manuscript, independent NO GAP review, the computational paths and their exact finite outputs. The written proof derives the infinite family from the finite checks. Human expert verification and Lean formalization remain pending.

## Exact finite replay

From the extracted archive root, use Python 3.14.4 and its standard library.

```sh
nice -n 10 sha256sum --check data/stage6-sha256.txt
nice -n 10 python3 -I -B code/stage6_verify.py > replay.json
cmp replay.json data/stage6-verification.json
nice -n 10 python3 -I -B code/stage6_verify.py --diagrams | cmp - data/stage6-diagrams.json
nice -n 10 python3 -I -B redteam-6/boundary.py | cmp - redteam-6/boundary.log
nice -n 10 python3 -I -B redteam-6/jones.py | cmp - redteam-6/jones.log
nice -n 10 python3 -I -B regenerate.py columns | cmp - data/stage6-columns.jsonl
nice -n 10 python3 -I -B regenerate.py five-box | cmp - data/stage6-tangle.jsonl
nice -n 10 python3 -I -B regenerate.py review | cmp - redteam-6/seed_replay.log
```

The YUI JSON Lines records contain the PD digest, generator bigradings and the sparse differential and action entries in scalar-plus-marked-dot coordinates. The five-box JSON Lines records contain paths `[h,q,dim,rank(E),rank(E²)]`. The verifier compares both implementations in each bidegree and checks the saved surjectivity minors. The inherited key `breadth_at_s_1_to_8` contains four entries for this stage, at s = 1, 2, 3, 4. The separate integer bracket replay also checks s = 5 and 6. The crosswalk receipt records the prior literature and census check.

## Regenerate the YUI matrix exports

Use Rust 1.96.0 and Cargo. The supplied backend builder fetches the pinned YUI archive and verifies its checksum. Absolute scratch output is local to the extracted archive.

```sh
nice -n 10 bash code/build_backend.sh
patch .scratch/yui/lib-kh/src/tng/sano_reducer.rs < code/stage4-cut.patch
cp code/stage4_cut.rs .scratch/yui/lib-kh/examples/lts_stage4_cut.rs
nice -n 10 cargo build --jobs 2 --locked --release --example lts_stage4_cut \
  --manifest-path .scratch/yui/Cargo.toml -p yui-kh
nice -n 10 python3 -I -B regenerate.py yui
```

The portable replay uses the same archived mathematical code. The managed campaign invocations retain the live meter and deadline checks documented in the frozen proof and review. Paper and text use CC BY 4.0, campaign code uses Apache-2.0, and YUI is a separate MIT-licensed dependency. [Pinned YUI source](https://github.com/taketo1024/yui/tree/5fa6f2765db65763297a3497c6e5a03d07cf50fd)
