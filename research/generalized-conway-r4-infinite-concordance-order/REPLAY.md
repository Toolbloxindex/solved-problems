# Replay for the C₄,ₙ concordance-order theorem

The archive preserves the approved proof and NO GAP review byte for byte. It contains the twelve YUI matrix exports, the five-box Frobenius computation, the independent rank and comparison-window tests, and the additional YUI tie-order checks. The written proof explains why the finite results imply infinite smooth concordance order for every nonzero twist and obstruct same-sign sums.

## Exact finite replay

From the extracted archive root, use Python 3.14.4 and its standard library.

```sh
nice -n 10 sha256sum --check data/stage5-sha256.txt
nice -n 10 python3 -I -B code/stage5_verify.py > replay.json
cmp replay.json data/stage5-verification.json
nice -n 10 python3 -I -B regenerate.py five-box > five-box.jsonl
cmp five-box.jsonl data/stage5-tangle.jsonl
nice -n 10 python3 -I -B regenerate.py review > review.jsonl
cmp review.jsonl redteam-5/spotcheck.jsonl
```

The separate rank routine reuses the five-box diagram-to-matrix construction. Its extra case at n = −13 and comparisons at the support seam test the written argument. The extra YUI runs share the pinned backend and change the crossing order. Human expert verification and Lean formalization remain pending.

## Diagram-to-matrix regeneration with YUI

With Rust 1.96.0 and Cargo, build from the pinned YUI snapshot using the supplied script, which checks the source archive digest. Then apply the reviewed patch in the private checkout and build the cut-tangle example.

```sh
nice -n 10 bash code/build_backend.sh
patch .scratch/yui/lib-kh/src/tng/sano_reducer.rs < code/stage4-cut.patch
cp code/stage4_cut.rs .scratch/yui/lib-kh/examples/lts_stage4_cut.rs
nice -n 10 cargo build --jobs 2 --locked --release --example lts_stage4_cut \
  --manifest-path .scratch/yui/Cargo.toml -p yui-kh
nice -n 10 python3 -I -B regenerate.py yui
```

This regenerates the twelve principal cut-tangle exports and the three reverse-order exports. On the managed campaign host, the original commands in STAGE-5-PROOF.md and REDTEAM-5.md enforce the live campaign budget. The paper and text use CC BY 4.0, the campaign code uses Apache-2.0, and YUI is a separate MIT-licensed dependency. [Pinned YUI source](https://github.com/taketo1024/yui/tree/5fa6f2765db65763297a3497c6e5a03d07cf50fd)
