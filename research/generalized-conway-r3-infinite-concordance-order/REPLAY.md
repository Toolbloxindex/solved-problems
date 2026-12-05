# Replay for the C₃,ₙ concordance-order theorem

The archive preserves the approved proof and NO GAP review byte for byte. It ships both sets of reduced matrices, their frozen planar diagrams, the independent Frobenius calculation, and the rank and boundary checks. The proof explains how the finite results imply the theorem for every nonzero twist. Read the primary-source audit in REDTEAM-4.md for the mathematical hypotheses and verification limits.

## Frozen certificate and independent replay

From the extracted archive root, use Python 3.14.4 (standard library).

    mkdir -p .scratch
    nice -n 10 sha256sum --check data/stage4-sha256.txt
    nice -n 10 python3 -I -B code/stage4_verify.py \
      --support data/stage4-support-f3.jsonl --raw data/stage4-raw-f3.log \
      data/stage4-f3.jsonl data/stage4-tail-f3.jsonl data/stage4-alt-f3.jsonl \
      data/stage4-f5.jsonl > .scratch/replay.json
    cmp .scratch/replay.json data/stage4-verification.json
    nice -n 10 python3 -I -B redteam-4/independent.py \
      -1 -2 -3 -4 -5 -6 -7 -8 -9 -10 > .scratch/independent.jsonl
    cmp .scratch/independent.jsonl redteam-4/independent.jsonl
    nice -n 10 python3 -I -B redteam-4/independent.py -11 -12 > .scratch/beyond.jsonl
    cmp .scratch/beyond.jsonl redteam-4/beyond.jsonl
    nice -n 10 python3 -I -B redteam-4/compare.py > .scratch/compare.log
    cmp .scratch/compare.log redteam-4/compare.log
    nice -n 10 python3 -I -B redteam-4/boundaries.py > .scratch/boundaries.log
    cmp .scratch/boundaries.log redteam-4/boundaries.log

The cut-reducer records include the sparse operator and differential over the marked dot algebra. The independently implemented exact Frobenius calculation regenerates dimensions and the ranks of the operator and its square. The boundary checker tests the overlapping comparison windows and the mirror wiring. These finite checks support the written infinite-family proof.

## Diagram-to-matrix reproduction

The archived planar diagrams are the inputs for both YUI reductions. With Rust 1.96.0 and Cargo, build from the pinned YUI snapshot using code/build_backend.sh, which checks the downloaded source archive digest. Then apply the reviewed patch in the private checkout and build the Stage 4 example.

    nice -n 10 bash code/build_backend.sh
    patch .scratch/yui/lib-kh/src/tng/sano_reducer.rs < code/stage4-cut.patch
    cp code/stage4_cut.rs .scratch/yui/lib-kh/examples/lts_stage4_cut.rs
    nice -n 10 cargo build --jobs 2 --locked --release --example lts_stage4_cut \
      --manifest-path .scratch/yui/Cargo.toml -p yui-kh

On the managed campaign host, STAGE-4-PROOF.md gives the stage4_run.py and stage4_support.py commands and the live admission arguments. Elsewhere, regenerate.py calls the compiled reducer directly on the same frozen diagrams, without depending on the factory ledger. Its field-three comparisons cover both crossing orders. The optional direct reduced cube rebuild uses code/stage4-raw.patch and redteam-v2/closed-cube.cpp as described in the proof. Pass the C_3_-1 PD from data/stage4-diagrams.json as four space-separated integers per row and run the compiled cube with source degree 2 or 8.

The campaign code is Apache-2.0. YUI is a separate MIT-licensed dependency at the pinned revision. The alternate diagram transcription was generated using Spherogram and is preserved as data. The campaign PDF and text are CC BY 4.0. [Pinned YUI source](https://github.com/taketo1024/yui/tree/5fa6f2765db65763297a3497c6e5a03d07cf50fd)
