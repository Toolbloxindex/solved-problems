# Replay for the nonzero-twist C₃,ₙ theorem

The archive contains both approved evidence files, 14 planar diagrams, two sets of exact action matrices, their minor certificates and the independent review programs. The reviewed manuscript and review are preserved byte for byte. The Python checks replay the frozen diagram hashes, matrix ranks, integer dot identities and bracket evidence. The written proof explains the extension to all nonzero twists.

From the extracted archive root, use Python 3 (the recorded runs used 3.14.4).

```bash
mkdir -p .scratch/redteam2
sha256sum --check data/stage2-sha256.txt
nice -n 10 python3 -I -B code/stage2_cases.py --verify --output data/stage2-f3.jsonl
nice -n 10 python3 -I -B code/stage2_cases.py --verify --output data/stage2-f5.jsonl
nice -n 10 python3 -I -B code/stage2_verify.py > .scratch/minors.json
cmp .scratch/minors.json data/stage2-verification.json
nice -n 10 python3 -I -B code/redteam2_diagrams.py
```

The independent raw-cube computation needs a C++20 compiler and uses the two 16-crossing planar diagrams. Its commands are in [REDTEAM-2.md](REDTEAM-2.md).

For matrix regeneration, use Rust 1.96.0 and run `bash code/build_backend.sh` to obtain and build the pinned MIT-licensed YUI snapshot. Then run both fields in sequence from the extracted directory.

```bash
nice -n 10 python3 -I -B regenerate.py
```

The two regenerated matrix sets depend on the same backend. The script compares diagram hashes, dimensions, ranks and matrix entries. Runtime and memory counters vary. The frozen diagram inputs also have an independent pure-Python half-edge transcription check above. Reproducing the original Spherogram generation uses the original campaign's P2 diagram module and its environment, as recorded in [the approved manuscript](STAGE-2-PROOF.md) and [the Stage 1 report](REPORT.md).

The new campaign code is Apache-2.0. The backend build fetches third-party YUI separately at commit `5fa6f2765db65763297a3497c6e5a03d07cf50fd` under its MIT license. The archived reducer was developed for the campaign using YUI's API and Sano's published algorithm. [YUI source](https://github.com/taketo1024/yui/tree/5fa6f2765db65763297a3497c6e5a03d07cf50fd)
