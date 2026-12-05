# Replay for the C₄,ₙ nonzero-twist theorem

The archive preserves the approved proof and NO GAP review byte for byte. It contains two independent transcriptions of 16 diagrams, matrices over two odd prime fields, their minors, and the independent diagram and bracket checks. From the extracted archive root, use Python 3 (the recorded runs used 3.14.4).

```bash
mkdir -p .scratch
sha256sum --check data/stage3-sha256.txt
nice -n 10 python3 -I -B code/stage3_verify.py > .scratch/replay.json
cmp .scratch/replay.json data/stage3-verification.json
nice -n 10 python3 -I -B redteam-3/check_figure_and_minors.py
```

The Python replay verifies the frozen diagrams and matrix ranks, integer dot identities and bracket recurrence. The separate review program checks marked signed Gauss codes, old traversal coefficients, nonzero minors and the brackets by a 32-term closure computation. To rebuild both sets of matrices, install Rust 1.96.0 and run:

```bash
nice -n 10 bash code/build_backend.sh
nice -n 10 python3 -I -B regenerate.py
```

The build checks the archive of the MIT-licensed YUI snapshot before compiling. Both sets of regenerated matrices depend on that same backend. The optional closed-cube control in `redteam-v2/closed-cube.cpp` can be reproduced by changing its crossing bound from 18 to 20, compiling with `g++ -O3 -std=c++20`, and supplying `redteam-3/control-minus-one.pd` on standard input. Its published log certifies the target dimension only because its 240-second limit expired during the remaining calculation. The mathematical proof explains the extension to all nonzero twists.

The campaign code is Apache-2.0. YUI is fetched separately at commit `5fa6f2765db65763297a3497c6e5a03d07cf50fd` under its MIT license. [Pinned YUI source](https://github.com/taketo1024/yui/tree/5fa6f2765db65763297a3497c6e5a03d07cf50fd)

`code/stage3_crosswalk.py` documents the separately sourced census crosswalk and requires the original campaign source caches. `code/stage3_cases.py --write-diagrams` requires the original P2 Spherogram setup for the Spherogram transcription. The frozen diagrams, independent transcription check and matrix regeneration above are self-contained apart from the stated software and YUI dependency.
