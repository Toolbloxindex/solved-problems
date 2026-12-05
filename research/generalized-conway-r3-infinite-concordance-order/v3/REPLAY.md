# Replaying the Stage 8 checks

Extract the certificate archive and run from its root directory. Python 3.14.4 and the standard library suffice. Each run below should exit zero and match the archived output byte for byte. Run the longer matrix checks sequentially. The original measurements are in `data/stage8-run-times.txt`.

```bash
nice -n 10 sha256sum -c SHA256SUMS
nice -n 10 sha256sum -c data/stage8-sha256.txt
set -o pipefail
replay() { nice -n 10 python3 -I -B replay.py "$@"; }
replay tensor | cmp - data/stage8-tensor.jsonl
replay verify | cmp - data/stage8-verification.json
replay independent | cmp - redteam-8/independent-tensor.log
replay independent --knots | cmp - redteam-8/independent-knots.log
replay fields --field 3 {3..14} | cmp - data/stage8-f3.jsonl
replay fields --field 5 8 14 | cmp - data/stage8-f5.jsonl
replay fields --field 3 --full 8 | cmp - data/stage8-full-f3.jsonl
replay fields --field 5 --full 8 | cmp - data/stage8-full-f5.jsonl
replay fields --field 5 --full --focus 8 14 | cmp - data/stage8-window-f5.jsonl
for r in 8 14; do
  certificate="data/stage8-f3-r$r-defect.json"
  replay defect --r "$r" --verify "$certificate" | cmp - "$certificate"
done
```

The wrapper supplies a local wall-clock limit in place of the campaign meter. The source and review preserve the exact approved historical bytes. The review and the published references supply the full credit for the strong Lefschetz source, including Shujian Chen. The computed ranks rely on the Figure 2 transcription and dotted Frobenius model. The uniform conclusions follow from the written arguments and the rank computations. The review was performed in a separate OpenAI Codex (GPT-6) session. Human expert verification and Lean formalization remain pending.

The text and PDF are [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The computational code is [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
