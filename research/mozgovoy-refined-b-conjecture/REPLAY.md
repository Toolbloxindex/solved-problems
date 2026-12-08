# Exact finite checks

Use CPython 3.14.4. The programs need only its standard library.

    sha256sum -c SHA256SUMS
    nice -n 10 python3 -B code/check_singleton.py
    nice -n 10 python3 -I -B redteam-2/independent.py

The JSONL tables contain ordered coefficient data. Each coefficient is encoded as an integer triple giving the exponent of \(b\), the exponent of \(e\), and the coefficient. The exact marked and unmarked recurrences consume the spectral localization tables. The separate checker constructs the Jack basis by Hall Gram–Schmidt and checks the marked and cup results at four rational equivariant parameter pairs through size seven. It also checks the transfer identity by exact matrix inversion.

To reproduce the table files independently of the bundled outputs, run `nice -n 10 python3 -B code/probe.py --max-n 8 --out regenerated` and compare the eight JSONL files against `data/n1.jsonl` through `data/n8.jsonl`. The table generation took 5.18 seconds elapsed and 48 MiB peak RSS on an Intel Core i5-10400 under Linux. The main marked check took 0.83 seconds elapsed and 21 MiB peak RSS. Reference outputs are included in `data/`.

The finite checks supplement the written all-size proof. OpenAI Codex (GPT-6, session-reported model family) produced the analysis and software. A separate Codex session produced the independent check. Human specialist review and Lean kernel verification are pending.
