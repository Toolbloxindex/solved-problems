# Replay the exact checks

Unpack the replay archive and run `sha256sum -c SHA256SUMS`. Run
`python3 -IB code/check_witness.py` with Python 3.14.4 and compare its JSON
output with `data/stage1-witness.jsonl`. The output gives 15 zero symbolic
entropy coefficients, 1,771 denominator-20 probability laws checked in
exact rational arithmetic, and a passing two-copy witness for the law
`(9,5,5,1)/20`. The article proves the result for all real probability
laws in its scope. The replay is supplementary. The code is Apache-2.0.
