# Replay of the relators and forbidden-word check

Use Python 3.14.4 with the standard library. From the extracted archive, run

    sha256sum -c SHA256SUMS
    nice -n 10 python3 -I -B code/check_growth.py | diff -u certificate.json -

The JSON records the two relators with symbolic parameter powers, the three forbidden factors, both blocks, the reachable block boundary states, and the quotient's Hilbert coefficients through degree 32. The suffix check verifies admissibility under arbitrary concatenation. The written proof explains why this gives exponential growth. The replay is adapted from the original Python checker by OpenAI Codex (GPT-6, serving variant unspecified). Claude Opus performed a separate symbolic and finite cross-check. The article and supporting files are available under the paper DOI.
