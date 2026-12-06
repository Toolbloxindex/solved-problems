# Replay the AJ equality for the marked knot 7₇

Extract the certificates archive from the paper's Zenodo record. The SHA-256 of that archive is in the paper. From the extracted root run

    sha256sum -c SHA256SUMS
    nice -n 10 bash code/replay_stage6.sh
    nice -n 10 bash code/replay_stage4.sh 2
    nice -n 10 bash code/replay_stage5.sh
    nice -n 10 python3 -I -B code/redteam77.py

The runs use Python 3.14.4 and GCC 15.2.0 on Linux x86-64. GNU MP 6 accelerates the Laurent polynomial identity check. The telescope verifies both endpoint coefficients. The Newton replay checks 33 exact start windows and 65,492,028 modular evaluation pairs. The minimum-order check returns determinants 15998 and 11371 modulo 65537 at rank 1,768 and checks all nine classical specialization cross-products. The independent Python implementation uses separate recoupling, direct smoothing, numerical telescope collocation, finite-field resultants and supporting-line enumeration.

The theorem uses written mathematics and exact finite certificates. OpenAI Codex (GPT-6 family) developed the derivation and code and reviewed the result in a separate session. Human expert and Lean verification remain pending.
