# Replay the exact finite checks

The analytic proof of the degree-five theorem stands on its own. These standard-library Python 3.14 programs check finite word and moment calculations in exact rational arithmetic.

From the extracted archive, run:

    sha256sum -c SHA256SUMS
    nice -n 10 python3 -I -B code/verify.py data/probe.json
    nice -n 10 python3 -I -B code/redteam-degree-five.py
    nice -n 10 python3 -I -B code/probe.py --depth 6 > probe-rebuilt.json

The first checker verifies Brownian coefficients, two source examples, the positive rational 50-atom fit through tensor degree four and eight other negative-square certificates. The second reproduces the word-deletion nullities and four cycle checks. The final command rebuilds the certificate and all 35 Hankel outcomes through moment degree twelve. The three fields build_cpu_s, elimination_cpu_s and cumulative_peak_rss_kib depend on the machine.

The source examples are Example 6(c) and §6, item 4 of Chevyrev, Friz and Ravot Licheri. The Brownian convention is as in Ni and Xu, Proposition 2.1. [Source examples](https://arxiv.org/pdf/2612.06570v1#page=33) · [Brownian convention](https://discovery.ucl.ac.uk/id/eprint/1516164/7/Ni_concentration_and_exact_convergence_rates.pdf#page=4)

OpenAI Codex (GPT-6, session model designation) developed the original computation on 8 December 2026. A separate Codex session wrote and ran the word-deletion and cycle checks. The code is Apache-2.0.
