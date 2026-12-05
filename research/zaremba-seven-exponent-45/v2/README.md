# Computer-verified continued fractions for 7^(c·2^j), c = 43 or 45, j ≥ 0, with digits at most five and endpoints from two to four

**Theorem.** For each c in {43,45} and every integer j ≥ 0, there is a reduced fraction in (0,1) with denominator 7^(c·2^j) whose canonical simple continued fraction has at least two digits, all in {1,2,3,4,5}, with first and last in {2,3,4}.

This answers the S1 question at exponent 43 and the bound-five question at exponent 45 in Hughes’s Conjecture 5. Hughes already had ordinary bound-five coverage at 43 and 86. This edition retains the exponent-45 theorem from version 1. Exponent 47, bound five for all powers of seven, the separate smaller-bound tasks and optimality remain outside its scope.

Machine-reviewed only. Lean verifies the two full existence theorems and independent AI review checked statement fidelity. Human expert verification is pending.

OpenAI gpt-6.2-sol high in separate Responses API sessions assisted search, formalization, arithmetic checks, exposition and independent review. OpenAI Codex prepared and verified this edition. The author takes responsibility for the content as published.

[Article PDF](zaremba-seven-exponent-45.pdf) · [Zenodo DOI 10.5281/zenodo.24867026](https://doi.org/10.5281/zenodo.24867026) · [Canonical page](https://www.tomdco.com/research/zaremba-seven-exponent-45) · [Replay](REPLAY.md) · [Metadata](metadata.json)

Problem credit: [Tyler B. Hughes, Math Discoveries Edition 3 (29 November 2026), Conjecture 5(1) and the exponent-45 item of 5(2)](https://mathdiscoveries.org/results/zaremba-powers-of-7).

[Tomás Correia, exponent-45 edition, version 1.0 (5 December 2026)](https://doi.org/10.5281/zenodo.24866259).

Certificate archive SHA-256: `f012d45214b70a038cf8ce75a7025a8a92e31cd544d755393ff7e21bc214289c`.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); code [Apache-2.0](LICENSE-APACHE-2.0.txt).

## Replaying the independent checker from the sealed Zenodo archive

The independent checker compares the carried-forward exponent-45 seed with the version-1 note `RESULT.md`. Place the note from the version-1 archive next to `RESULT-2.md` before running the independent checker. The primary Python replay and the Lean proof can run as distributed. The original Zenodo file manifest and PDF remain available at the same DOI.

```sh
curl -fL 'https://raw.githubusercontent.com/Toolbloxindex/solved-problems/ec9c69c26a6cb176f655142acbd49ee99c1a2ae8/research/zaremba-seven-exponent-45/RESULT.md' -o RESULT.md
printf '%s  RESULT.md\n' '713fe55015c1d876aac8719188d12614163544aac859b91c5065709cdb6e16cb' | sha256sum -c -
nice -n 10 python3 redteam/stage2/independent.py
```
