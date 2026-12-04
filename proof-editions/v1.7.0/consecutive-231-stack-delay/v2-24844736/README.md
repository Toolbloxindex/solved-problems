# The consecutive-231 stack map can take at least n+3 passes at each length n≥8

[Paper PDF](proof.pdf) · [LaTeX source and bibliography](paper-source.zip) · [Lean evidence](https://github.com/Toolbloxindex/solved-problems/tree/v1.7.0/results/consecutive-231-stack-delay) · [Zenodo](https://doi.org/10.5281/zenodo.24844736)

For every length n at least eight, we construct a permutation requiring at least n+3 passes of the consecutive-231 stack map to reach a periodic point, using a Lean-checked finite obstruction and a padding induction that give a partial answer to the maximal-transient question.

Partial answer. The uniform lower bound is Lean-verified and machine-reviewed only.

The exact maximum delay and the question of superlinear growth remain open here. Human expert review is pending.

The tagged release records AI assistance in formulating, developing and reviewing the Lean result. Factory AI prepared the readable proof. OpenAI Codex prepared this paper edition and independently replayed the finite enumeration in Python. The author takes responsibility for the content as published.

Text and PDF: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean code: [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
