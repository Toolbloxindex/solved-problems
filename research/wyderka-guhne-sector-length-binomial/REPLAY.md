# Replay the Pauli sector certificates

The general positivity proof is in the article. Its two finite certificates are given in the theorem proof and in [the rational coefficient table](data/certificates.md). The columns give integer numerators divided by 32 and 3265920, respectively. Each test applies the corresponding matrix by the Johnson and label decompositions and checks its nonnegative spectrum.

From the extracted replay directory, run the following with CPython 3.14.4.

```sh
nice -n 10 sha256sum -c data/SHA256SUMS
nice -n 10 python3 -I -B code/check_stage2.py
nice -n 10 python3 -I -B code/check_independent.py
```

At order four on eight qubits there are 15 indexed eigenvalues, eight zeros and smallest positive value 1575/16. At order six on thirteen qubits there are 28 indexed eigenvalues, thirteen zeros and smallest positive value 31834/105. The independent replay uses the distance-one Johnson recurrence and also checks all 43 row actions from the displayed coefficient table, with dimension and trace checks. Its eigenvalue calculations supplement the written proof. The checker uses only the Python standard library. The accompanying source includes the exact theta program used to explore possible sharper bounds.

OpenAI Codex (GPT-6) wrote the originating and independent checks in separate sessions. Human expert and Lean kernel verification are pending.

Text and PDF are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Code is licensed under [Apache-2.0](LICENSE-APACHE-2.0.txt).
