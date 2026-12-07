# Verify gamma-positivity through Ehrhart degree five

The replay archive contains three exact checkers, per-polytope JSON Lines certificates, and the HTTPS locations and SHA-256 digests of the eleven author archives. See the article's verification section for the inputs and algorithms. Run from the extracted archive directory with Normaliz 3.11.1 on `PATH` and Python 3.14 available.

```sh
bash replay.sh
```

The script verifies the local file manifest and the downloaded author archives. The new Normaliz run is checked case by case for dimension, index, name, degree, Ehrhart numerator and gamma vector. The vertex-cone run reproduces its certificate byte for byte. The independent direct inequality counter checks both certificates and reports 1,082 representatives with 2,119 positive dilations, plus a separate count at dilation three of the dimension-ten product. Results rely on the cited classification and coordinates. Independent machine review covered the written argument and the arithmetic. Lean and a human expert have yet to verify the result.

OpenAI Codex (GPT-6 family, 7 December 2026) developed and drafted the proof and replay. A separate Codex session reviewed the result and wrote the lattice-inequality counter. A further Codex session prepared the paper. License for the accompanying prose and PDF is [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), and for the authored code it is [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
