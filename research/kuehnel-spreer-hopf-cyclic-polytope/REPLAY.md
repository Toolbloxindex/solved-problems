# Hopf triangulation certificate replay

From the extracted archive, use CPython 3.14.4 and GCC 15.2.0 with a C++20 compiler and standard library.

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -B code/replay_stage2.py --verify-hull --four-links
nice -n 10 python3 -B code/check_phases.py
```

The full replay checks 18,244 facet orbits accounting for 1,149,372 simplicial facets, all 31 intersections, the 25 intermediate core collapses and capped links, and 48,979 four-dimensional links. A separate phase check verifies open semicircles, five primitive meridian relations and the coordinate phase bases. Reviewers independently recomputed selected finite checks and replayed the full certificate. The paper proves the existence of the simultaneous PL homeomorphism using these certificates and a written topology argument. The full theorem has independent machine review. Human expert review and Lean verification are pending.

OpenAI Codex (GPT-6) supplied the reductions, search, checker code and exposition on 8 December 2026. Gemini 4 Neon independently reviewed the argument and checked the certificates with a full replay and separate code.

Text and PDF are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The accompanying code is licensed under [Apache-2.0](LICENSE-APACHE-2.0.txt).
