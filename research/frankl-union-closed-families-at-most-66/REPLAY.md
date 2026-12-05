# Replay for the through-66 Frankl bound

Extract the companion certificate archive into a fresh directory. From its root, with Python 3.14, C and C++20 compilers, Bash and GNU coreutils, run

```sh
sha256sum -c SHA256SUMS
nice -n 10 bash replay.sh
```

The script compiles the bundled MIT-licensed C checker. It regenerates and checks the seven through-64 CNFs, the size-65 cube CNF and all sixteen overlap CNFs against the pinned textual LRAT certificates. It also reruns the stage-7 weighted, lift and tuple checks. No solver rerun is needed. The mathematical argument connecting these finite claims is in the article. The authorized publication uses machine-reviewed-only assurance.

The through-64 proof also uses results and tagged exclusions from [Peng’s 20 November 2026 version](https://doi.org/10.5281/zenodo.24386036). The filenames and public checksums are listed in `peng-files.json`. Extract the eight deposited parts into an empty destination to recover `union-closed-62`; use the dependencies in the independent review and run `OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 nice -n 10 python3 verify_all.py` from that directory. The earlier independent review also replayed all 77 binary LRATs with a second checker. Its commands, hashes and logs are in the source archive under `data/redteam6`.

The written proofs, independent AI reviews and verification records are in the source archive. Human expert review and end-to-end Lean verification remain outstanding. OpenAI Responses API (GPT-6.2 Sol, high reasoning) assisted the December 5, 2026 mathematical reductions, code, checks, writing and independent review. OpenAI Codex prepared the release. Project text and PDF are CC BY 4.0, original code Apache-2.0 and the bundled C checker MIT.
