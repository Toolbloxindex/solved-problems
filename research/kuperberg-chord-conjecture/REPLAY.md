# Replay for the uniform chord enclosure bound

The theorem follows from the written proof. OpenAI Codex (GPT-6 family) assisted the proof, code, literature review and writing. A separate Codex session reviewed the proof and wrote the independent clipping check. Human expert review and Lean verification remain outstanding.

The examples use the Python standard library and take no external inputs. The archived replay used Python 3.14.4 on x86-64. The fixture coordinates are in the Python files. Verify and replay the archive from its root.

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -B code/verify_stage2.py
nice -n 10 python3 -B code/redteam_stage2.py
```

The first program recovers chord ratios 6/5 and 35/29. The independent program uses rational half-plane clipping and also checks a triangle, grid polygons and four sequences with collapsing labels. See the accompanying output logs. The scripts check examples and components of the argument.

Text and PDF are licensed [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Code is licensed [Apache-2.0](LICENSE-APACHE-2.0.txt).
