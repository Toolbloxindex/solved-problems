# Replay the independent spot checks

Unpack the replay archive. From its root, verify the manifest and run
the threshold arithmetic and small-group controls with CPython 3.14.4.

```sh
sha256sum -c data/SHA256SUMS
nice -n 10 python3 -IB code/redteam_stage2.py
```

The expected output is as follows.

```text
Threshold anchors and 13755 BGS floor-boundary cases pass.
Coset test covered 1296 ordered cases, 0 with two bases.
Coset test covered 14641 ordered cases, 3600 with two bases.
```

The coset controls use the groups $S_3$ and $C_{11}$, respectively. They
test the coset convention and base transfer on inputs outside the theorem
domain. The article proves Theorem 1 independently of these checks.

OpenAI Codex (GPT-6 family) wrote and ran the independent check.
[Replay code Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
