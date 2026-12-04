# Integer complexity through a = 52

Use Python 3.14 and the standard library. The committed data and code come from research commit `79b8d0a`.

```sh
sha256sum --check data/SHA256SUMS
sha256sum --check data/p3s2/SHA256SUMS
nice -n 10 python3 -I code/replay_p3s2.py
```

Replay verifies the manifests and the exact-power controls, rebuilds both cover enumerations, and compares the case streams with the archived gzip JSONL. Add `--last 49` for a shorter replay. See `RESULT.md` for the reduction, certificate schema, and expected case counts.

Original research text and data are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original code is under [Apache-2.0](LICENSE-APACHE-2.0.txt). Bibliographic metadata and cited third-party material retain their original terms. Stage 1's separate comparison uses Martin N. Fuller's OEIS A005245 C implementation, which is not included. The Stage 2 replay does not require that implementation or any network input.
