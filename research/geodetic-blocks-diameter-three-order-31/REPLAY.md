# Replay the order-31 census

Download `primary31.tar.gz` and `independent31.tar.gz` from the Zenodo record and put them under `stage5/` alongside the source files. From the directory containing `stage5/`, `stage2/` and `code/`, run:

```sh
sha256sum -c stage5/census31.sha256
```

Follow [the build, residue replay and full archive audit commands](stage5/REPLAY.md). The [coverage receipt](stage5/census31.json) gives the expected tree counts, search counters and deterministic digests. The [independent review](REDTEAM-5.md) and its [replay directions](redteam5/REPLAY.md) document further checks. GCC 15.2.0 produced the checked builds. The two methods share the mathematical reduction and orbit argument. Archive checksums establish identity, and the transcripts support coverage auditing and deterministic replay.
