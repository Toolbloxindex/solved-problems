# Replay the exact checks

Use Python 3.14.4. From the extracted archive, run `sha256sum -c SHA256SUMS`, then run each command below.

```sh
nice -n 10 /usr/bin/python3 -I -B code/check_boundary_transfer.py
nice -n 10 /usr/bin/python3 -I -B code/check_two_boundary.py
nice -n 10 /usr/bin/python3 -I -B code/check66.py
```

The first command reports 1,956 comparisons, the second reports 104, and the third produces an exact rational JSON record. Its mathematical fields can be compared with `data/results.json` after removing `cpu_seconds`. The proofs apply in all ranks. These finite checks sample specific inputs. Independent AI review used a separate exact implementation of Rains's Definition 5. The reviewer retained that implementation in its scratch workspace, so the archive replays the author's checks.
