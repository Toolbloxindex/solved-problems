# Replay the boundary list-coloring counterexample

[Readable note](NOTE.md) · [Compendium DOI](https://doi.org/10.5281/zenodo.24942260) · [Research page](https://www.tomdco.com/research/hu-zhu-triangle-free-planar-list-stage-1)

From this directory, using Python 3.14.4 with assertions enabled, run:

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -B code/verify_obstruction.py
nice -n 10 python3 -B code/redteam1_check.py
```
