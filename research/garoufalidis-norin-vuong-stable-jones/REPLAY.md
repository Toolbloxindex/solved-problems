# Finite verification of the colored Jones tail factors

Run from the extracted replay archive using Python 3.14 and its standard library.

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -B code/probe.py triangle-sums
nice -n 10 python3 -B code/probe.py bipartite
nice -n 10 python3 -IB redteam-1/check_bipartite.py
```

Compare the first two outputs to the corresponding JSON Lines files in `data/`, omitting CPU timing fields. The triangle check uses three face gluings, including two octahedra joined at a face. It gives the identity factor through degree eight. The bipartite check compares the integer state sum and the published pretzel series through degree eight for second-part sizes two through seven, and checks the first nonconstant coefficient. The separate integer script uses restricted partitions and triangular division to verify the predicted logarithmic derivative for second-part sizes two through twenty-four. Its recorded output is `data/independent-bipartite.txt`. All general statements have written proofs.

Text is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and original replay code under [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
