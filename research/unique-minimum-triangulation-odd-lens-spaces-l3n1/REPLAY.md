# Reproduce the finite checks

Use Python 3.14.4 and Regina 7.4.1. Install Regina for the first command in your own Python environment. The other two commands use the Python standard library. Run from the extracted archive:

```sh
sha256sum -c SHA256SUMS
python3 -B code/stage7_equality.py > equality.txt
python3 -I -B code/stage6_eta.py > eta.txt
python3 -I -B code/independent.py > independent.txt
cmp equality.txt expected/equality.txt
cmp eta.txt expected/eta.txt
cmp independent.txt expected/independent.txt
```

The first transcript reports local link colors and binding cycles on twelve layered examples. The second reports exact rational eta evaluations. The third uses an independent link-weight table and labelled-tree enumeration to check the local moves, degree-four patterns and graph obstruction on finite instances. The PDF gives the written topological arguments and the proof for all parameters.
