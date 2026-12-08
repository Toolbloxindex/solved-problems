# Finite verification

Run the replay with Bash and Python 3.14 in the extracted replay directory. The programs use the Python standard library. The rational replay checks all 109,729 eligible marked shores and stops after six nonzero pivots for each one. The modular replay confirms the lower bound for orders five through seven. The paper gives the inputs, the rank criterion, the shard counts and the independent review results.

Run bash replay.sh. The script checks the file manifest and compares the output of the calculations with the archived logs. It runs each calculation sequentially at niceness 10.

The graph6 files for connected graphs on seven and eight vertices are Brendan McKay's Combinatorial Data, distributed under CC BY 4.0. [Graph data](https://users.cecs.anu.edu.au/~bdm/data/graphs.html) · [Collection license](https://users.cecs.anu.edu.au/~bdm/data/)
