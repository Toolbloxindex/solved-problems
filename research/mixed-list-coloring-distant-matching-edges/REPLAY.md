# Replay the finite checks

Extract the replay archive and run `sh replay.sh` from its root. The scripts use the Python standard library (verified on Python 3.14.4). The SHA-256 manifest covers each supplied input and script.

- `stage2_check.py` verifies the 25-vertex embedding and nested pentagon examples.
- `redteam2_check.py` independently checks 5,789 triangle-free six-vertex graphs and 306,961 admissible pairs of the three-list set and selected edges. It also checks the residual face condition in the pentagon examples.
- `verify_obstruction.py` reconstructs the earlier boundary example and verifies its 18-variable, 36-clause DIMACS file and two-addition reverse unit propagation certificate.
- `redteam1_check.py` separately enumerates 162 color selections for the earlier obstruction and checks its controls.

The paper contains the general proofs. These replays check examples and the local list-reduction step at finite order.
