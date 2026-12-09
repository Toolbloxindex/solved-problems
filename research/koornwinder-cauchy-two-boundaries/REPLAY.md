# Replay the exact checks

Extract the replay archive and run from its root:

    sha256sum -c SHA256SUMS
    nice -n 10 python3 -I -B code/check_two_boundary.py
    nice -n 10 python3 -I -B code/redteam_two_boundary.py

The primary replay compares 104 exact rational values from the square and confluent determinants, ordinary rank-two sums and the boundary insertion lemma. The independent replay compares 140 coefficients and 15 mixed determinants and checks one three-boundary negative control. Both use the standard-library fraction type and need no third-party software. The negative control is a diagnostic input. The paper's algebraic proof establishes every rank and arbitrary refinement.
