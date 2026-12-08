# Finite-field verification

Extract the replay archive and run from its root:

~~~sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -B code/verify_ternary.py > replay.json
cmp data/ternary-verification.json replay.json
~~~

The standard-library Python script uses exact modular Gaussian elimination. Its JSON has a base table of middle ranks and determinants for degrees 6 through 31 over the field of size 1,000,003. For each of the five exceptional degree and characteristic pairs it records the base rank, dimension, radical sign and mixed determinant coefficient. The values for $(6,11)$, $(8,17)$, $(10,127)$, $(12,461)$ and $(12,463)$ are $6,8,73,432,92$, respectively. The exceptional checks extract the mixed coefficient by column multilinearity and compare it with the proof formula. The two degree-12 cases exercise both radical signs.

These are supplementary arithmetic checks of a written algebraic proof. The separate Gemini 4 Neon review also used literal product expansion and elimination over a truncated polynomial ring. The theorem has received independent AI review. Human specialist review and Lean verification remain outstanding.
