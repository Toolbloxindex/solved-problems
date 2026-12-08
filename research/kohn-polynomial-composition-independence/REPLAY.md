# Replay the exact checks

Unpack the replay archive and run 'bash replay.sh' from its root. The script verifies SHA-256 checksums and reproduces all three expected outputs in 'data/'. It uses Python 3.14.4 and standard-library exact arithmetic.

- 'code/affine_certificate.py' expands the quartic and quintic relations and checks the coefficient Jacobians by rational elimination.
- 'code/verify_affine.py' checks the same relations by evaluation at enough rational points and recomputes the Jacobian determinants by permutation expansion.
- 'code/verify_quadratic.py' checks the translation identity on exact examples, checks the binomial coefficient formulas on exact examples and checks the finite root-of-unity collision counts.

The arguments about Zariski opens and all field extensions are in the written proof. OpenAI Codex (GPT-6, serving variant unspecified) developed the proof and replay. Gemini 4 Neon independently reviewed the proofs and recomputed key checks. Human expert review and Lean kernel verification are pending.
