# Verification replay

The paper gives self-contained written proofs. These controls replay the finite examples and identities using GAP 4.15.1 and Python 3.14.4 on x86-64. The appendix specifies the inputs, expected counts, and commands. The logs and manifests are included in `data/`. The metabelian replay compares mathematical output and excludes CPU times. The independent multiplication check enumerates 110,592 representatives and returns `6835968/7077888 = 989/1024`.

The written proofs have independent AI mathematical review. Human expert and Lean verification are pending.
