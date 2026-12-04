# Replay for Kourovka Notebook 8.44 at 29

The computation confirms the infinite-order entry of Baker, Goerner and Reid, *Technical Report: All Principal Congruence Link Groups*, [Table 3, p. 33](https://arxiv.org/pdf/1902.04722v1#page=33).

From this directory, run:

```sh
sha256sum -c SHA256SUMS
python3 -I -B redteam/check_g29.py
```

The Python standard-library checker verifies the exact presentation at root 12 on 812 rows and the unit shift at row zero. It also recomputes rational first Betti number two for an index-812 subgroup from a fresh action. The certificate and checker come from the P6S2 audit at research revision `3cf9d089bee4fed46b15b345eb5309e132eb4728`.

Original text and data are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The checker is licensed under [Apache-2.0](LICENSE-APACHE-2.0.txt).
