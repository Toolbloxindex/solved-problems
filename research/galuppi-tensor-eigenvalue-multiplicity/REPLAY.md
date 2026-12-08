# Replay the exact examples

These examples accompany the written proof of the scheme-theoretic span bound for tensor eigenvalues. They test selected inputs over the rationals. The theorem covers all complex tensors under its stated nonsingularity hypothesis.

Run from the root of the unpacked replay archive with CPython 3.14.4.

~~~sh
sha256sum -c SHA256SUMS
python3 -B code/verify.py | diff -u data/verification.txt -
python3 -B code/replay.py --samples 24 | cmp - data/results.json
python3 -B code/embedded_example.py | cmp - data/embedded-example.json
~~~

The main replay uses the Sylvester determinant in two variables and the Macaulay determinant quotient for quadrics. It evaluates at rational parameters with nonzero denominator and interpolates with the known degree bound. It reproduces the binary resultant 20160 and order 2 in Example 4.2, and the polynomial of Example 2.9 under the normalization \(\operatorname{Res}(x_1^2,x_2^2,x_3^2)=1\). The first JSON records coefficients in ascending order, pencil inputs, and exact vanishing orders for 168 seeded pencils across seven families. The second JSON records the five-variable example from the paper and gives order 64. A separate rational Gaussian-elimination implementation checks both published examples, one representative of each family, and the five-variable reduction.

The paper gives the general proof and describes its independent machine review. OpenAI Codex wrote the replay and its arithmetic cross-check.

Source examples are from [Canino, Flavi, Galuppi and Luan, Examples 2.9 and 4.2](https://arxiv.org/abs/2607.21422v2).

Text and PDF are licensed [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Code is licensed [Apache-2.0](LICENSE-APACHE-2.0.txt).
