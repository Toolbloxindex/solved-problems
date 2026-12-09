# Numerical cross-checks for the sampled diagonal difference

The companion archive contains standard-library Python replays and their JSON outputs. The analytic proof is complete in the paper. These calculations use approximate arithmetic and give numerical consistency checks.

On Python 3.14.4, run the following from the extracted archive.

~~~sh
sha256sum -c SHA256SUMS
python3 -B code/probe.py --grid 128 --max-d 12
python3 -B code/precision.py
~~~

Compare the displayed JSON with the data directory after removing CPU time fields. The binary64 probe splits the Mellin integral at time one, evaluates its small-time part by Poisson summation and its large-time part by quadrature, and separately evaluates the positive theta integral. The second program uses Decimal at 110 digits and evaluates the large-time tail by incomplete gamma functions. It increases the squared lattice cutoff from 81 to 100 and the dual cutoff from 3 to 4. In dimensions two through five the diagonal-difference norm values round to 1.094219807613, 1.156353334162, 1.233075647719 and 1.329743205825. A separate AI review used independently written code, with high-precision quadrature and Rayleigh quotients of the sampled kernel as cross-checks.

On an Intel Core i5-10400, the binary64 scan through dimension twelve took about 1.5 CPU seconds, and the Decimal replay took about 2.4 CPU seconds. The data are JSON outputs, with no claim of interval certification.

Code is licensed under Apache-2.0. Expository text is licensed under CC BY 4.0.
