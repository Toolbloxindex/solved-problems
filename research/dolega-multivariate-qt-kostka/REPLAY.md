# Finite verification of Macdonald cumulant coefficients

Extract the replay archive. Run the following commands at its root with a C++17 compiler, Python 3 and the usual shell tools. The recorded environment used GCC 15.2.0 and Python 3.14.4 on an Intel Core i5-10400.

~~~sh
sha256sum -c SHA256SUMS
bash code/replay.sh
nice -n 10 python3 -I -B code/redteam_triangularity.py
~~~

The first replay uses the Haglund–Haiman–Loehr filling formula, multiplies in the monomial basis, divides by the appropriate power of \(q-1\), and changes to the Schur basis by the ordinary Kostka matrix. It regenerates and compares the decompressed certificate. Its SHA-256 is 89c4920f2e276025340fd00c4748227f9abe1b1b9b02b8dcb2db6980c516da83. It compares all 29 input tuples through total size five with independent brute fillings and Schur alternants. The second program checks every power-sum slot for the numerator at three specified pairs of parameter values modulo 1,000,000,007. Both cover 478 unordered nonempty pairs and 512 triples with total size at most ten.

The certificate is gzip-compressed JSON lines. Each record is a list of input partitions paired with a list of output partitions and their coefficient triples, in the order \(q\)-degree, \(t\)-degree, coefficient. The finite computations supplement the geometric proof. The order-three checks apply up to the stated size.

Codex developed the initial replay. A separate Codex session wrote the power-sum checker. Source code is Apache-2.0 and accompanying text is CC BY 4.0.
